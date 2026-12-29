"""Check GGML CPU prefixes and bind kernel replay to the exact JSON file."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/mx"
MAX_BYTES = 256 * 1024
MAX_BLOCKS = 256
MAX_REPLAY = 16
POLICIES = {"split": ".split", "fused": ".fused"}
STAGES = {"scale": ".scale", "product": ".product", "accumulation": ".accumulation"}


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def hex_field(value, digits):
    if not isinstance(value, str) or len(value) != digits or not re.fullmatch("[0-9a-fA-F]+", value):
        raise ValueError(f"expected exactly {digits} hexadecimal digits")
    return value


def parse(raw):
    if len(raw) > MAX_BYTES:
        raise ValueError("capture exceeds 256 KiB")
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    if not isinstance(data, dict) or data.keys() != {"version", "policy", "lanes", "blocks"}:
        raise ValueError("expected version, policy, lanes and blocks")
    if type(data["version"]) is not int or data["version"] != 1:
        raise ValueError("expected integer version 1")
    if data["policy"] not in POLICIES:
        raise ValueError("expected split or fused policy")
    blocks = data["blocks"]
    if not isinstance(blocks, list) or not 1 <= len(blocks) <= MAX_BLOCKS:
        raise ValueError(f"expected 1 to {MAX_BLOCKS} blocks")
    if type(data["lanes"]) is not int or data["lanes"] != len(blocks) * 32:
        raise ValueError("lane count must match all blocks")
    for b in blocks:
        if not isinstance(b, dict) or b.keys() != {"mx", "q8", "word"}:
            raise ValueError("expected mx, q8 and word")
        hex_field(b["mx"], 34)
        hex_field(b["q8"], 68)
        hex_field(b["word"], 8)
    return data


def run(args):
    proc = subprocess.run(args, cwd=ROOT, capture_output=True)
    if proc.returncode:
        detail = (proc.stderr or proc.stdout)[:2048].decode(errors="replace")
        raise ValueError(f"{args[0]} exited {proc.returncode} {detail.strip()}")
    return proc.stdout


def check(data):
    args = [BIN, "ggml-check", data["policy"]]
    for b in data["blocks"]:
        args.extend((b["mx"], b["q8"], b["word"]))
    report = json.loads(run(args))
    if type(report["valid"]) is not bool:
        raise ValueError("invalid checker response")
    if report.get("reason") == "mismatch":
        # Compare the last word independently, ignoring earlier observations.
        dot = [BIN, "ggml-dot", data["policy"]]
        for b in data["blocks"]:
            dot.extend((b["mx"], b["q8"]))
        result = json.loads(run(dot))
        report["final_matches"] = result["valid"] and (
            result["word"] == data["blocks"][-1]["word"].lower())
    return report


def packet(b):
    # Convert independently of the Lean hex parser. Only integers are emitted.
    xs, ys = list(bytes.fromhex(b["mx"])), list(bytes.fromhex(b["q8"]))
    return f'⟨{xs}, {ys}, {int(b["word"], 16)}⟩'


def word(bits):
    return f"⟨{int(hex_field(bits, 8), 16)}, by decide⟩"


def certificate(raw, data, report):
    if len(data["blocks"]) > MAX_REPLAY:
        raise ValueError(f"replay supports at most {MAX_REPLAY} blocks")
    packets = ",\n  ".join(map(packet, data["blocks"]))
    prefix = f"""import Microscaling.GGML.Replay
-- input-sha256 {hashlib.sha256(raw).hexdigest()}
open MX.GGML
namespace GGMLReplay
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
def capture : Capture := ⟨{POLICIES[data["policy"]]}, {data["lanes"]}, [
  {packets}]⟩
"""
    if report["valid"]:
        if report["unit_exponent"] != -152:
            raise ValueError("unexpected units")
        values = ", ".join(str(int(report[key])) for key in ("ideal", "rounded", "abs_error", "bound"))
        body = f"""def report : Summary := ⟨{int(report["blocks"])}, {word(report["word"])}, {values}⟩
theorem verdict : capture.replay = .accepted report := by decide +kernel
theorem evidence : capture.Verified report := Capture.accepted verdict
"""
    else:
        if report["reason"] == "mismatch":
            issue = f'.mismatch {word(report["expected"])} {word(report["observed"])}'
        elif report["reason"] == "overflow":
            issue = f'.overflow {STAGES[report["stage"]]}'
        else:
            raise ValueError("unexpected failure kind")
        body = f"""def diagnostic : Diagnostic := ⟨{int(report["index"])}, {issue}⟩
theorem verdict : capture.replay = .rejected diagnostic := by decide +kernel
theorem evidence : capture.FirstIssue diagnostic := Capture.rejected verdict
"""
        if "final_matches" in report:
            final = "true" if report["final_matches"] else "false"
            body += f"theorem finalCheck : capture.finalCheck = {final} := by decide +kernel\n"
            if report["final_matches"]:
                body += """theorem counterexample :
    ¬ ∀ t : Capture, t.finalCheck = true → ∃ r, t.replay = .accepted r :=
  Capture.final_insufficient verdict finalCheck
#print axioms counterexample
"""
    return (prefix + body + """#print axioms verdict
#print axioms evidence
end GGMLReplay
""").encode()


def verify(path, source):
    # The supplied certificate is data only, even if a different file is
    # substituted after the comparison. Never pass its path to Lean.
    with path.open("rb") as handle:
        if handle.read(len(source) + 1) != source:
            raise ValueError("certificate mismatch")
    with TemporaryDirectory() as tmp:
        generated = Path(tmp) / "GGMLReplay.lean"
        generated.write_bytes(source)
        run(["lake", "env", "lean", "-DwarningAsError=true", generated])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--emit-lean", action="store_true", help="emit a certificate for either verdict")
    modes.add_argument("--verify", type=Path, metavar="PROOF", help="compare and replay a certificate")
    parser.add_argument("capture", type=Path)
    args = parser.parse_args()
    try:
        with args.capture.open("rb") as handle:
            raw = handle.read(MAX_BYTES + 1)
        data = parse(raw)
        report = check(data)
        if args.emit_lean or args.verify:
            source = certificate(raw, data, report)
            if args.emit_lean:
                sys.stdout.buffer.write(source)
                return 0
            verify(args.verify, source)
            report["verified"] = True
        print(json.dumps(report, sort_keys=True, separators=(",", ":")))
        return int(not report["valid"])
    except (ValueError, TypeError, KeyError, OSError, RecursionError) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
