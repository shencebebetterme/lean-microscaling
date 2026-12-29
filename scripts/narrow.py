"""Certify finite MXFP4 block dots and a binary32 to binary16 narrowing."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MAX_BYTES = 64 * 1024
MAX_BLOCKS = 16
COEFF = (0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12)
# Fraction bits, shift from the minimum subnormal to 2^-298 ticks,
# sign bit and first nonfinite magnitude.
HALF = (10, 274, 0x8000, 0x7C00)
SINGLE = (23, 149, 0x80000000, 0x7F800000)
VERDICTS = {
    None: "accepted",
    "inexact_block": "block",
    "wrong_accumulator": "accumulator",
    "wrong_cast": "cast",
    "wrong_comparison": "comparison",
    "double_rounding": "doubleRounding",
}


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def fields(obj, *names):
    if not isinstance(obj, dict) or obj.keys() != set(names):
        raise ValueError("expected exactly " + ", ".join(names))


def digits(value, length):
    if (not isinstance(value, str) or len(value) != length
            or not re.fullmatch("[0-9a-fA-F]+", value)):
        raise ValueError(f"expected exactly {length} hexadecimal digits")
    return value


def word(value, fmt):
    w = int(digits(value, 8 if fmt == SINGLE else 4), 16)
    if w % fmt[2] >= fmt[3]:
        raise ValueError("expected a finite observed word")
    return w


def parse(raw):
    if len(raw) > MAX_BYTES:
        raise ValueError("capture exceeds 64 KiB")
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    fields(data, "version", "blocks", "accumulator", "output", "comparison")
    if type(data["version"]) is not int or data["version"] != 1:
        raise ValueError("expected integer version 1")
    if not isinstance(data["blocks"], list) or not 1 <= len(data["blocks"]) <= MAX_BLOCKS:
        raise ValueError(f"expected 1 to {MAX_BLOCKS} blocks")
    for b in data["blocks"]:
        fields(b, "left", "right", "word")
        for side in (b["left"], b["right"]):
            fields(side, "scale", "codes")
            if type(side["scale"]) is not int or not 0 <= side["scale"] < 255:
                raise ValueError("expected a finite E8M0 scale byte")
            side["codes"] = [int(c, 16) for c in digits(side["codes"], 32)]
        b["word"] = word(b["word"], SINGLE)
    data["accumulator"] = word(data["accumulator"], SINGLE)
    for key in ("output", "comparison"):
        data[key] = word(data[key], HALF)
    return data


def term(block):
    a, b = block["left"], block["right"]
    coeff = sum(COEFF[x] * COEFF[y] for x, y in zip(a["codes"], b["codes"], strict=True))
    return coeff << (a["scale"] + b["scale"] + 42)


def ticks(w, fmt):
    bits, shift, sign, _ = fmt
    e, m = divmod(w % sign, 1 << bits)
    mag = ((1 << bits) + m if e else m) << (shift + max(0, e-1))
    return -mag if w & sign else mag


def rne(t, fmt, negative_zero=False):
    """Independent significand shift. Lean tests neighbouring midpoints instead."""
    bits, shift, sign, stop = fmt
    k = max(shift, abs(t).bit_length()-1-bits)
    q, rem = divmod(abs(t), 1 << k)
    tie = 1 << (k-1)
    q += rem > tie or (rem == tie and q % 2 == 1)
    magnitude = ((k-shift) << bits) + q
    if magnitude >= stop:
        return None
    return magnitude | (sign if t < 0 or (t == 0 and negative_zero) else 0)


def dyadic(t):
    if t == 0:
        return dict(coefficient=0, exponent=0)
    zeros = (abs(t) & -abs(t)).bit_length()-1
    return dict(coefficient=t >> zeros, exponent=zeros-298)


def describe(data):
    values = [term(b) for b in data["blocks"]]
    exact = sum(values)
    acc, out, ref = (data[key] for key in ("accumulator", "output", "comparison"))
    measured = ticks(acc, SINGLE)
    direct = rne(exact, HALF)
    required_acc = rne(exact, SINGLE)
    required_cast = rne(measured, HALF, bool(acc & SINGLE[2]))
    error, detail = None, {}
    for i, (b, v) in enumerate(zip(data["blocks"], values, strict=True)):
        if ticks(b["word"], SINGLE) != v or (v == 0 and b["word"] != 0):
            error = "inexact_block"
            detail = dict(block=i, word=f'{b["word"]:08x}', exact=dyadic(v))
            break
    else:
        if required_acc != acc:
            error = "wrong_accumulator"
            detail = dict(expected=None if required_acc is None else f"{required_acc:08x}")
        elif required_cast != out:
            error = "wrong_cast"
            detail = dict(expected=None if required_cast is None else f"{required_cast:04x}")
        elif direct != ref:
            error = "wrong_comparison"
            detail = dict(expected=None if direct is None else f"{direct:04x}")
        elif direct != out:
            error = "double_rounding"
            detail = dict(lower=min(ref, out) % HALF[2], magnitudeSteps=abs(ref-out))
    return dict(accepted=error is None, error=error, detail=detail,
                blocks=len(values), lanes=32*len(values), accumulator=f"{acc:08x}",
                output=f"{out:04x}", comparison=f"{ref:04x}",
                direct=None if direct is None else f"{direct:04x}",
                exact=dyadic(exact), residual=dyadic(exact-measured))


def certificate(raw, data, report):
    # Only validated natural numbers, integer arithmetic and fixed verdict
    # names reach the source. No path or untrusted string is interpolated.
    def side(operand):
        return f'⟨{operand["scale"]}, {operand["codes"]}, by decide +kernel⟩'

    def block(b):
        return f'⟨{side(b["left"])},\n   {side(b["right"])}, {b["word"]}⟩'

    blocks = ",\n  ".join(block(b) for b in data["blocks"])
    exact = sum(map(term, data["blocks"]))
    measured = ticks(data["accumulator"], SINGLE)
    source = f"""import Microscaling.Narrow.Dot

namespace NarrowReplay
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 512

def fileSHA256 : String := "{hashlib.sha256(raw).hexdigest()}"
def sample : MX.Narrow.Record := ⟨[
  {blocks}],
  {data["accumulator"]}, {data["output"]}, {data["comparison"]}⟩

theorem values : sample.ideal = {exact} ∧
    sample.ideal - MX.Narrow.single.value sample.accumulator = {exact-measured} := by decide +kernel
"""
    def rounding(name, grid, sign, magnitude, bits):
        spec = f"MX.Narrow.{grid}.Rounded ({sign})\n    ({magnitude})"
        if bits is None:
            return f"""
theorem {name}Overflow : ∀ w, ¬{spec} w :=
  fun _ => MX.Narrow.Grid.no_finite (by decide +kernel)
"""
        return f"""
theorem {name} : {spec} {int(bits, 16)} :=
  (MX.Narrow.Grid.passes_iff ..).mp (by decide +kernel)
"""

    sign = "decide (sample.ideal < 0)"
    source += rounding("direct", "half", sign, "sample.ideal.natAbs", report["direct"])
    verdict = VERDICTS[report["error"]]
    if report["accepted"]:
        source += """
theorem checked : sample.verdict = .accepted := by decide +kernel
theorem result : sample.Correct := MX.Narrow.Record.sound checked
"""
    else:
        source += f"""
theorem rejected : sample.verdict = .{verdict} := by decide +kernel
theorem incorrect : ¬sample.Correct := by
  intro h
  have ok := MX.Narrow.Record.accepted_iff.mpr h
  rw [rejected] at ok
  contradiction
"""
        if verdict == "block":
            index = report["detail"]["block"]
            source += f"""
theorem inexact : ¬sample.blocks[{index}].Exact := by decide +kernel
theorem blockValue : sample.blocks[{index}].ideal = {term(data["blocks"][index])} := by decide +kernel
"""
        elif verdict == "accumulator":
            source += rounding("required", "single", sign, "sample.ideal.natAbs", report["detail"]["expected"])
        elif verdict == "cast":
            source += rounding("required", "half", "MX.Narrow.single.negative sample.accumulator",
                               "MX.Narrow.single.magnitude sample.accumulator", report["detail"]["expected"])
        elif verdict == "doubleRounding":
            source += f"""
theorem counterexample : sample.DoubleError := MX.Narrow.Record.double_error rejected
theorem midpoint : MX.Narrow.Trap sample.ideal.natAbs
    (MX.Narrow.single.magnitude sample.accumulator) {report["detail"]["lower"]} := by
  unfold MX.Narrow.Trap
  decide +kernel
"""
    return (source + "\nend NarrowReplay\n").encode("utf-8")


def replay(source):
    # The verifier never gives Lean the supplied path or its contents.
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "NarrowReplay.lean"
        path.write_bytes(source)
        p = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000", "-DwarningAsError=true",
                            str(path)], cwd=ROOT, capture_output=True, timeout=120)
        if p.returncode:
            log = (p.stderr + p.stdout)[:2000].decode(errors="replace")
            raise ValueError(f"kernel replay failed: {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("capture", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, metavar="NEW.lean", help="issue a new proof of either verdict")
    mode.add_argument("--verify", type=Path, metavar="PROOF.lean", help="compare and kernel-check")
    args = parser.parse_args()
    try:
        with args.capture.open("rb") as f:
            raw = f.read(MAX_BYTES+1)
        data = parse(raw)
        report = describe(data)
        source = certificate(raw, data, report)
        if args.verify:
            with args.verify.open("rb") as f:
                if f.read(len(source)+1) != source:
                    raise ValueError("certificate mismatch")
        replay(source)
        if args.write:
            with args.write.open("xb") as f:
                f.write(source)
        print(json.dumps(report, sort_keys=True))
        return 0 if report["accepted"] else 1
    except (ValueError, OSError, RecursionError, subprocess.TimeoutExpired) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
