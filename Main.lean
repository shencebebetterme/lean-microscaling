import Lean.Data.Json
import Microscaling

open MX MX.FP4 MX.Examples
open Lean (Json toJson)

private def usage : String := "mx demo\nmx table {e5m2|e4m3|e3m2|e2m3|e2m1|int8} SCALE_BYTE [symmetric]\nmx analyze SHIFT N1 ... N32\nmx dot SHIFT X1 ... X32 Y1 ... Y32\nInputs are signed integer numerators over 2^SHIFT, SHIFT = 0..149.\nAnalyze accepts 1..32 entries and zero-pads on the right."

private def format? : String → Option Format
  | "e5m2" => some .e5m2
  | "e4m3" => some .e4m3
  | "e3m2" => some .e3m2
  | "e2m3" => some .e2m3
  | "e2m1" => some .e2m1
  | "int8" => some .int8
  | _ => none

private def render : Value → String
  | .finite x => toString x
  | .negZero => "-0"
  | .inf true => "-Inf"
  | .inf false => "+Inf"
  | .nan => "NaN"
  | .unused => "unused"

private def table (f : Format) (s : Byte) (r : IntRange) : IO Unit := do
  IO.println "code,ticks"
  for c in List.finRange (2 ^ f.width) do
    let b : Encoded f := ⟨s, fun _ => c⟩
    IO.println s!"{c.val},{render (decode {intRange := r} b 0)}"

private def parseBlock (shift : Nat) (args : List String) : Option (Block Int) := do
  guard (shift ≤ 149 && 1 ≤ args.length && args.length ≤ 32)
  let nums ← args.mapM String.toInt?
  let x : Block Int := fun i => nums[i.val]?.getD 0 * 2 ^ (149 - shift)
  guard (peak x ≤ max32)
  return x

private def report (xs : Block Int) (a : Bool) : Json :=
  let p := compress a xs
  Json.mkObj [
    ("adjustment", toJson a.toNat),
    ("scale_byte", toJson p.scale.val),
    ("scale_exponent", toJson p.scale.exponent),
    ("packed", toJson (List.ofFn fun i => (p.data i).val)),
    ("reconstructed_ticks", toJson (List.ofFn fun i => toString (value p.scale (p.get i)))),
    ("error_bound_ticks", toJson (toString (budget a xs))),
    ("sse_ticks2", toJson (toString (loss a xs)))]

private def analyze (xs : Block Int) : Json :=
  Json.mkObj [("best_adjustment", toJson (best xs).toNat),
    ("profiles", toJson [report xs false, report xs true])]

private def dotReport (x y : Block Int) : Json :=
  let a := best x
  let b := best y
  let q := kernel forward (· + ·) (compress a x) (compress b y)
  Json.mkObj [("adjustments", toJson [a.toNat, b.toNat]),
    ("exact_ticks2", toJson (toString (dot x y))),
    ("quantized_ticks2", toJson (toString q)),
    ("error_bound_ticks2", toJson (toString (dotBound a b x y)))]

private def demo : IO Unit := do
  IO.println "One 7.5, n copies of 0.5, then zeros. The probe reads lane 0."
  IO.println "n\tadj\tS\tSSE (quarters)\tdot\tbest SSE"
  for n in ([0, 7, 8, 31] : List Lane) do
    let x := outlier n
    for a in [false, true] do
      let p := compress a x
      let q := kernel forward (· + ·) p (compress false probe)
      let quarters := loss a x / ((one / 2).natAbs ^ 2)
      let win := if a == best x then "*" else ""
      IO.println s!"{n.val}\t{a.toNat}\t{2 * step p.scale / one}\t{quarters}\t\t{q / (one*one)}\t{win}"
  let units := (one / 2) ^ 2
  IO.println "Saturating int8 accumulator, dot in quarters (forward / reverse)"
  IO.println s!"{kernel forward sat8 lhs rhs / units} / {kernel backward sat8 lhs rhs / units}"

private def invalid : IO UInt32 := do
  IO.eprintln usage
  return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["demo"] => demo
  | ["--help"] => IO.println usage
  | "table" :: fmt :: scale :: flags =>
    let some f := format? fmt | return ← invalid
    let some s := scale.toNat? | return ← invalid
    unless flags.isEmpty || (f == .int8 && flags == ["symmetric"]) do return ← invalid
    if h : s < 256 then table f ⟨s, h⟩ (if flags.isEmpty then .full else .symmetric)
    else return ← invalid
  | "analyze" :: shift :: nums =>
    let some xs := shift.toNat?.bind (parseBlock · nums) | return ← invalid
    IO.println (analyze xs).compress
  | "dot" :: shift :: nums =>
    unless nums.length == 64 do return ← invalid
    let some d := shift.toNat? | return ← invalid
    let some x := parseBlock d (nums.take 32) | return ← invalid
    let some y := parseBlock d (nums.drop 32) | return ← invalid
    IO.println (dotReport x y).compress
  | _ => return ← invalid
  return 0
