import Lean.Data.Json
import Microscaling

open MX
open Lean (Json toJson)

private def usage : String :=
  "mx demo [e5m2]\nmx batch\nmx widths\nmx table FORMAT SCALE_BYTE [symmetric]\n" ++
  "mx round FORMAT SCALE_BYTE {sat|nonsat} {SHIFT|f32} N...\nmx encode32 FORMAT WORD...\n" ++
  "mx analyze [FORMAT] SHIFT N...\nmx dot [LEFT [RIGHT]] SHIFT X1 ... X32 Y1 ... Y32\n" ++
  "mx packed-dot LEFT RIGHT SCALE_X SCALE_Y X_BYTES... Y_BYTES...\n" ++
  "Formats: e2m1, e2m3, e3m2, e4m3, e5m2 (table also accepts int8).\n" ++
  "N, X, Y are integer numerators over 2^SHIFT, SHIFT = 0..149. Analyze zero-pads 1..32 inputs.\n" ++
  "FP8 round also accepts nan, inf, -inf. Only FP8 supports nonsat. Bytes are decimal.\n" ++
  "Use eight hex digits per binary32 word with f32 or encode32.\n" ++
  "Batch accepts round, encode32, analyze, dot and packed-dot, one command per input line."

private def kind? : String → Option FP.Kind
  | "e2m1" => some .e2m1
  | "e2m3" => some .e2m3
  | "e3m2" => some .e3m2
  | "e4m3" => some .e4m3
  | "e5m2" => some .e5m2
  | _ => none

private def kindName : FP.Kind → String
  | .e2m1 => "e2m1"
  | .e2m3 => "e2m3"
  | .e3m2 => "e3m2"
  | .e4m3 => "e4m3"
  | .e5m2 => "e5m2"

private def widths : IO Unit := do
  let kinds : List FP.Kind := [.e2m1, .e2m3, .e3m2, .e4m3, .e5m2]
  IO.println (String.intercalate "," ("left/right" :: kinds.map kindName))
  for a in kinds do
    IO.println (String.intercalate "," (kindName a :: kinds.map fun b => toString (FP.width a b)))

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

private def byte? (arg : String) : Option Byte := do
  let n ← arg.toNat?
  if h : n < 256 then some ⟨n, h⟩ else none

private def parseBlock (shift : Nat) (args : List String) : Option (Block Int) := do
  guard (shift ≤ 149 && 1 ≤ args.length && args.length ≤ 32)
  let nums ← args.mapM String.toInt?
  let x : Block Int := fun i => nums[i.val]?.getD 0 * 2 ^ (149 - shift)
  guard (peak x ≤ max32)
  return x

private def source? (unit : Int) : String → Option Source
  | "nan" => some .nan
  | "inf" | "+inf" => some (.inf false)
  | "-inf" => some (.inf true)
  | arg => arg.toInt?.map fun n => .finite (n * unit)

private def word? (arg : String) : Option FP.Binary32.Word := do
  let digits := (arg.toLower.dropPrefix "0x").toString.toList
  guard (digits.length == 8 && digits.all Char.isHexDigit)
  let bits := digits.foldl (fun n c =>
    n * 16 + if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10) 0
  if h : bits < 2^32 then some ⟨bits, h⟩ else none

private def encode32 (k : FP.Kind) (args : List String) : Option Json := do
  guard (1 ≤ args.length && args.length ≤ 32)
  let bits ← args.mapM word?
  let ws : Block FP.Binary32.Word := fun i => bits[i.val]?.getD 0
  let special := bits.any FP.Binary32.special
  let adj := if special then false else FP.best k (FP.Binary32.inputs ws)
  let enc := FP.Binary32.encode k adj ws
  let packed := FP.packBits k enc.lanes
  return Json.mkObj [
    ("adjustment", if special then Json.null else toJson adj.toNat),
    ("scale_byte", toJson enc.scale.val),
    ("codes", toJson (List.ofFn fun i => (enc.lanes i).val)),
    ("packed", toJson (List.ofFn fun i => (packed i).val))]

private def roundCodes (k : FP.Kind) (s : Scale) (mode : FP.Mode) (shift : Nat)
    (args : List String) : Option Json := do
  guard (shift ≤ 149 && !args.isEmpty)
  let unit : Int := 2 ^ (149 - shift)
  let codes ← args.mapM fun arg => do
    let src ← source? unit arg
    match k with
    | .e4m3 => return (FP.Eight.e4m3.scalar mode s src).val
    | .e5m2 => return (FP.Eight.e5m2.scalar mode s src).val
    | _ =>
      guard (mode == .sat)
      let .finite x := src | none
      return (FP.round k s x).code.val
  return toJson codes

private def report (k : FP.Kind) (xs : Block Int) (a legacy : Bool) : Json :=
  let p := FP.compress k a xs
  let limit := if legacy then FP.uniformBudget k a p.scale else FP.budget k a xs
  Json.mkObj [
    ("adjustment", toJson a.toNat),
    ("scale_byte", toJson p.scale.val),
    ("scale_exponent", toJson p.scale.exponent),
    ("packed", toJson (List.ofFn fun i => (p.data i).val)),
    ("reconstructed_ticks", toJson (List.ofFn fun i => toString (p.values i))),
    ("error_bound_ticks", toJson (toString limit)),
    ("sse_ticks2", toJson (toString (FP.loss k a xs)))]

private def analyze (k : FP.Kind) (xs : Block Int) (legacy : Bool) : Json :=
  Json.mkObj [("best_adjustment", toJson (FP.best k xs).toNat),
    ("profiles", toJson [report k xs false legacy, report k xs true legacy])]

private def dotReport (a b : FP.Kind) (x y : Block Int) (legacy : Bool) : Json :=
  let u := FP.best a x
  let v := FP.best b y
  let q := FP.fixedDot forward (FP.compress a u x) (FP.compress b v y)
  let bound := if legacy then FP4.dotBound u v x y else FP.dotBound a b u v x y
  let extra := if legacy then [] else [("accumulator_bits", toJson (FP.width a b))]
  Json.mkObj (extra ++ [("adjustments", toJson [u.toNat, v.toNat]),
    ("exact_ticks2", toJson (toString (dot x y))),
    ("quantized_ticks2", toJson (toString q)),
    ("error_bound_ticks2", toJson (toString bound))])

private def packed? (k : FP.Kind) (scale : String) (data : List String) : Option (FP.Packed k) := do
  let s ← byte? scale
  let bs ← data.mapM byte?
  if h : bs.length = 4 * k.format.width then
    FP.parse? k s fun i => bs[i.val]'(h.symm ▸ i.isLt)
  else none

private def packedReport (a b : FP.Kind) (sx sy : String) (data : List String) : Option Json := do
  let n := 4 * a.format.width
  let x ← packed? a sx (data.take n)
  let y ← packed? b sy (data.drop n)
  let w := FP.width a b
  return Json.mkObj [("accumulator_bits", toJson w),
    ("coefficient_sum", toJson (toString (FP.mac w forward.lanes x y).toInt)),
    ("dot_ticks2", toJson (toString (FP.fixedDot forward x y)))]

private def demo : IO Unit := do
  IO.println "One 7.5, n copies of 0.5, then zeros. The probe reads lane 0."
  IO.println "n\tadj\tS\tSSE (quarters)\tdot\tbest SSE"
  for n in ([0, 7, 8, 31] : List Lane) do
    let x := Examples.outlier n
    let one := Examples.one
    for a in [false, true] do
      let p := FP4.compress a x
      let q := FP4.kernel forward (· + ·) p (FP4.compress false Examples.probe)
      let quarters := FP4.loss a x / ((one / 2).natAbs ^ 2)
      let win := if a == FP4.best x then "*" else ""
      IO.println s!"{n.val}\t{a.toNat}\t{2 * FP4.step p.scale / one}\t{quarters}\t\t{q / (one*one)}\t{win}"
  let units := (Examples.one / 2) ^ 2
  IO.println "Saturating int8 accumulator, dot in quarters (forward / reverse)"
  let f := FP4.kernel forward Examples.sat8 Examples.lhs Examples.rhs
  let b := FP4.kernel backward Examples.sat8 Examples.lhs Examples.rhs
  IO.println s!"{f / units} / {b / units}"

private def demo8 : IO Unit := do
  let x := FP.Examples.maxBlock
  let p := FP.compress .e5m2 (FP.best .e5m2 x) x
  let u := Examples.one ^ 2
  let small := (FP.mac 64 forward.lanes p p).toInt * (FP.step .e5m2 p.scale)^2
  IO.println "MXFP8 E5M2, two blocks of 32 copies of 57344"
  IO.println s!"Scale byte {p.scale.val}, first code {(p.data ⟨0, by decide⟩).val}"
  IO.println s!"Exact dot          {dot x x / u}"
  IO.println s!"{FP.width .e5m2 .e5m2}-bit signed MAC  {FP.fixedDot forward p p / u}"
  IO.println s!"64-bit signed MAC  {small / u}"

private def invalid : IO UInt32 := do
  IO.eprintln usage
  return 2

private def takeKind : List String → Option FP.Kind × List String
  | [] => (none, [])
  | arg :: rest => match kind? arg with
    | some k => (some k, rest)
    | none => (none, arg :: rest)

private def jsonCommand? (args : List String) : Option Json := do
  match args with
  | "round" :: fmt :: scale :: mode :: shift :: nums =>
    let k ← kind? fmt
    let s ← (byte? scale).bind readScale
    guard (!nums.isEmpty && (mode == "sat" || (mode == "nonsat" && k.format.width == 8)))
    let m : FP.Mode := if mode == "sat" then .sat else .nonsat
    if shift == "f32" then
      let ws ← nums.mapM word?
      return toJson (ws.map fun w => (FP.Binary32.scalar k m s w).val)
    roundCodes k s m (← shift.toNat?) nums
  | "encode32" :: fmt :: words => encode32 (← kind? fmt) words
  | "analyze" :: rest =>
    let (k, tail) := takeKind rest
    let shift :: nums := tail | none
    let xs ← shift.toNat?.bind (parseBlock · nums)
    return analyze (k.getD .e2m1) xs k.isNone
  | "dot" :: rest =>
    let (left, next) := takeKind rest
    let (right, tail) := takeKind next
    let shift :: nums := tail | none
    guard (nums.length == 64)
    let d ← shift.toNat?
    let x ← parseBlock d (nums.take 32)
    let y ← parseBlock d (nums.drop 32)
    let a := left.getD .e2m1
    return dotReport a (right.getD a) x y left.isNone
  | "packed-dot" :: left :: right :: sx :: sy :: data =>
    packedReport (← kind? left) (← kind? right) sx sy data
  | _ => none

/-- One JSON response per line. An invalid line yields null and sets exit 2,
while preserving alignment of all following responses. -/
private def batch : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut status := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let args := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    match jsonCommand? args with
    | some result => output.putStrLn result.compress
    | none =>
      status := 2
      output.putStrLn "null"
    output.flush
  return status

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["demo"] => demo
  | ["demo", "e5m2"] => demo8
  | ["widths"] => widths
  | ["--help"] => IO.println usage
  | "table" :: fmt :: scale :: flags =>
    let some f := if fmt == "int8" then some Format.int8 else (kind? fmt).map FP.Kind.format
      | return ← invalid
    let some s := byte? scale | return ← invalid
    unless flags.isEmpty || (f == .int8 && flags == ["symmetric"]) do return ← invalid
    table f s (if flags.isEmpty then .full else .symmetric)
  | ["batch"] => return ← batch
  | _ =>
    let some result := jsonCommand? args | return ← invalid
    IO.println result.compress
  return 0
