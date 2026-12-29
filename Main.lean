import Lean.Data.Json
import Microscaling

open MX
open Lean (Json toJson)

private def usage : String :=
  "mx demo [e5m2|int8|ggml]\nmx batch\nmx widths\nmx table FORMAT SCALE_BYTE [symmetric]\n" ++
  "mx round FORMAT SCALE_BYTE {sat|nonsat} {SHIFT|f32} N...\nmx encode32 FORMAT WORD...\n" ++
  "mx optimize {int8|int8-symmetric} SHIFT N...\n" ++
  "mx analyze [FORMAT] SHIFT N...\nmx dot [LEFT [RIGHT]] SHIFT X1 ... X32 Y1 ... Y32\n" ++
  "mx packed-dot LEFT RIGHT SCALE_X SCALE_Y X_BYTES... Y_BYTES...\n" ++
  "mx ggml-dot {split|fused} MXHEX Q8HEX [MXHEX Q8HEX ...]\n" ++
  "mx ggml-check {split|fused} MXHEX Q8HEX WORD [MXHEX Q8HEX WORD ...]\n" ++
  "Use e2m1, e2m3, e3m2, e4m3, e5m2, int8 (full), or int8-symmetric.\n" ++
  "N, X, Y are integer numerators over 2^SHIFT, SHIFT = 0..149. Analyze zero-pads 1..32 inputs.\n" ++
  "FP8 and INT8 round also accept nan, inf, -inf. Only FP8 supports nonsat.\n" ++
  "Use decimal byte lists for packed-dot. MXHEX and Q8HEX take 34 and 68 hex digits respectively.\n" ++
  "Use eight hex digits per binary32 word with f32, encode32 or ggml-check.\n" ++
  "Batch accepts round, encode32, analyze, optimize, dot, packed-dot, ggml-dot and ggml-check, one command per input line."

private def profile? : String → Option Profile
  | "e2m1" => some (.fp .e2m1)
  | "e2m3" => some (.fp .e2m3)
  | "e3m2" => some (.fp .e3m2)
  | "e4m3" => some (.fp .e4m3)
  | "e5m2" => some (.fp .e5m2)
  | "int8" | "int8-full" | "int8-asymmetric" => some (.int8 .full)
  | "int8-symmetric" => some (.int8 .symmetric)
  | _ => none

private def profileName : Profile → String
  | .fp .e2m1 => "e2m1"
  | .fp .e2m3 => "e2m3"
  | .fp .e3m2 => "e3m2"
  | .fp .e4m3 => "e4m3"
  | .fp .e5m2 => "e5m2"
  | .int8 .full => "int8"
  | .int8 .symmetric => "int8-symmetric"

private def widths : IO Unit := do
  let kinds : List Profile := [.fp .e2m1, .fp .e2m3, .fp .e3m2, .fp .e4m3, .fp .e5m2,
    .int8 .full, .int8 .symmetric]
  IO.println (String.intercalate "," ("left/right" :: kinds.map profileName))
  for a in kinds do
    IO.println (String.intercalate "," (profileName a :: kinds.map fun b => toString (Profile.width a b)))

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

private def encode32 (k : Profile) (args : List String) : Option Json := do
  guard (1 ≤ args.length && args.length ≤ 32)
  let bits ← args.mapM word?
  let ws : Block FP.Binary32.Word := fun i => bits[i.val]?.getD 0
  let special := bits.any FP.Binary32.special
  let adj := if special then false else k.best (FP.Binary32.inputs ws)
  let enc := k.encode32 adj ws
  let packed := k.packBits enc.lanes
  return Json.mkObj [
    ("adjustment", if special then Json.null else toJson adj.toNat),
    ("scale_byte", toJson enc.scale.val),
    ("codes", toJson (List.ofFn fun i => (enc.lanes i).val)),
    ("packed", toJson (List.ofFn fun i => (packed i).val))]

private def roundCodes (k : Profile) (s : Scale) (mode : FP.Mode) (shift : Nat)
    (args : List String) : Option Json := do
  guard (shift ≤ 149 && !args.isEmpty)
  let unit : Int := 2 ^ (149 - shift)
  let codes ← args.mapM fun arg => do
    let src ← source? unit arg
    match k with
    | .fp .e4m3 => return (FP.Eight.e4m3.scalar mode s src).val
    | .fp .e5m2 => return (FP.Eight.e5m2.scalar mode s src).val
    | .int8 r => return (INT8.scalar r s src).code.val
    | .fp k =>
      guard (mode == .sat)
      let .finite x := src | none
      return (FP.round k s x).code.val
  return toJson codes

private def packedFields (k : Profile) (p : k.Packed) (limit loss : Nat) : List (String × Json) :=
  let s := k.scale p
  [("scale_byte", toJson s.val),
    ("scale_exponent", toJson s.exponent),
    ("packed", toJson (List.ofFn fun i => (k.data p i).val)),
    ("reconstructed_ticks", toJson (List.ofFn fun i => toString (k.values p i))),
    ("error_bound_ticks", toJson (toString limit)),
    ("sse_ticks2", toJson (toString loss))]

private def report (k : Profile) (xs : Block Int) (a legacy : Bool) : Json :=
  let p := k.compress a xs
  let limit := if legacy then FP.uniformBudget .e2m1 a (k.scale p) else k.budget a xs
  Json.mkObj (("adjustment", toJson a.toNat) :: packedFields k p limit (k.loss a xs))

private def optimizeReport (r : IntRange) (xs : Block Int) : Json :=
  let p := INT8.optimize r xs
  let limit := INT8.worst r p.scale (INT8.negPeak xs) (INT8.posPeak xs)
  let delta := p.scale.exponent - (INT8.choose false (peak xs)).exponent
  Json.mkObj (("exponent_delta", toJson delta) :: packedFields (.int8 r) p limit (p.sse xs))

private def analyze (k : Profile) (xs : Block Int) (legacy : Bool) : Json :=
  Json.mkObj [("best_adjustment", toJson (k.best xs).toNat),
    ("profiles", toJson [report k xs false legacy, report k xs true legacy])]

private def dotReport (a b : Profile) (x y : Block Int) (legacy : Bool) : Json :=
  let u := a.best x
  let v := b.best y
  let q := Profile.fixedDot forward a b (a.compress u x) (b.compress v y)
  let bound := if legacy then FP4.dotBound u v x y else Profile.dotBound a b u v x y
  let extra := if legacy then [] else [("accumulator_bits", toJson (Profile.width a b))]
  Json.mkObj (extra ++ [("adjustments", toJson [u.toNat, v.toNat]),
    ("exact_ticks2", toJson (toString (dot x y))),
    ("quantized_ticks2", toJson (toString q)),
    ("error_bound_ticks2", toJson (toString bound))])

private def packed? (k : Profile) (scale : String) (data : List String) : Option k.Packed := do
  let s ← byte? scale
  let bs ← data.mapM byte?
  if h : bs.length = 4 * k.format.width then
    k.parse? s fun i => bs[i.val]'(h.symm ▸ i.isLt)
  else none

private def packedReport (a b : Profile) (sx sy : String) (data : List String) : Option Json := do
  let n := 4 * a.format.width
  let x ← packed? a sx (data.take n)
  let y ← packed? b sy (data.drop n)
  let w := Profile.width a b
  return Json.mkObj [("accumulator_bits", toJson w),
    ("coefficient_sum", toJson (toString (Profile.mac a b w forward.lanes x y).toInt)),
    ("dot_ticks2", toJson (toString (Profile.fixedDot forward a b x y)))]

private def ggmlPolicy? : String → Option GGML.Policy
  | "split" => some .split
  | "fused" => some .fused
  | _ => none

private def hexBytes? (raw : String) (bytes : Nat) : Option (List Byte) := do
  guard (raw.length == bytes * 2 && raw.toList.all Char.isHexDigit)
  let ds := raw.toLower.toList.map fun c =>
    if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  (List.range bytes).mapM fun i => do
    let n := (← ds[2*i]?) * 16 + (← ds[2*i+1]?)
    if h : n < 256 then some ⟨n, h⟩ else none

private def ggmlPair? (x y : String) : Option GGML.Pair := do
  let buf := ((← hexBytes? x 17) ++ (← hexBytes? y 34)).toArray
  if h : buf.size = 51 then
    GGML.parse? (fun i => buf[i.val]'(h.symm ▸ i.isLt))
  else none

private def bitsHex (w : FP.Binary32.Word) : String :=
  String.ofList ((List.range 8).reverse.map fun i =>
    let nibble := w.val / 16^i % 16
    Char.ofNat (if nibble < 10 then '0'.toNat + nibble else 'a'.toNat + nibble - 10))

private def overflowJson (index : Nat) (s : GGML.Stage) : Json :=
  let stage := match s with
    | .scale => "scale"
    | .product => "product"
    | .accumulation => "accumulation"
  Json.mkObj [("valid", toJson false), ("index", toJson index),
    ("reason", toJson "overflow"), ("stage", toJson stage)]

private def ggmlSuccess (r : GGML.Summary) : Json :=
  Json.mkObj [("valid", toJson true), ("blocks", toJson r.blocks),
    ("word", toJson (bitsHex r.word)), ("unit_exponent", toJson (-152 : Int)),
    ("ideal", toJson (toString r.ideal)), ("rounded", toJson (toString r.rounded)),
    ("abs_error", toJson (toString r.absError)), ("bound", toJson (toString r.bound))]

private def ggmlReport (policy : GGML.Policy) (ps : List GGML.Pair) : Json :=
  match GGML.run policy ps with
  | .ok z => ggmlSuccess (GGML.summary ps z)
  | .error d => overflowJson d.index d.stage

private def ggmlDot? (policy : GGML.Policy) (args : List String) : Option Json := do
  guard (!args.isEmpty && args.length % 2 == 0)
  let buf := args.toArray
  let ps ← (List.range (args.length / 2)).mapM fun i => do
    ggmlPair? (← buf[2*i]?) (← buf[2*i+1]?)
  return ggmlReport policy ps

private def ggmlCheck? (policy : GGML.Policy) (args : List String) : Option Json := do
  guard (!args.isEmpty && args.length % 3 == 0)
  let buf := args.toArray
  let blocks ← (List.range (args.length / 3)).mapM fun i => do
    let mx ← hexBytes? (← buf[3*i]?) 17
    let q8 ← hexBytes? (← buf[3*i+1]?) 34
    let w ← word? (← buf[3*i+2]?)
    return GGML.Packet.mk (mx.map Fin.val) (q8.map Fin.val) w.val
  match (GGML.Capture.mk policy (32 * blocks.length) blocks).replay with
  | .malformed => none
  | .accepted r => return ggmlSuccess r
  | .rejected d =>
    match d.problem with
    | .overflow s => return overflowJson d.index s
    | .mismatch expected observed =>
      return Json.mkObj [("valid", toJson false), ("index", toJson d.index),
        ("reason", toJson "mismatch"), ("expected", toJson (bitsHex expected)),
        ("observed", toJson (bitsHex observed))]

open GGML.Examples in
private def demoGGML : IO Unit := do
  for (label, ps) in [("Cancellation", cancellation), ("Contraction", contraction),
      ("Half a subnormal", tiny), ("Overflow avoided by fusion", rescue)] do
    IO.println label
    for (name, mode) in [("Split", GGML.Policy.split), ("Fused", GGML.Policy.fused)] do
      IO.println s!"  {name} {(ggmlReport mode ps).compress}"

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

private def demoInt8 : IO Unit := do
  let x := INT8.Examples.tailBlock
  IO.println "MXINT8 on [-511/256, 5/512, 0, ...]. SSE in units of (1/512)^2."
  IO.println "Range\t\tS\tq0\tq1\tSSE\tbest"
  for r in [IntRange.full, .symmetric] do
    let name := if r == .full then "[-128,127]" else "[-127,127]"
    for a in [false, true] do
      let p := INT8.compress r a x
      let scale := 64 * (INT8.step p.scale : Int) / Examples.one
      let loss := INT8.loss r a x / ((2^140)^2)
      let win := if a == INT8.best r x then "*" else ""
      IO.println s!"{name}\t{scale}\t{p.ints 0}\t{p.ints 1}\t{loss}\t{win}"
  let f := Profile.Examples.full
  let p := f.extreme
  IO.println "32 copies of -128 per operand, coefficient sum before scaling"
  for w in [20, 21] do
    IO.println s!"{w}-bit signed MAC  {(Profile.mac f f w forward.lanes p p).toInt}"

private def invalid : IO UInt32 := do
  IO.eprintln usage
  return 2

private def takeProfile : List String → Option Profile × List String
  | [] => (none, [])
  | arg :: rest => match profile? arg with
    | some k => (some k, rest)
    | none => (none, arg :: rest)

private def jsonCommand? (args : List String) : Option Json := do
  match args with
  | "round" :: fmt :: scale :: mode :: shift :: nums =>
    let k ← profile? fmt
    let s ← (byte? scale).bind readScale
    let fp8 := k == .fp .e4m3 || k == .fp .e5m2
    guard (!nums.isEmpty && (mode == "sat" || (mode == "nonsat" && fp8)))
    let m : FP.Mode := if mode == "sat" then .sat else .nonsat
    if shift == "f32" then
      let ws ← nums.mapM word?
      return toJson (ws.map fun w => match k with
        | .fp kind => (FP.Binary32.scalar kind m s w).val
        | .int8 r => (INT8.Binary32.scalarBits r s w).val)
    roundCodes k s m (← shift.toNat?) nums
  | "encode32" :: fmt :: words => encode32 (← profile? fmt) words
  | "optimize" :: fmt :: shift :: nums =>
    let .int8 r ← profile? fmt | none
    let xs ← shift.toNat?.bind (parseBlock · nums)
    return optimizeReport r xs
  | "analyze" :: rest =>
    let (k, tail) := takeProfile rest
    let shift :: nums := tail | none
    let xs ← shift.toNat?.bind (parseBlock · nums)
    return analyze (k.getD (.fp .e2m1)) xs k.isNone
  | "dot" :: rest =>
    let (left, next) := takeProfile rest
    let (right, tail) := takeProfile next
    let shift :: nums := tail | none
    guard (nums.length == 64)
    let d ← shift.toNat?
    let x ← parseBlock d (nums.take 32)
    let y ← parseBlock d (nums.drop 32)
    let a := left.getD (.fp .e2m1)
    return dotReport a (right.getD a) x y left.isNone
  | "ggml-dot" :: mode :: data => ggmlDot? (← ggmlPolicy? mode) data
  | "ggml-check" :: mode :: data => ggmlCheck? (← ggmlPolicy? mode) data
  | "packed-dot" :: left :: right :: sx :: sy :: data =>
    packedReport (← profile? left) (← profile? right) sx sy data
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
  | ["demo", "ggml"] => demoGGML
  | ["demo", "int8"] => demoInt8
  | ["widths"] => widths
  | ["--help"] => IO.println usage
  | "table" :: fmt :: scale :: flags =>
    let some k := profile? fmt | return ← invalid
    let some s := byte? scale | return ← invalid
    unless flags.isEmpty || (fmt == "int8" && flags == ["symmetric"]) do return ← invalid
    let r := if k == .int8 .symmetric || !flags.isEmpty then IntRange.symmetric else .full
    table k.format s r
  | ["batch"] => return ← batch
  | _ =>
    let some result := jsonCommand? args | return ← invalid
    IO.println result.compress
  return 0
