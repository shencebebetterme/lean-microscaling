import Microscaling.Narrow.Dot

/- Test transport only. Each row has two 70-byte terms (scale, 32 raw
codes, scale, 32 raw codes, little-endian word), then a 32-bit accumulator,
two 16-bit outputs and an independently predicted verdict byte. -/
open MX.Narrow

private def byte (data : ByteArray) (i : Nat) : Nat :=
  if h : i < data.size then data[i].toNat else 256

private def u16 (data : ByteArray) (i : Nat) :=
  byte data i + 256 * byte data (i+1)

private def u32 (data : ByteArray) (i : Nat) :=
  u16 data i + 65536 * u16 data (i+2)

private def operand? (data : ByteArray) (i : Nat) : Option Operand :=
  let scale := byte data i
  let codes := (List.range 32).map fun j => byte data (i+1+j)
  if valid : scale < 255 ∧ codes.length = 32 ∧ ∀ c ∈ codes, c < 16 then
    some ⟨scale, codes, valid⟩
  else none

private def term? (data : ByteArray) (i : Nat) : Option Term := do
  return ⟨← operand? data i, ← operand? data (i+33), u32 data (i+66)⟩

private def sample? (data : ByteArray) (i : Nat) : Option Record := do
  return ⟨[← term? data i, ← term? data (i+70)], u32 data (i+140), u16 data (i+144), u16 data (i+146)⟩

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one data path")
  let data ← IO.FS.readBinFile path
  unless data.size > 0 && data.size % 149 == 0 do throw (IO.userError "bad length")
  let mut errors := 0
  for i in [:data.size:149] do
    let some sample := sample? data i | throw (IO.userError s!"bad record at byte {i}")
    let expected := byte data (i+148)
    let verdict := sample.verdict
    match expected, verdict with
    | 0, .accepted | 2, .block | 3, .accumulator | 4, .cast | 5, .comparison => pure ()
    | 1, .doubleRounding => errors := errors + 1
    | _, _ => throw (IO.userError s!"row {i/149}: expected {expected}, got {repr verdict}")
  IO.println s!"{data.size/149} rows, {errors} double roundings"
