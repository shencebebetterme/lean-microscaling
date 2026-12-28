import Std

/-! OCP MX 1.1 §§5.1–5.4. The common element unit is 2⁻¹⁶, the smallest
E5M2 subnormal. One tick is 2⁻¹⁴⁹ so all finite binary32 inputs fit the grid.
A scale byte b thus multiplies the element integer by 2^(b + 6).
A separate constructor keeps negative zero observable at the decoder. -/
namespace MX

inductive Format where
  | e5m2 | e4m3 | e3m2 | e2m3 | e2m1 | int8
  deriving DecidableEq, Repr

def Format.width : Format → Nat
  | .e2m1 => 4
  | .e3m2 | .e2m3 => 6
  | _ => 8

abbrev Code (f : Format) := Fin (2 ^ f.width)
abbrev Byte := Fin 256
abbrev Scale := Fin 255
abbrev Lane := Fin 32
abbrev Block (α : Type) := Lane → α

structure Encoded (f : Format) where
  scale : Byte
  lanes : Block (Code f)

inductive Value where
  | finite (units : Int)
  | negZero
  | inf (negative : Bool)
  | nan
  | unused
  deriving DecidableEq, Repr

/-- The asymmetric profile permits the extra negative INT8 code. -/
inductive IntRange where
  | full | symmetric
  deriving DecidableEq, Repr

private def binary (raw signBit m bias : Nat) : Value :=
  let frac := raw % (2 ^ m)
  let exp := raw % signBit / (2 ^ m)
  let significand := if exp = 0 then frac else 2 ^ m + frac
  let units := significand * 2 ^ (16 + max 1 exp - bias - m)
  if raw < signBit then .finite units
  else if units = 0 then .negZero else .finite (-(units : Int))

/-- Element fields, before applying the shared scale. -/
def element (r : IntRange) : (f : Format) → Code f → Value
  | .e5m2, c =>
    if c.val % 128 = 124 then .inf (c.val ≥ 128)
    else if c.val % 128 > 124 then .nan else binary c.val 128 2 15
  | .e4m3, c => if c.val % 128 = 127 then .nan else binary c.val 128 3 7
  | .e3m2, c => binary c.val 32 2 3
  | .e2m3, c => binary c.val 32 3 1
  | .e2m1, c => binary c.val 8 1 1
  | .int8, c =>
    if r = .symmetric ∧ c.val = 128 then .unused
    else .finite ((if c.val < 128 then (c.val : Int) else (c.val : Int) - 256) * 1024)

def readScale (b : Byte) : Option Scale :=
  if h : b.val < 255 then some ⟨b.val, h⟩ else none

def Scale.exponent (s : Scale) : Int := (s.val : Int) - 127

theorem exponent_range (s : Scale) : -127 ≤ s.exponent ∧ s.exponent ≤ 127 := by
  unfold Scale.exponent
  omega

theorem readScale_encode (s : Scale) : readScale s.castSucc = some s := by
  simp [readScale, s.isLt]

/-- Largest finite binary32 value expressed in ticks. -/
def max32 : Nat := (2^24 - 1) * 2^(104 + 149)

structure Policy where
  intRange : IntRange := .full
  overflow : Int → Value := Value.finite

def scaleValue (p : Policy) (s : Scale) : Value → Value
  | .finite n =>
    let x := n * 2 ^ (s.val + 6)
    if x.natAbs ≤ max32 then .finite x else p.overflow x
  | v => v

def decode (p : Policy) {f : Format} (b : Encoded f) (i : Lane) : Value :=
  match readScale b.scale with
  | none => .nan
  | some s => scaleValue p s (element p.intRange f (b.lanes i))

theorem nan_block (p : Policy) {f : Format} (cs : Block (Code f)) (i : Lane) :
    decode p (f := f) ⟨255, cs⟩ i = .nan := by rfl

theorem decode_finite (p : Policy) {f : Format} (cs : Block (Code f))
    (i : Lane) (s : Scale) (n : Int) (hc : element p.intRange f (cs i) = .finite n)
    (hr : (n * 2 ^ (s.val + 6)).natAbs ≤ max32) :
    decode p (f := f) ⟨s.castSucc, cs⟩ i = .finite (n * 2 ^ (s.val + 6)) := by
  simp [decode, readScale_encode, hc, scaleValue, hr]

end MX
