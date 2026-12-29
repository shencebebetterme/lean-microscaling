import Microscaling.GGML.Reduce

/-! Packed examples. Each nonzero lane uses a doubled FP4 coefficient. -/
namespace MX.GGML.Examples

/-- A single active lane with doubled coefficient 1 and half delta +1. -/
def one (e : Scale) (q : Byte) : Pair :=
  ⟨e, fun i => if i = 0 then 1 else 0, 0x3c00, by decide,
    fun i => if i = 0 then q else 0⟩

/-- 2²⁴ + 1 − 2²⁴. The second addition loses the unit on a tie. -/
def cancellation : List Pair := [one 152 1, one 128 1, one 152 255]

/-- A first addend 1/1024, followed by 17005 × 1025/1024.
Rounding this product before adding loses the low bit. -/
def contraction : List Pair :=
  [one 118 1,
   ⟨128, fun i => if i.val < 12 then 7 else if i.val = 12 then 1 else 0,
    0x3c01, by decide,
    fun i => if i.val < 11 then 127 else if i.val = 11 then 20 else if i.val = 12 then 1 else 0⟩]

/-- The product of the two scales is half the least binary32 subnormal.
Rounding to zero before multiplying by two loses an entire subnormal. -/
def tiny : List Pair :=
  [⟨2, fun i => if i = 0 then 1 else 0, 1, by decide, fun i => if i = 0 then 2 else 0⟩]

def observed (policy : Policy) (xs : List Pair) : Option Nat :=
  match run policy xs with
  | .error _ => none
  | .ok z => some z.total.word.val

theorem half_step : ideal tiny = 8 ∧ observed .split tiny = some 0 := by decide +kernel

theorem lost_one : ideal cancellation = 2^152 ∧ observed .split cancellation = some 0 ∧
    observed .split [one 152 1, one 152 255, one 128 1] = some 0x3f800000 := by decide +kernel

theorem fused_differs : ideal contraction = 17430126 * 2^142 ∧
    observed .split contraction = some 0x4684fb36 ∧
    observed .fused contraction = some 0x4684fb37 := by decide +kernel

/-- Each lane attains (+1536) as (−12) × (−128). -/
def largest : Pair := ⟨128, fun _ => 255, 0x3c00, by decide, fun _ => 128⟩

theorem wraps : largest.sum = 49152 ∧
    (MAC.mac 16 forward.lanes largest.left largest.right).toInt = -16384 := by
  decide +kernel

/-- The exact second product is 2¹²⁸, but its sum with the first block
is 2¹²⁷, still finite. -/
def rescue := [one 254 254, one 254 4]

theorem fused_rescues : observed .split rescue = none ∧
    observed .fused rescue = some 0x7f000000 := by decide +kernel

end MX.GGML.Examples
