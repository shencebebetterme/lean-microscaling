import Microscaling.INT8.Binary32
import Microscaling.INT8.BitRound

/-! A second scalar encoder operating on 32-bit binary32 fields.
Only the comparison proof expands a finite input to 2⁻¹⁴⁹ ticks. -/
namespace MX.INT8.Binary32

open MX.FP.Binary32 (Word negative exponent fraction special magnitude ticks source source_finite)

def signBit (w : Word) := (BitVec.ofFin w).msb
def expField (w : Word) := ((BitVec.ofFin w >>> 23) &&& 255#32).toNat
def fracField (w : Word) := BitVec.ofFin w &&& 0x7fffff#32

def significand (w : Word) : BitVec 32 :=
  fracField w + (if expField w = 0 then 0#32 else 0x800000#32)

theorem sign_eq (w : Word) : signBit w = negative w := by
  rw [signBit, BitVec.msb_eq_decide, BitVec.toNat_ofFin]
  rfl

theorem exp_eq (w : Word) : expField w = exponent w := by
  rw [expField, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofFin,
    Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem frac_eq (w : Word) : (fracField w).toNat = fraction w := by
  rw [fracField, BitVec.toNat_and, BitVec.toNat_ofFin]
  exact Nat.and_two_pow_sub_one_eq_mod _ 23

theorem significand_eq (w : Word) :
    (significand w).toNat = if exponent w = 0 then fraction w else 2^23 + fraction w := by
  have hf : fraction w < 2^23 := Nat.mod_lt _ (by decide)
  rw [significand, BitVec.toNat_add, frac_eq, exp_eq]
  split
  · rw [BitVec.toNat_zero]; omega
  · rw [show (0x800000#32).toNat = 2^23 by decide]; omega

theorem significand_bound (w : Word) : (significand w).toNat < 2^24 := by
  have hf : fraction w < 2^23 := Nat.mod_lt _ (by decide)
  rw [significand_eq]
  split <;> omega

theorem magnitude_eq (w : Word) :
    magnitude w = (significand w).toNat * 2^(exponent w - 1) := by
  rw [magnitude, significand_eq]
  split
  · next h => simp [h]
  · rfl

/-- A gap of zero implies saturation, above 24 even the leading
significand bit is below the midpoint. Only the remaining cases shift. -/
def roundBits (r : IntRange) (s : Scale) (w : Word) : Coeff r :=
  let gap := s.val + 16 - (expField w - 1)
  if gap = 0 then if signBit w then first r else last r
  else if 24 < gap then zero r
  else
    let q := BitRound.shift (significand w) (gap-1)
    clamp r (if signBit w then -(q.toNat : Int) else q.toNat)

private theorem large (s : Scale) (w : Word) (h : s.val + 16 ≤ exponent w - 1) :
    128 * step s ≤ magnitude w := by
  rw [magnitude_eq, step_pow]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) h)
  rw [significand_eq, ite_eq_right (show exponent w ≠ 0 by omega)]
  omega

private theorem small (s : Scale) (w : Word) (h : 24 < s.val + 16 - (exponent w - 1)) :
    magnitude w ≤ half s := by
  rw [magnitude_eq, half]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (significand_bound w))) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem roundBits_eq (r : IntRange) (s : Scale) (w : Word) :
    roundBits r s w = round r s (ticks w) := by
  simp only [roundBits, sign_eq, exp_eq]
  split
  · next h =>
      have hb := large s w (by omega)
      have hc := Nat.mul_le_mul_right (step s) (capacity_bounds r).2
      unfold ticks
      split
      · symm; apply saturate_low; rw [first_value]; omega
      · symm; apply saturate_high; rw [last_value]; omega
  split
  · next h =>
      symm
      apply small_zero
      rw [FP.Binary32.abs_ticks]
      exact small s w h
  · next h =>
      have he := BitRound.shift_nearest s (significand w) (significand_bound w)
        (s.val + 16 - (exponent w - 1) - 1) (exponent w - 1) (by omega) (by omega)
      rw [← magnitude_eq w] at he
      unfold round ticks
      split
      · rw [nearest_neg, he]
      · rw [he]

/-- Scalar special cases are decided from the same bit fields. -/
def scalarBits (r : IntRange) (s : Scale) (w : Word) : Byte :=
  if expField w = 255 then
    if (fracField w).toNat = 0 then
      if signBit w then (first r).code else (last r).code
    else (zero r).code
  else (roundBits r s w).code

theorem scalarBits_eq (r : IntRange) (s : Scale) (w : Word) :
    scalarBits r s w = scalar r s w := by
  simp only [scalarBits, exp_eq, frac_eq, sign_eq, roundBits_eq, scalar, source, special,
    decide_eq_true_eq]
  split
  · split
    · cases negative w <;> rfl
    · rfl
  · rfl

end MX.INT8.Binary32
