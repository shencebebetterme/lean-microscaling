import Microscaling.INT8.Packed

/-! Exact mathematical values versus the finite binary32 range.
Only one legal scale/byte pair can require the decoder's overflow policy. -/
namespace MX.INT8

set_option exponentiation.threshold 512

theorem outside32_iff {r : IntRange} (s : Scale) (q : Coeff r) :
    max32 < (q.value s).natAbs ↔ s.val = 254 ∧ q.z = -128 := by
  simp only [Coeff.value, Int.natAbs_mul, Int.natAbs_natCast, step_pow]
  constructor
  · intro h
    have hl := q.lo
    have hb := lower_bounds r
    have hu := q.hi
    have he : s.val = 254 := by
      apply Classical.byContradiction
      intro hn
      have h₁ := Nat.mul_le_mul (show q.z.natAbs ≤ 128 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show s.val + 16 ≤ 269 by omega))
      exact Nat.not_lt_of_le (Nat.le_trans h₁ (by decide)) h
    refine ⟨he, ?_⟩
    apply Classical.byContradiction
    intro hn
    have h₂ := Nat.mul_le_mul (show q.z.natAbs ≤ 127 by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show s.val + 16 ≤ 270 by omega))
    exact Nat.not_lt_of_le (Nat.le_trans h₂ (by decide)) h
  · rintro ⟨he, hz⟩
    rw [he, hz]
    decide

theorem symmetric_fits (s : Scale) (q : Coeff .symmetric) :
    (q.value s).natAbs ≤ max32 := by
  have h : -127 ≤ q.z := q.lo
  have := outside32_iff s q
  omega

theorem decode_policy {r : IntRange} (s : Scale) (qs : Block (Coeff r)) (i : Lane)
    (overflow : Int → Value) :
    decode { intRange := r, overflow } (f := .int8) ⟨s.castSucc, fun j => (qs j).code⟩ i =
      if s.val = 254 ∧ (qs i).z = -128 then overflow ((qs i).value s)
      else .finite ((qs i).value s) := by
  have he : (qs i).z * 1024 * 2 ^ (s.val + 6) = (qs i).value s := by
    rw [Coeff.value, step_units, Int.mul_assoc]
  simp only [decode, readScale_encode, element_code, scaleValue, he, ← outside32_iff]
  split <;> split <;> first | rfl | omega

/-- A finite binary32 input can actually round to −2¹²⁸. At this peak
both scale choices clamp to byte 254. -/
theorem negative_max32 (adj : Bool) :
    (round .full (choose adj max32) (-(max32 : Int))).value (choose adj max32) =
      -(2^277 : Int) := by
  rw [choose_top adj max32 (by decide), Coeff.value,
    (extra_iff 254 (-(max32 : Int))).mpr (by decide)]
  decide

/-- At the other endpoint upper clamping prevents a universal
half-step guarantee, even with adjustment. -/
theorem positive_max32 (r : IntRange) :
    half (choose true max32) < error r (choose true max32) max32 := by
  rw [choose_top true max32 (by decide)]
  have h : (last r).value 254 ≤ (max32 : Int) := by rw [last_value]; decide
  rw [error, saturate_high r 254 _ h, last_value]
  decide

end MX.INT8
