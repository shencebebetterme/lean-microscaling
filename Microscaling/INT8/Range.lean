import Microscaling.INT8.Rounding

/-! Characterize the exact effect of allowing the extra negative code. -/
namespace MX.INT8

theorem nearest_le_iff (s : Scale) (x z : Int) :
    nearest s x ≤ z ↔
      x < z * step s + half s ∨ (x = z * step s + half s ∧ z % 2 = 0) := by
  have hc := centered s x
  have hp := step_pos s
  have hd : step s = 2 * half s := rfl
  by_cases hl : nearest s x < z
  · have := separated s hl
    omega
  by_cases he : nearest s x = z
  · rw [he] at hc ⊢; omega
  by_cases hn : nearest s x = z + 1
  · rw [hn, Int.add_mul, Int.one_mul] at hc; omega
  have h := separated s (show z + 1 < nearest s x by omega)
  rw [Int.add_mul, Int.one_mul] at h
  omega

theorem nearest_unique (s : Scale) (x z : Int) (h : (x - z * step s).natAbs ≤ half s)
    (he : (x - z * step s).natAbs = half s → z % 2 = 0) : nearest s x = z := by
  have hd : step s = 2 * half s := rfl
  have hu := nearest_le_iff s x z
  have hl := nearest_le_iff s x (z - 1)
  rw [Int.sub_mul, Int.one_mul] at hl
  omega

theorem nearest_neg (s : Scale) (x : Int) : nearest s (-x) = -nearest s x := by
  have h := centered s x
  apply nearest_unique <;> rw [Int.neg_mul] <;> omega

theorem small_zero (r : IntRange) (s : Scale) (x : Int) (hx : x.natAbs ≤ half s) :
    round r s x = zero r := by
  have he : nearest s x = 0 := nearest_unique s x 0 (by simpa) (by simp)
  apply Coeff.ext
  rw [round_clamp, he]
  have := lower_bounds r
  change _ = 0
  omega

theorem symmetric_odd (s : Scale) (x : Int) :
    (round .symmetric s (-x)).z = -(round .symmetric s x).z := by
  rw [round_clamp, round_clamp, nearest_neg]
  simp only [lower, capacity]
  omega

theorem symmetric_of_full (s : Scale) (x : Int) :
    (round .symmetric s x).z = max (-127) (round .full s x).z := by
  simp only [round_clamp, lower, capacity]
  omega

/-- At exactly −127.5 steps, −128 wins the tie in the full range. -/
theorem extra_iff (s : Scale) (x : Int) :
    (round .full s x).z = -128 ↔ x ≤ -255 * (half s : Int) := by
  have h := nearest_le_iff s x (-128)
  have hd : step s = 2 * half s := rfl
  simp only [round_clamp, lower, capacity]
  omega

theorem different_iff (s : Scale) (x : Int) :
    (round .full s x).code ≠ (round .symmetric s x).code ↔ x ≤ -255 * (half s : Int) := by
  rw [← extra_iff]
  have hs := symmetric_of_full s x
  have hl : -128 ≤ (round .full s x).z := (round .full s x).lo
  constructor
  · intro h
    apply Classical.byContradiction
    intro he
    have hz : (round .full s x).z = (round .symmetric s x).z := by omega
    apply h
    apply Fin.ext
    simp [Coeff.code, hz]
  · intro he eq
    have h := congrArg signed eq
    rw [signed_code, signed_code] at h
    omega

def error (r : IntRange) (s : Scale) (x : Int) : Nat :=
  (x - (round r s x).value s).natAbs

theorem full_le_symmetric (s : Scale) (x : Int) :
    error .full s x ≤ error .symmetric s x := by
  let q := round .symmetric s x
  have h : -127 ≤ q.z := q.lo
  exact (rne .full s x ⟨q.z, show -128 ≤ q.z by omega, q.hi⟩).1

/-- The midpoint changes the returned byte but gives equal error.
Strict improvement begins one tick further into the negative tail. -/
theorem strict_gain_iff (s : Scale) (x : Int) :
    error .full s x < error .symmetric s x ↔ x < -255 * (half s : Int) := by
  have hs := symmetric_of_full s x
  have hl : -128 ≤ (round .full s x).z := (round .full s x).lo
  have hp := half_pos s
  have hd : step s = 2 * half s := rfl
  unfold error Coeff.value
  by_cases he : (round .full s x).z = -128
  · rw [hs, he, show max (-127 : Int) (-128) = -127 by decide]
    omega
  · have eq : (round .symmetric s x).z = (round .full s x).z := by omega
    rw [eq]
    rw [extra_iff] at he
    omega

/-- Saturating scalar conversion uses zero for NaN. Whole-block
conversion with specials instead uses the NaN scale. -/
def scalar (r : IntRange) (s : Scale) : Source → Coeff r
  | .finite x => round r s x
  | .inf true => first r
  | .inf false => last r
  | .nan => zero r

theorem scalar_inf (r : IntRange) (s : Scale) (negative : Bool) :
    scalar r s (.inf negative) = if negative then first r else last r := by
  cases negative <;> rfl

theorem scalar_nan (r : IntRange) (s : Scale) : scalar r s .nan = zero r := rfl

end MX.INT8
