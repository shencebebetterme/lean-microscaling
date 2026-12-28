import Microscaling.INT8.Range

/-! Sharp absolute error on a signed interval [−n, p] in ticks.
Separating the two tails preserves the effect of the extra negative code. -/
namespace MX.INT8

theorem first_value (r : IntRange) (s : Scale) :
    (first r).value s = -((capacity r * step s : Nat) : Int) := by
  simp [Coeff.value, first, lower, Int.neg_mul]

theorem last_value (r : IntRange) (s : Scale) :
    (last r).value s = ((127 * step s : Nat) : Int) := by
  simp [Coeff.value, last]

theorem value_range {r : IntRange} (s : Scale) (q : Coeff r) :
    -((capacity r * step s : Nat) : Int) ≤ q.value s ∧
    q.value s ≤ ((127 * step s : Nat) : Int) := by
  rw [← first_value, ← last_value r]
  exact ⟨Int.mul_le_mul_of_nonneg_right q.lo (Int.natCast_nonneg _),
    Int.mul_le_mul_of_nonneg_right q.hi (Int.natCast_nonneg _)⟩

theorem interior_error (r : IntRange) (s : Scale) (x : Int)
    (hl : (first r).value s ≤ x) (hu : x ≤ (last r).value s) :
    error r s x ≤ half s := by
  have hc := cell r s x
  have h₁ : -(half s : Int) ≤ x - (round r s x).value s := by
    by_cases h : lower r < (round r s x).z
    · exact (hc.1 h).1
    have he : round r s x = first r := by
      apply Coeff.ext
      exact Int.le_antisymm (Int.le_of_not_gt h) (round r s x).lo
    rw [he]; omega
  have h₂ : x - (round r s x).value s ≤ half s := by
    by_cases h : (round r s x).z < 127
    · exact (hc.2 h).1
    have he : round r s x = last r := by
      apply Coeff.ext
      exact Int.le_antisymm (round r s x).hi (Int.le_of_not_gt h)
    rw [he]; omega
  unfold error
  omega

theorem error_le_abs (r : IntRange) (s : Scale) (x : Int) : error r s x ≤ x.natAbs := by
  simpa [error, Coeff.value, zero] using (rne r s x (zero r)).1

/-- Worst absolute error over every integer input x ∈ [−n, p].
Natural subtraction retains only the positive part of each excess. -/
def worst (r : IntRange) (s : Scale) (n p : Nat) : Nat :=
  max (min (max n p) (half s)) (max (n - capacity r * step s) (p - 127 * step s))

theorem worst_upper (r : IntRange) (s : Scale) (n p : Nat) (x : Int)
    (hn : -(n : Int) ≤ x) (hp : x ≤ p) : error r s x ≤ worst r s n p := by
  unfold worst
  by_cases hl : x ≤ (first r).value s
  · unfold error
    rw [saturate_low r s x hl]
    rw [first_value] at hl ⊢
    omega
  by_cases hu : (last r).value s ≤ x
  · unfold error
    rw [saturate_high r s x hu]
    rw [last_value] at hu ⊢
    omega
  have := interior_error r s x (by omega) (by omega)
  have := error_le_abs r s x
  omega

theorem worst_attained (r : IntRange) (s : Scale) (n p : Nat) :
    ∃ x : Int, -(n : Int) ≤ x ∧ x ≤ p ∧ error r s x = worst r s n p := by
  by_cases hn : worst r s n p ≤ n - capacity r * step s
  · refine ⟨-(n : Int), by omega, by omega, Nat.le_antisymm
      (worst_upper _ _ _ _ _ (by omega) (by omega)) ?_⟩
    have := (value_range s (round r s (-(n : Int)))).1
    unfold error
    omega
  by_cases hp : worst r s n p ≤ p - 127 * step s
  · refine ⟨p, by omega, by omega, Nat.le_antisymm
      (worst_upper _ _ _ _ _ (by omega) (by omega)) ?_⟩
    have := (value_range s (round r s p)).2
    unfold error
    omega
  let m := worst r s n p
  have hm : m ≤ max n p ∧ m ≤ half s := by
    unfold m worst at *
    omega
  let x : Int := if n ≤ p then m else -(m : Int)
  have hx : -(n : Int) ≤ x ∧ x ≤ p ∧ x.natAbs = m := by
    unfold x
    split <;> omega
  refine ⟨x, hx.1, hx.2.1, ?_⟩
  unfold error
  rw [small_zero r s x (by omega)]
  simpa [Coeff.value, zero] using hx.2.2

theorem worst_le_iff (r : IntRange) (s : Scale) (n p b : Nat) :
    worst r s n p ≤ b ↔ ∀ x : Int, -(n : Int) ≤ x → x ≤ p → error r s x ≤ b := by
  constructor
  · exact fun h x hn hp => Nat.le_trans (worst_upper r s n p x hn hp) h
  · intro h
    obtain ⟨x, hn, hp, he⟩ := worst_attained r s n p
    rw [← he]
    exact h x hn hp

theorem worst_full_le_symmetric (s : Scale) (n p : Nat) :
    worst .full s n p ≤ worst .symmetric s n p := by
  apply (worst_le_iff _ _ _ _ _).mpr
  exact fun x hn hp => Nat.le_trans (full_le_symmetric s x) (worst_upper _ _ n p x hn hp)

end MX.INT8
