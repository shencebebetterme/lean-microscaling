import Microscaling.FP.Rounding

/-! Local and uniform error bounds for the saturating quantizer. The largest
gap in the top binade has size 2^(maxExp − mantissa). E4M3 reserves one
more payload than a full binade, so its clipping allowance is twice that gap. -/
namespace MX.FP

namespace Kind

/-- 2^maxExp, expressed in element units. -/
def top (k : Kind) := 2 ^ (16 + k.maxExp)

/-- Half of the largest gap on the whole finite grid. -/
def radius (k : Kind) := 2 ^ (15 + k.maxExp - k.mantissa)

/-- Half of the largest gap on the grid up to and including `top`. -/
def lowerRadius (k : Kind) := 2 ^ (14 + k.maxExp - k.mantissa)

/-- Distance from the last finite magnitude to the next power of two. -/
def tail (k : Kind) := 2 * k.top - units k k.last

theorem endpoints (k : Kind) :
    k.top < units k k.last ∧ units k k.last < 2 * k.top ∧
    k.lowerRadius < k.radius ∧ k.radius < k.tail := by cases k <;> decide

/-- Includes the zero–subnormal interval and every exponent transition. -/
theorem spacing (k : Kind) (i : Nat) (hi : i < k.last) :
    units k (i+1) ≤ units k i + 2 * k.radius ∧
    (units k i < k.top → units k (i+1) ≤ units k i + 2 * k.lowerRadius) := by
  have h : ∀ j : Fin k.last,
      units k (j.val+1) ≤ units k j.val + 2 * k.radius ∧
      (units k j.val < k.top → units k (j.val+1) ≤ units k j.val + 2 * k.lowerRadius) := by
    cases k <;> decide +kernel
  exact h ⟨i, hi⟩

end Kind

/-- No assumption on the input scale. Within any adjacent interval we
lose at most half of *that interval's* spacing. -/
theorem half_spacing (k : Kind) (s : Scale) (x : Int) (i : Nat)
    (hi : i < k.last) (hl : weight k s i ≤ x.natAbs) (hu : x.natAbs ≤ weight k s (i+1)) :
    2 * (x - (round k s x).value s).natAbs ≤ weight k s (i+1) - weight k s i := by
  have loc := round_location k s x
  have left := (loc.beats (increasing k s) i (by omega)).1
  have right := (loc.beats (increasing k s) (i+1) (by omega)).1
  rw [round_error]
  unfold Search.distance at *
  omega

/-- The error after saturation is exactly the excess magnitude. -/
theorem clipping (k : Kind) (s : Scale) (x : Int) (h : weight k s k.last ≤ x.natAbs) :
    (round k s x).idx.val = k.last ∧
    (x - (round k s x).value s).natAbs = x.natAbs - weight k s k.last := by
  have last : (round k s x).idx.val = k.last := by
    simp only [round, Search.nearest, ite_eq_left h]
  rw [round_error, last]
  unfold Search.distance
  omega

/-- A computable bound for all inputs of magnitude at most p, at any
scale. The second term accounts for clipping, including arbitrary peaks. -/
def bound (k : Kind) (s : Scale) (p : Nat) : Nat :=
  let r := if p ≤ k.top * factor s then k.lowerRadius else k.radius
  max (r * factor s) (p - weight k s k.last)

private theorem interval_bound (k : Kind) (s : Scale) (x : Int) (p : Nat) (hp : x.natAbs ≤ p)
    (i : Nat) (hi : i < k.last) (hl : weight k s i ≤ x.natAbs) (hu : x.natAbs < weight k s (i+1)) :
    (x - (round k s x).value s).natAbs ≤ bound k s p := by
  have he := half_spacing k s x i hi hl (Nat.le_of_lt hu)
  have hs := k.spacing i hi
  apply Nat.le_trans _ (Nat.le_max_left _ _)
  by_cases eq : weight k s i = x.natAbs
  · have h := ((round_location k s x).beats (increasing k s) i (by omega)).1
    rw [round_error]
    unfold Search.distance at *
    omega
  unfold weight at hl he eq
  split
  · have lt : units k i < k.top := by
      by_cases h : units k i < k.top
      · exact h
      have := Nat.mul_le_mul_right (factor s) (show k.top ≤ units k i by omega)
      omega
    have gap := Nat.mul_le_mul_right (factor s) (hs.2 lt)
    rw [Nat.add_mul, Nat.mul_assoc] at gap
    omega
  · have gap := Nat.mul_le_mul_right (factor s) hs.1
    rw [Nat.add_mul, Nat.mul_assoc] at gap
    omega

theorem error_bound (k : Kind) (s : Scale) (x : Int) (p : Nat) (hp : x.natAbs ≤ p) :
    (x - (round k s x).value s).natAbs ≤ bound k s p := by
  generalize hi : (round k s x).idx.val = i
  have h := round_location k s x
  rw [hi] at h
  cases h with
  | top ht =>
    rw [(clipping k s x ht).2]
    exact Nat.le_trans (Nat.sub_le_sub_right hp _) (Nat.le_max_right _ _)
  | lower j hj hl hu _ _ | upper j hj hl hu _ _ =>
    exact interval_bound k s x p hp _ hj hl hu

/-- All three regimes in element units scaled to ticks. -/
theorem error_bounds (k : Kind) (s : Scale) (x : Int) :
    let e := (x - (round k s x).value s).natAbs
    (x.natAbs ≤ k.top * factor s → e ≤ k.lowerRadius * factor s) ∧
    (x.natAbs ≤ weight k s k.last → e ≤ k.radius * factor s) ∧
    (x.natAbs < 2 * k.top * factor s → e < k.tail * factor s) := by
  have he := error_bound k s x x.natAbs (Nat.le_refl _)
  obtain ⟨ht, _, hr, hext⟩ := k.endpoints
  have ht' := Nat.mul_lt_mul_of_pos_right ht (factor_pos s)
  have hr' := Nat.mul_lt_mul_of_pos_right hr (factor_pos s)
  have hext' := Nat.mul_lt_mul_of_pos_right hext (factor_pos s)
  unfold bound weight at he
  unfold weight
  have tail : k.tail * factor s = 2 * k.top * factor s - units k k.last * factor s :=
    Nat.sub_mul _ _ _
  dsimp only at he
  split at he <;> omega

end MX.FP
