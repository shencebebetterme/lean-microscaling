import Microscaling.INT8.Block

/-! Squared-error minimization over the two exponent adjustment choices
and every legal payload, with an exact comparison of the two ranges. -/
namespace MX.INT8

def squaredError {r : IntRange} (xs : Block Int) (s : Scale) (qs : Block (Coeff r)) : Nat :=
  ((List.finRange 32).map fun i => (xs i - (qs i).value s).natAbs ^ 2).sum

def loss (r : IntRange) (adj : Bool) (xs : Block Int) : Nat :=
  squaredError xs (choose adj (peak xs)) (rounded r adj xs)

def best (r : IntRange) (xs : Block Int) : Bool := decide (loss r true xs < loss r false xs)

theorem best_minimizes (r : IntRange) (xs : Block Int) (adj : Bool) :
    loss r (best r xs) xs ≤ loss r adj xs := by
  unfold best
  by_cases h : loss r true xs < loss r false xs <;> cases adj <;> simp [h] <;> omega

theorem best_optimal (r : IntRange) (xs : Block Int) (adj : Bool) (qs : Block (Coeff r)) :
    loss r (best r xs) xs ≤ squaredError xs (choose adj (peak xs)) qs := by
  refine Nat.le_trans (best_minimizes r xs adj) ?_
  unfold loss squaredError
  generalize List.finRange 32 = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.pow_le_pow_left (rne r _ (xs i) (qs i)).1 _) ih

private theorem compare_sums (s : Scale) (xs : Block Int) (l : List Lane) :
    let a := (l.map fun i => error .full s (xs i) ^ 2).sum
    let b := (l.map fun i => error .symmetric s (xs i) ^ 2).sum
    a ≤ b ∧ (a < b ↔ ∃ i ∈ l, xs i < -255 * (half s : Int)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    have hi := Nat.pow_le_pow_left (full_le_symmetric s (xs i)) 2
    have he := (Nat.pow_lt_pow_iff_left (a := error .full s (xs i))
      (b := error .symmetric s (xs i)) (by decide : 2 ≠ 0)).trans (strict_gain_iff s (xs i))
    rw [← ih.2, ← he]
    have := ih.1
    omega

theorem loss_full_le_symmetric (adj : Bool) (xs : Block Int) :
    loss .full adj xs ≤ loss .symmetric adj xs :=
  (compare_sums (choose adj (peak xs)) xs (List.finRange 32)).1

theorem loss_strict_iff (adj : Bool) (xs : Block Int) :
    loss .full adj xs < loss .symmetric adj xs ↔
      ∃ i, xs i < -255 * (half (choose adj (peak xs)) : Int) := by
  have h := (compare_sums (choose adj (peak xs)) xs (List.finRange 32)).2
  simpa only [List.mem_finRange, true_and, loss, squaredError, error, rounded] using h

theorem best_full_le_symmetric (xs : Block Int) :
    loss .full (best .full xs) xs ≤ loss .symmetric (best .symmetric xs) xs :=
  Nat.le_trans (best_minimizes _ _ _) (loss_full_le_symmetric _ _)

theorem best_of_same_scale (r : IntRange) (xs : Block Int)
    (h : choose false (peak xs) = choose true (peak xs)) : best r xs = false := by
  simp [best, loss, rounded, h]

set_option exponentiation.threshold 512 in
/-- When the full range strictly prefers adjustment, so does the
symmetric range. The converse can fail at the negative tail. -/
theorem full_adjust_implies_symmetric (xs : Block Int) (h : best .full xs = true) :
    best .symmetric xs = true := by
  have hp : peak xs < 2^276 := by
    have hn : choose false (peak xs) ≠ choose true (peak xs) := by
      intro he
      rw [best_of_same_scale _ _ he] at h
      contradiction
    rw [Ne, choose_eq_iff] at hn
    omega
  have he : loss .full true xs = loss .symmetric true xs := by
    unfold loss squaredError
    simp only [show ∀ i, (rounded .full true xs i).value (choose true (peak xs)) =
        (rounded .symmetric true xs i).value (choose true (peak xs)) from adjusted_agree xs hp]
  have := loss_full_le_symmetric false xs
  simp only [best, decide_eq_true_eq] at h ⊢
  omega

end MX.INT8
