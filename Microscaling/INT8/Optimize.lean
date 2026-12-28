import Microscaling.INT8.ScaleSearch

/-! An optional all-scale optimizer, separate from the two-choice
§6.3 encoder. It evaluates at most three scales for any finite input. -/
namespace MX.INT8

def previous (s : Scale) : Scale := ⟨s.val - 1, by omega⟩

/-- Preserve the two-choice encoder on ties. -/
def optimalScale (r : IntRange) (xs : Block Int) : Scale :=
  let down := previous (choose false (peak xs))
  let l₀ := loss r false xs
  let l₁ := loss r true xs
  if lossAt r down xs < min l₀ l₁ then down else choose (decide (l₁ < l₀)) (peak xs)

theorem best_loss (r : IntRange) (xs : Block Int) :
    loss r (best r xs) xs = min (loss r false xs) (loss r true xs) := by
  have := best_minimizes r xs true
  have := best_minimizes r xs false
  cases h : best r xs <;> simp only [h] at * <;> omega

theorem optimalScale_loss (r : IntRange) (xs : Block Int) :
    lossAt r (optimalScale r xs) xs =
      min (lossAt r (previous (choose false (peak xs))) xs) (loss r (best r xs) xs) := by
  simp only [optimalScale]
  have := best_loss r xs
  split
  · omega
  · change loss r (best r xs) xs = _
    omega

private theorem loss_zero (r : IntRange) (xs : Block Int) (hz : peak xs = 0) :
    loss r false xs = 0 := by
  have hx (i : Lane) : xs i = 0 := by have := le_peak xs i; omega
  simp [loss, squaredError, rounded, hx, round_zero, Coeff.value, zero, List.map_const']

/-- Global SSE minimum over every finite scale and all legal payloads,
including arbitrary integer ticks beyond binary32. -/
theorem global_optimal (r : IntRange) (xs : Block Int) (s : Scale) (qs : Block (Coeff r)) :
    lossAt r (optimalScale r xs) xs ≤ squaredError xs s qs := by
  rw [optimalScale_loss]
  by_cases h : s = previous (choose false (peak xs))
  · subst s
    exact Nat.le_trans (Nat.min_le_left _ _) (lossAt_optimal _ _ _)
  refine Nat.le_trans (Nat.min_le_right _ _) ?_
  by_cases hz : peak xs = 0
  · refine Nat.le_trans (best_minimizes r xs false) ?_
    rw [loss_zero _ _ hz]
    exact Nat.zero_le _
  by_cases he : s = choose false (peak xs)
  · subst s; exact best_optimal r xs false qs
  by_cases hg : (choose false (peak xs)).val < s.val
  · exact Nat.le_trans (best_minimizes r xs true) (coarser_bound xs s qs hg)
  have ht : s.val + 2 ≤ (choose false (peak xs)).val := by
    have h₁ : s.val ≠ (choose false (peak xs)).val - 1 := fun e => h (Fin.ext e)
    have h₂ : s.val ≠ (choose false (peak xs)).val := fun e => he (Fin.ext e)
    omega
  exact Nat.le_trans (best_minimizes r xs false) (Nat.le_of_lt (finer_worse xs hz s qs ht))

def optimize (r : IntRange) (xs : Block Int) : Packed r :=
  let s := optimalScale r xs
  pack s (fun i => round r s (xs i))

theorem pack_values {r : IntRange} (s : Scale) (qs : Block (Coeff r)) (i : Lane) :
    (pack s qs).values i = (qs i).value s := by
  simp only [Packed.values, get_pack]
  rfl

theorem optimize_values (r : IntRange) (xs : Block Int) (i : Lane) :
    (optimize r xs).values i =
      (round r (optimalScale r xs) (xs i)).value (optimalScale r xs) :=
  pack_values (optimalScale r xs) (fun j => round r (optimalScale r xs) (xs j)) i

theorem optimize_error (r : IntRange) (xs : Block Int) (i : Lane) :
    (xs i - (optimize r xs).values i).natAbs ≤
      worst r (optimalScale r xs) (negPeak xs) (posPeak xs) := by
  rw [optimize_values]
  exact worst_upper _ _ _ _ _ (signed_bounds xs i).1 (signed_bounds xs i).2

def Packed.sse {r : IntRange} (p : Packed r) (xs : Block Int) : Nat :=
  ((List.finRange 32).map fun i => (xs i - p.values i).natAbs ^ 2).sum

theorem optimize_loss (r : IntRange) (xs : Block Int) :
    (optimize r xs).sse xs = lossAt r (optimalScale r xs) xs := by
  simp only [Packed.sse, optimize_values, lossAt, squaredError]

theorem optimize_optimal (r : IntRange) (xs : Block Int) (p : Packed r) :
    (optimize r xs).sse xs ≤ p.sse xs := by
  rw [optimize_loss]
  exact global_optimal r xs p.scale p.get

private theorem term_le_sum (f : Lane → Nat) (l : List Lane) (i : Lane) (hi : i ∈ l) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with h | h
    · subst j; exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem Packed.eq_of_sse_zero {r : IntRange} (p : Packed r) (xs : Block Int)
    (h : p.sse xs = 0) : p.values = xs := by
  funext i
  let f := fun i => (xs i - p.values i).natAbs ^ 2
  have hi : f i ≤ p.sse xs := term_le_sum f _ i (List.mem_finRange i)
  rw [h] at hi
  have hz := Nat.eq_zero_of_le_zero hi
  simp [f] at hz
  omega

/-- Even if the optimizer changes the scale and payload, every
representable block round-trips numerically with no loss. -/
theorem optimize_roundtrip {r : IntRange} (p : Packed r) :
    (optimize r p.values).values = p.values := by
  have h := optimize_optimal r p.values p
  have hz : p.sse p.values = 0 := by simp [Packed.sse, List.map_const']
  rw [hz] at h
  exact Packed.eq_of_sse_zero (optimize r p.values) p.values (Nat.eq_zero_of_le_zero h)

/-- Every checked symmetric block can be used unchanged by the full decoder. -/
def Packed.asFull (p : Packed .symmetric) : Packed .full :=
  ⟨p.scale, p.data, by
    intro i
    rw [Option.isSome_iff_ne_none, Ne, reserved_iff]
    simp⟩

theorem Packed.asFull_values (p : Packed .symmetric) : p.asFull.values = p.values := by
  funext i
  have eq : (p.asFull.get i).z = (p.get i).z := by
    rw [← signed_code, ← signed_code (p.get i), Packed.get_code, Packed.get_code]
    rfl
  simp only [Packed.values, Coeff.value, eq]
  rfl

theorem optimize_full_le_symmetric (xs : Block Int) :
    (optimize .full xs).sse xs ≤ (optimize .symmetric xs).sse xs := by
  refine Nat.le_trans (optimize_optimal .full xs (optimize .symmetric xs).asFull) ?_
  unfold Packed.sse
  rw [Packed.asFull_values]
  exact Nat.le_refl _

end MX.INT8
