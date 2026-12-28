import Microscaling.INT8.Packed

/-! Searching the entire finite UE8M0 range for minimum squared error.
The default exponent and its two neighbours suffice on the 32-lane INT8 grid.
These lemmas exclude every other scale without a bounded input hypothesis. -/
namespace MX.INT8

set_option exponentiation.threshold 512

/-- Round each element independently at a prescribed scale. -/
def lossAt (r : IntRange) (s : Scale) (xs : Block Int) : Nat :=
  squaredError xs s (fun i => round r s (xs i))

private theorem lossAt_le {r : IntRange} (s t : Scale) (xs : Block Int) (qs : Block (Coeff r))
    (h : ∀ i, error r s (xs i) ≤ (xs i - (qs i).value t).natAbs) :
    lossAt r s xs ≤ squaredError xs t qs := by
  unfold lossAt squaredError
  generalize List.finRange 32 = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.pow_le_pow_left (h i) _) ih

theorem lossAt_optimal {r : IntRange} (s : Scale) (xs : Block Int) (qs : Block (Coeff r)) :
    lossAt r s xs ≤ squaredError xs s qs :=
  lossAt_le _ _ _ _ (fun i => (rne r s (xs i) (qs i)).1)

theorem nearest_error (s : Scale) (x z : Int) :
    (x - nearest s x * step s).natAbs ≤ (x - z * step s).natAbs := by
  have := (centered s x).1
  have hd : step s = 2 * half s := rfl
  by_cases he : nearest s x = z
  · rw [he]; exact Nat.le_refl _
  by_cases hl : nearest s x < z
  · have := separated s hl; omega
  · have := separated s (show z < nearest s x by omega); omega

/-- Larger scales form sublattices of the unbounded adjusted grid.
No scale above the default improves on adjustment 1. -/
theorem coarser_bound {r : IntRange} (xs : Block Int) (t : Scale) (qs : Block (Coeff r))
    (ht : (choose false (peak xs)).val < t.val) :
    loss r true xs ≤ squaredError xs t qs := by
  have hp : peak xs < 2^276 := by
    apply Classical.byContradiction
    intro h
    rw [choose_top _ _ (by omega)] at ht
    change 254 < t.val at ht
    omega
  let s := choose true (peak xs)
  have hs : s.val ≤ t.val := by
    by_cases hz : peak xs = 0
    · simpa [s, hz, choose_zero] using Nat.le_of_lt ht
    · simp [s, choose, hz] at ht ⊢
      omega
  have hd : step t = 2 ^ (t.val - s.val) * step s := by
    rw [step_pow, step_pow, ← Nat.pow_add, show t.val - s.val + (s.val + 16) = t.val + 16 by omega]
  apply lossAt_le s t xs qs
  intro i
  change (xs i - (rounded r true xs i).z * step s).natAbs ≤ _
  rw [adjusted_no_clipping _ _ hp]
  unfold Coeff.value
  rw [hd, Int.natCast_mul, ← Int.mul_assoc]
  exact nearest_error s _ _

/-- Two or more exponents down, every legal magnitude is at most
32 default steps. A nonzero peak is at least 64 default steps. -/
private theorem fine_value {r : IntRange} (s t : Scale) (q : Coeff r)
    (ht : t.val + 2 ≤ s.val) : (q.value t).natAbs ≤ 32 * step s := by
  have hd : 4 * step t ≤ step s := by
    rw [step_pow, step_pow, show 4 = 2^2 by decide, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq := Nat.mul_le_mul_right (step t) (Nat.le_trans q.bound (capacity_bounds r).2)
  rw [Coeff.value, Int.natAbs_mul, Int.natAbs_natCast]
  omega

private theorem large_lane (xs : Block Int) (hp : peak xs ≠ 0)
    (hs : 0 < (choose false (peak xs)).val) :
    ∃ i, 64 * step (choose false (peak xs)) ≤ (xs i).natAbs := by
  have h : 64 * step (choose false (peak xs)) ≤ peak xs := by
    rw [step_pow, show 64 = 2^6 by decide, ← Nat.pow_add, ← Nat.le_log2 hp]
    simp [choose, hp] at hs ⊢
    omega
  apply Classical.byContradiction
  intro hn
  have hi (i : Lane) : ¬ 64 * step (choose false (peak xs)) ≤ (xs i).natAbs :=
    fun he => hn ⟨i, he⟩
  have := peak_le xs (64 * step (choose false (peak xs)) - 1) (fun i => by have := hi i; omega)
  omega

private theorem any_lane (r : IntRange) (s : Scale) (x y : Int)
    (hy : y.natAbs ≤ 32 * step s) : error r s x ^ 2 ≤ (x-y).natAbs ^ 2 + step s ^ 2 := by
  have hc := Nat.mul_le_mul_right (step s) (capacity_bounds r).1
  by_cases h : x ≤ (first r).value s
  · have he : error r s x ≤ (x-y).natAbs := by
      rw [error, saturate_low r s x h]
      rw [first_value] at h ⊢
      omega
    exact Nat.le_trans (Nat.pow_le_pow_left he _) (Nat.le_add_right _ _)
  by_cases h' : (last r).value s ≤ x
  · have he : error r s x ≤ (x-y).natAbs := by
      rw [error, saturate_high r s x h']
      rw [last_value] at h' ⊢
      omega
    exact Nat.le_trans (Nat.pow_le_pow_left he _) (Nat.le_add_right _ _)
  have hd : step s = 2 * half s := rfl
  have he := interior_error r s x (by omega) (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_left (show error r s x ≤ step s by omega) _) (Nat.le_add_left _ _)

/-- On a large lane, moving to the default scale saves at least
(32d)² in squared error, where d is the default step. -/
private theorem large_gain (r : IntRange) (s : Scale) (x y : Int)
    (hx : 64 * step s ≤ x.natAbs) (hy : y.natAbs ≤ 32 * step s) :
    error r s x ^ 2 + 1024 * step s ^ 2 ≤ (x-y).natAbs ^ 2 := by
  have hb := lower_bounds r
  have he : error r s x + 32 * step s ≤ (x-y).natAbs := by
    by_cases h : x < 0
    · have := (rne r s x ⟨-64, by omega, by decide⟩).1
      change error r s x ≤ (x - (-64) * (step s : Int)).natAbs at this
      omega
    · have := (rne r s x ⟨64, by omega, by decide⟩).1
      change error r s x ≤ (x - 64 * (step s : Int)).natAbs at this
      omega
  refine Nat.le_trans ?_ (Nat.pow_le_pow_left he 2)
  rw [show 1024 = (32 : Nat)^2 by decide, ← Nat.mul_pow]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
  omega

private theorem sum_with_gain (f g : Lane → Nat) (b m : Nat) (j : Lane)
    (hb : ∀ i, f i ≤ g i + b) (hm : f j + m ≤ g j) (l : List Lane) :
    (l.map f).sum ≤ (l.map g).sum + l.length * b ∧
    (j ∈ l → (l.map f).sum + m ≤ (l.map g).sum + l.length * b) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, List.mem_cons]
    have := hb i
    constructor
    · omega
    · rintro (he | h)
      · subst i; omega
      · have := ih.2 h; omega

/-- One large lane saves at least 1024d², and the total potential
increase over 32 lanes is bounded by 32d². Thus every scale two
or more exponents below the default is strictly worse. -/
theorem finer_worse {r : IntRange} (xs : Block Int) (hp : peak xs ≠ 0) (t : Scale)
    (qs : Block (Coeff r)) (ht : t.val + 2 ≤ (choose false (peak xs)).val) :
    loss r false xs < squaredError xs t qs := by
  let s := choose false (peak xs)
  obtain ⟨j, hj⟩ := large_lane xs hp (by omega)
  let f := fun i => error r s (xs i) ^ 2
  let g := fun i => (xs i - (qs i).value t).natAbs ^ 2
  have hv (i : Lane) := fine_value s t (qs i) ht
  have h := (sum_with_gain f g (step s ^ 2) (1024 * step s ^ 2) j
    (fun i => any_lane r s (xs i) _ (hv i)) (large_gain r s (xs j) _ hj (hv j))
    (List.finRange 32)).2 (List.mem_finRange j)
  rw [List.length_finRange] at h
  have hd : 0 < step s ^ 2 := Nat.pow_pos (step_pos s)
  change ((List.finRange 32).map f).sum < ((List.finRange 32).map g).sum
  omega

end MX.INT8
