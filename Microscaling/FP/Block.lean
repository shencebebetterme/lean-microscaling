import Microscaling.Common
import Microscaling.FP.Sharp

/-! OCP MX 1.1 §6.3. Each finite block gets one clamped UE8M0 scale.
Zero blocks use 1. Any nonfinite source instead sets the NaN scale. -/
namespace MX.FP

/-- The subtraction includes the tick exponent (149) and the bias (127).
Natural subtraction implements the lower clamp. -/
def choose (k : Kind) (adj : Bool) (p : Nat) : Scale :=
  if p = 0 then 127
  else ⟨min 254 (p.log2 + adj.toNat - (22 + k.maxExp)), by omega⟩

theorem choose_zero (k : Kind) (adj : Bool) : choose k adj 0 = 127 := rfl

theorem scale_formula (k : Kind) (adj : Bool) (p : Nat) (hp : p ≠ 0) :
    (choose k adj p).exponent =
      max (-127) (min 127 ((p.log2 : Int) - 149 - k.maxExp + adj.toNat)) := by
  simp only [Scale.exponent, choose, ite_eq_right hp]
  omega

/-- Finite binary32 inputs never trigger the upper scale clamp, even
with the optional adjustment and the smallest maxExp in Table 1. -/
theorem upper_fits (k : Kind) (adj : Bool) (p : Nat) (hp : p ≤ max32) :
    p.log2 + adj.toNat ≤ 276 + k.maxExp := by
  have he : 2 ≤ k.maxExp := by cases k <;> decide
  have := fits32 p hp
  cases adj <;> simp <;> omega

theorem peak_range (k : Kind) (adj : Bool) (p : Nat) (hp : p ≤ max32) :
    p < (if adj then 1 else 2) * k.top * factor (choose k adj p) := by
  have h := upper_fits k adj p hp
  have he : p.log2 + 1 ≤ (if adj then 0 else 1) + (16 + k.maxExp) +
      ((choose k adj p).val + 6) := by
    by_cases hz : p = 0
    · subst p; cases adj <;> cases k <;> decide
    · cases adj <;> simp [choose, hz] at h ⊢ <;> omega
  refine Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := p))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) he) ?_)
  rw [Nat.pow_add 2 _ ((choose k adj p).val + 6), Nat.pow_add 2 _ (16 + k.maxExp)]
  cases adj <;> exact Nat.le_refl _

def rounded (k : Kind) (adj : Bool) (xs : Block Int) : Block (Finite k) :=
  let s := choose k adj (peak xs)
  fun i => round k s (xs i)

def encode (k : Kind) (adj : Bool) (xs : Block Int) : Encoded k.format :=
  ⟨(choose k adj (peak xs)).castSucc, fun i => (rounded k adj xs i).code⟩

def reconstruct (k : Kind) (adj : Bool) (xs : Block Int) : Block Int :=
  let s := choose k adj (peak xs)
  fun i => (round k s (xs i)).value s

theorem reconstruct_correct (k : Kind) (adj : Bool) (xs : Block Int) (i : Lane) :
    decode {} (encode k adj xs) i =
      if (rounded k adj xs i).isNegZero then .negZero else .finite (reconstruct k adj xs i) :=
  decode_value _ (rounded k adj xs) i

theorem adjusted_no_clipping (k : Kind) (xs : Block Int) (hp : peak xs ≤ max32) (i : Lane) :
    (xs i).natAbs < weight k (choose k true (peak xs)) k.last := by
  have hr := peak_range k true (peak xs) hp
  simp only [ite_true, Nat.one_mul] at hr
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (le_peak xs i) hr)
    (Nat.mul_lt_mul_of_pos_right k.endpoints.1 (factor_pos _))

/-- Peak-aware budget, valid even for inputs beyond the binary32 range. -/
def budget (k : Kind) (adj : Bool) (xs : Block Int) : Nat :=
  worst k (choose k adj (peak xs)) (peak xs)

theorem block_error (k : Kind) (adj : Bool) (xs : Block Int) (i : Lane) :
    (xs i - reconstruct k adj xs i).natAbs ≤ budget k adj xs :=
  worst_upper k _ _ _ (le_peak xs i)

/-- The bound is sharp even when p must be the actual maximum of a block.
Lane 0 sets the scale, lane 1 realizes the maximum error. -/
theorem budget_attained (k : Kind) (adj : Bool) (p : Nat) :
    ∃ xs : Block Int, peak xs = p ∧
      (xs 1 - reconstruct k adj xs 1).natAbs = budget k adj xs := by
  obtain ⟨x, hx, he⟩ := worst_attained k (choose k adj p) p
  let xs : Block Int := fun i => if i = 0 then p else x
  have hp : peak xs = p := by
    apply Nat.le_antisymm
    · apply peak_le
      intro i
      unfold xs
      split <;> omega
    · have h := le_peak xs 0
      simpa [xs] using h
  refine ⟨xs, hp, ?_⟩
  simp only [reconstruct, budget, hp]
  exact he

/-- A scale-only bound. With adjustment the peak lies strictly below
the final binade. Without it the last interval may involve clipping. -/
def uniformBudget (k : Kind) (adj : Bool) (s : Scale) : Nat :=
  (if adj then k.lowerRadius else k.tail) * factor s

theorem budget_le_uniform (k : Kind) (adj : Bool) (xs : Block Int) (hp : peak xs ≤ max32) :
    budget k adj xs ≤ uniformBudget k adj (choose k adj (peak xs)) := by
  have hr := peak_range k adj (peak xs) hp
  let s := choose k adj (peak xs)
  obtain ⟨ht, _, hl, he⟩ := k.endpoints
  have ht' := Nat.mul_lt_mul_of_pos_right ht (factor_pos s)
  have hl' := Nat.mul_lt_mul_of_pos_right hl (factor_pos s)
  have he' := Nat.mul_lt_mul_of_pos_right he (factor_pos s)
  have tail : k.tail * factor s = 2 * k.top * factor s - units k k.last * factor s :=
    Nat.sub_mul _ _ _
  apply Nat.le_trans (worst_le_bound k s (peak xs))
  change bound k s (peak xs) ≤ uniformBudget k adj s
  change peak xs < (if adj then 1 else 2) * k.top * factor s at hr
  simp only [bound, weight, uniformBudget]
  cases adj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.one_mul] at hr ⊢ <;>
    split <;> omega

theorem block_uniform (k : Kind) (adj : Bool) (xs : Block Int) (hp : peak xs ≤ max32) (i : Lane) :
    (xs i - reconstruct k adj xs i).natAbs ≤ uniformBudget k adj (choose k adj (peak xs)) :=
  Nat.le_trans (block_error k adj xs i) (budget_le_uniform k adj xs hp)

/-- With default scaling the clipping endpoint is excluded, so this
inequality is strict even when the maximum was rounded down to the last code. -/
theorem default_strict (k : Kind) (xs : Block Int) (hp : peak xs ≤ max32) (i : Lane) :
    (xs i - reconstruct k false xs i).natAbs < uniformBudget k false (choose k false (peak xs)) :=
  (error_bounds k _ (xs i)).2.2 (Nat.lt_of_le_of_lt (le_peak xs i) (peak_range k false _ hp))

/-- SSE of an arbitrary block of finite codes at scale s, in squared ticks. -/
def squaredError {k : Kind} (xs : Block Int) (s : Scale) (qs : Block (Finite k)) : Nat :=
  ((List.finRange 32).map fun i => (xs i - (qs i).value s).natAbs ^ 2).sum

def loss (k : Kind) (adj : Bool) (xs : Block Int) : Nat :=
  squaredError xs (choose k adj (peak xs)) (rounded k adj xs)

def best (k : Kind) (xs : Block Int) : Bool := decide (loss k true xs < loss k false xs)

theorem best_minimizes (k : Kind) (xs : Block Int) (adj : Bool) :
    loss k (best k xs) xs ≤ loss k adj xs := by
  unfold best
  by_cases h : loss k true xs < loss k false xs <;> cases adj <;> simp [h] <;> omega

/-- Compare with *every* finite payload at either candidate scale,
including payloads not produced by nearest-even rounding. -/
theorem best_optimal (k : Kind) (xs : Block Int) (adj : Bool) (qs : Block (Finite k)) :
    loss k (best k xs) xs ≤ squaredError xs (choose k adj (peak xs)) qs := by
  refine Nat.le_trans (best_minimizes k xs adj) ?_
  unfold loss squaredError
  generalize List.finRange 32 = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.pow_le_pow_left (rne k _ (xs i) (qs i)).1 _) ih

def convert (k : Kind) (adj : Bool) (payloads : Block (Code k.format)) (xs : Block Source) :
    Encoded k.format :=
  if (List.ofFn xs).any Source.special then ⟨255, payloads⟩
  else encode k adj (fun i => match xs i with | .finite x => x | _ => 0)

theorem convert_special (k : Kind) (adj : Bool) (cs : Block (Code k.format)) (xs : Block Source)
    (i : Lane) (hi : (xs i).special = true) (p : Policy) (j : Lane) :
    decode p (convert k adj cs xs) j = .nan := by
  have h : (List.ofFn xs).any Source.special = true := List.any_eq_true.mpr
    ⟨xs i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  rw [convert, ite_eq_left h]
  rfl

theorem convert_finite (k : Kind) (adj : Bool) (cs : Block (Code k.format)) (xs : Block Int) :
    convert k adj cs (fun i => .finite (xs i)) = encode k adj xs := by
  have h : (List.ofFn (fun i => Source.finite (xs i))).any Source.special = false := by
    apply List.any_eq_false.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Source.special, Bool.false_eq_true, not_false_eq_true]
  rw [convert, h]
  rfl

end MX.FP
