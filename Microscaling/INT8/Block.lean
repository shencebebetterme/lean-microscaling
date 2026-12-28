import Microscaling.INT8.Scale

/-! End-to-end finite block conversion and sharp error contracts.
Any special input sets the NaN scale, independent of the payload. -/
namespace MX.INT8

set_option exponentiation.threshold 512

def rounded (r : IntRange) (adj : Bool) (xs : Block Int) : Block (Coeff r) :=
  let s := choose adj (peak xs)
  fun i => round r s (xs i)

def encode (r : IntRange) (adj : Bool) (xs : Block Int) : Encoded .int8 :=
  ⟨(choose adj (peak xs)).castSucc, fun i => (rounded r adj xs i).code⟩

def reconstruct (r : IntRange) (adj : Bool) (xs : Block Int) : Block Int :=
  let s := choose adj (peak xs)
  fun i => (rounded r adj xs i).value s

theorem reconstruct_correct (r : IntRange) (adj : Bool) (xs : Block Int) (i : Lane) :
    decode { intRange := r } (encode r adj xs) i = .finite (reconstruct r adj xs i) :=
  decode_value _ (rounded r adj xs) i

theorem adjusted_no_clipping (r : IntRange) (xs : Block Int) (hp : peak xs < 2^276) (i : Lane) :
    (rounded r true xs i).z = nearest (choose true (peak xs)) (xs i) := by
  let s := choose true (peak xs)
  have hx : (xs i).natAbs < 64 * step s := Nat.lt_of_le_of_lt (le_peak xs i) (adjusted_range _ hp)
  have hl := nearest_le_iff s (xs i) (-65)
  have hu := nearest_le_iff s (xs i) 64
  have hd : step s = 2 * half s := rfl
  have := lower_bounds r
  change (round r s (xs i)).z = nearest s (xs i)
  rw [round_clamp]
  omega

theorem adjusted_agree (xs : Block Int) (hp : peak xs < 2^276) (i : Lane) :
    reconstruct .full true xs i = reconstruct .symmetric true xs i := by
  simp only [reconstruct, Coeff.value, adjusted_no_clipping _ _ hp]

def budget (r : IntRange) (adj : Bool) (xs : Block Int) : Nat :=
  worst r (choose adj (peak xs)) (negPeak xs) (posPeak xs)

theorem block_error (r : IntRange) (adj : Bool) (xs : Block Int) (i : Lane) :
    (xs i - reconstruct r adj xs i).natAbs ≤ budget r adj xs :=
  worst_upper r _ _ _ _ (signed_bounds xs i).1 (signed_bounds xs i).2

/-- Lanes 0 and 1 set the signed peaks, lane 2 attains the bound.
This holds for every pair of peaks, even beyond binary32. -/
theorem budget_attained (r : IntRange) (adj : Bool) (n p : Nat) :
    ∃ xs : Block Int, negPeak xs = n ∧ posPeak xs = p ∧
      (xs 2 - reconstruct r adj xs 2).natAbs = budget r adj xs := by
  obtain ⟨x, hn, hp, he⟩ := worst_attained r (choose adj (max n p)) n p
  let xs : Block Int := fun i => if i = 0 then -(n : Int) else if i = 1 then p else x
  have hb := signed_peak_le xs n p (by
    intro i
    unfold xs
    split
    · omega
    · split <;> omega)
  have hl := (signed_bounds xs 0).1
  have hu := (signed_bounds xs 1).2
  change -(negPeak xs : Int) ≤ -(n : Int) at hl
  change (p : Int) ≤ posPeak xs at hu
  have en : negPeak xs = n := by omega
  have ep : posPeak xs = p := by omega
  refine ⟨xs, en, ep, ?_⟩
  simp only [reconstruct, rounded, budget, peak_eq xs, en, ep]
  exact he

/-- The usual half-step bound holds for adjustment below the upper
clamp. Otherwise clipping can cost up to one step minus one tick. -/
def uniformBudget (adj : Bool) (p : Nat) : Nat :=
  if adj ∧ p < 2^276 then half (choose adj p) else step (choose adj p) - 1

theorem budget_le_uniform (r : IntRange) (adj : Bool) (xs : Block Int) (hp : peak xs ≤ max32) :
    budget r adj xs ≤ uniformBudget adj (peak xs) := by
  have hb := peak_eq xs
  have hc := Nat.mul_le_mul_right (step (choose adj (peak xs))) (capacity_bounds r).1
  have hd : step (choose adj (peak xs)) = 2 * half (choose adj (peak xs)) := rfl
  have hh := half_pos (choose adj (peak xs))
  unfold uniformBudget budget worst
  split
  · next h =>
      obtain ⟨rfl, hl⟩ := h
      have := adjusted_range _ hl
      omega
  · have := peak_range adj _ hp
    omega

theorem block_uniform (r : IntRange) (adj : Bool) (xs : Block Int) (hp : peak xs ≤ max32) (i : Lane) :
    (xs i - reconstruct r adj xs i).natAbs ≤ uniformBudget adj (peak xs) :=
  Nat.le_trans (block_error r adj xs i) (budget_le_uniform r adj xs hp)

theorem block_strict (r : IntRange) (adj : Bool) (xs : Block Int) (hp : peak xs ≤ max32) (i : Lane) :
    (xs i - reconstruct r adj xs i).natAbs < step (choose adj (peak xs)) := by
  have h := block_uniform r adj xs hp i
  have := half_pos (choose adj (peak xs))
  unfold uniformBudget step at *
  split at h <;> omega

theorem adjusted_half (r : IntRange) (xs : Block Int) (hp : peak xs < 2^276) (i : Lane) :
    (xs i - reconstruct r true xs i).natAbs ≤ half (choose true (peak xs)) := by
  have h : 2^276 ≤ max32 := by decide
  simpa [uniformBudget, hp] using block_uniform r true xs (by omega) i

def convert (r : IntRange) (adj : Bool) (payloads : Block Byte) (xs : Block Source) :
    Encoded .int8 :=
  if (List.ofFn xs).any Source.special then ⟨255, payloads⟩
  else encode r adj (fun i => match xs i with | .finite x => x | _ => 0)

theorem convert_special (r : IntRange) (adj : Bool) (cs : Block Byte) (xs : Block Source)
    (i : Lane) (hi : (xs i).special = true) (p : Policy) (j : Lane) :
    decode p (convert r adj cs xs) j = .nan := by
  have h : (List.ofFn xs).any Source.special = true := List.any_eq_true.mpr
    ⟨xs i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  rw [convert, ite_eq_left h]
  rfl

theorem convert_finite (r : IntRange) (adj : Bool) (cs : Block Byte) (xs : Block Int) :
    convert r adj cs (fun i => .finite (xs i)) = encode r adj xs := by
  have h : (List.ofFn (fun i => Source.finite (xs i))).any Source.special = false := by
    apply List.any_eq_false.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Source.special, Bool.false_eq_true, not_false_eq_true]
  rw [convert, h]
  rfl

end MX.INT8
