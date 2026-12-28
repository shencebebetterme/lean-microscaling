import Microscaling.INT8.Sharp

/-! Shared UE8M0 scale for the two fixed-point ranges. Six fraction
bits leave a single integer bit, so both use maxExp = 0. The extra
negative endpoint does not shift the scale of the positive half. -/
namespace MX.INT8

set_option exponentiation.threshold 512

/-- Zero uses S = 1. We saturate an overflowing scale to the last
finite byte. The adjustment adds one before either clamp. -/
def choose (adj : Bool) (p : Nat) : Scale :=
  if p = 0 then 127 else ⟨min 254 (p.log2 + adj.toNat - 22), by omega⟩

theorem choose_zero (adj : Bool) : choose adj 0 = 127 := rfl

theorem scale_formula (adj : Bool) (p : Nat) (hp : p ≠ 0) :
    (choose adj p).exponent = max (-127) (min 127 ((p.log2 : Int) - 149 + adj.toNat)) := by
  simp only [Scale.exponent, choose, ite_eq_right hp]
  omega

/-- In the top binary32 binade adjustment would request exponent 128. -/
theorem upper_clamp_iff (p : Nat) :
    127 < (p.log2 : Int) - 149 + 1 ↔ 2^276 ≤ p := by
  by_cases hz : p = 0
  · subst p; decide
  rw [← Nat.le_log2 hz]
  omega

theorem choose_top (adj : Bool) (p : Nat) (hp : 2^276 ≤ p) : choose adj p = 254 := by
  have h := (upper_clamp_iff p).mpr hp
  have hn : p ≠ 0 := by omega
  apply Fin.ext
  simp [choose, hn]
  omega

/-- The two scales coincide at both clamps. A zero peak also falls
below 2²² ticks, with its own choice of the unit scale. -/
theorem choose_eq_iff (p : Nat) :
    choose false p = choose true p ↔ p < 2^22 ∨ 2^276 ≤ p := by
  by_cases hz : p = 0
  · subst p; decide
  rw [show p < 2^22 ↔ ¬2^22 ≤ p by omega, ← Nat.le_log2 hz, ← Nat.le_log2 hz]
  simp [choose, hz]
  omega

theorem peak_range (adj : Bool) (p : Nat) (hp : p ≤ max32) :
    p < 128 * step (choose adj p) := by
  by_cases hz : p = 0
  · subst p; exact Nat.mul_pos (by decide) (step_pos _)
  have h := fits32 p hp
  have he : p.log2 + 1 ≤ 7 + ((choose adj p).val + 16) := by
    simp only [choose, ite_eq_right hz]
    omega
  rw [step_pow, show 128 = 2^7 by decide, ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) he)

/-- Below the upper clamp the adjusted scale puts the peak below S. -/
theorem adjusted_range (p : Nat) (hp : p < 2^276) :
    p < 64 * step (choose true p) := by
  by_cases hz : p = 0
  · subst p; exact Nat.mul_pos (by decide) (step_pos _)
  have h : ¬276 ≤ p.log2 := by rw [Nat.le_log2 hz]; omega
  have he : p.log2 + 1 ≤ 6 + ((choose true p).val + 16) := by
    simp [choose, hz]
    omega
  rw [step_pow, show 64 = 2^6 by decide, ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) he)

/-- The full negative tail is always inside the grid for finite
binary32 input, even when adjustment overflows. -/
theorem full_negative_error (adj : Bool) (p : Nat) (hp : p ≤ max32) (x : Int)
    (hn : -(p : Int) ≤ x) (hx : x ≤ 0) : error .full (choose adj p) x ≤ half (choose adj p) := by
  have h := peak_range adj p hp
  apply interior_error
  · rw [first_value, show capacity .full = 128 from rfl]
    omega
  · rw [last_value]
    omega

def negPeak (xs : Block Int) := peak (fun i => max (-(xs i)) 0)
def posPeak (xs : Block Int) := peak (fun i => max (xs i) 0)

theorem signed_bounds (xs : Block Int) (i : Lane) :
    -(negPeak xs : Int) ≤ xs i ∧ xs i ≤ posPeak xs := by
  have hn := le_peak (fun j => max (-(xs j)) 0) i
  have hp := le_peak (fun j => max (xs j) 0) i
  unfold negPeak posPeak
  omega

theorem signed_peak_le (xs : Block Int) (n p : Nat)
    (h : ∀ i, -(n : Int) ≤ xs i ∧ xs i ≤ p) : negPeak xs ≤ n ∧ posPeak xs ≤ p := by
  constructor <;> apply peak_le <;> intro i <;> have := h i <;> omega

theorem peak_eq (xs : Block Int) : peak xs = max (negPeak xs) (posPeak xs) := by
  apply Nat.le_antisymm
  · apply peak_le
    intro i
    have := signed_bounds xs i
    omega
  · have := signed_peak_le xs (peak xs) (peak xs) (fun i => by have := le_peak xs i; omega)
    omega

end MX.INT8
