import Microscaling.Narrow.Round

/-!
# When can two nearest-even roundings disagree with one?

Every binary16 midpoint, including the subnormal range, is representable
in binary32. Thus rounding to binary32 cannot cross such a boundary strictly.
A disagreement requires landing *on* the boundary from the side rounded
away by the even tie rule. It always moves exactly one magnitude code.
-/
namespace MX.Narrow
open FP.Search

theorem grid_step {r : Nat} (hr : 0 < r) (i : Nat) :
    FP.grid r (i+1) = FP.grid r i + 2^(i / r - 1) := by
  have div : (i/r) * r + i%r = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i r
  have rem := Nat.mod_lt i hr
  unfold FP.grid
  dsimp only
  by_cases edge : i % r + 1 = r
  · have next : i+1 = (i/r+1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [next, Nat.mul_div_cancel _ hr, Nat.mul_mod_left]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_zero, Nat.add_sub_cancel]
    by_cases sub : i/r = 0
    · rw [sub]; simp; omega
    rw [ite_eq_right sub, show 2^(i/r) = 2^(i/r-1)*2 by
      rw [← Nat.pow_succ, show (i/r-1).succ = i/r from Nat.sub_add_cancel (Nat.pos_of_ne_zero sub)]]
    rw [← Nat.succ_mul, show (r + i%r).succ = r * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2]
  · have eq : (i+1)/r = i/r := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
    have mod : (i+1)%r = i%r+1 := by rw [Nat.mod_eq_sub_div_mul, eq]; omega
    rw [eq, mod]
    split <;> simp [← Nat.add_assoc, Nat.add_mul]

/-- Parameters of the midpoint immediately above magnitude code i. -/
def bin (i : Nat) := i / 1024 - 1

def odd (i : Nat) := 2 * (if i / 1024 = 0 then i % 1024 else 1024 + i % 1024) + 1

theorem odd_bounds (i : Nat) : 0 < odd i ∧ odd i < 4096 := by
  unfold odd
  split <;> omega

theorem bin_bound {i : Nat} (hi : i < half.stop) : bin i ≤ 29 := by
  change i < 31744 at hi
  unfold bin
  omega

set_option exponentiation.threshold 512 in
theorem half_gap (i : Nat) :
    half.point (i+1) = half.point i + 2^(bin i+274) := by
  change FP.grid 1024 (i+1) * 2^274 = FP.grid 1024 i * 2^274 + 2^(bin i+274)
  rw [grid_step (by decide), Nat.add_mul, Nat.pow_add]
  rfl

set_option exponentiation.threshold 512 in
theorem half_sum (i : Nat) :
    half.point i + half.point (i+1) = 2 * (odd i * 2^(bin i+273)) := by
  let m := if i/1024 = 0 then i % 1024 else 1024 + i%1024
  rw [half_gap]
  change m * 2^(bin i) * 2^274 + (m * 2^(bin i) * 2^274 + 2^(bin i + 274)) =
    2 * ((2*m+1) * 2^(bin i+273))
  rw [Nat.pow_add 2 (bin i) 274, Nat.pow_add 2 (bin i) 273, show (2:Nat)^274 = 2*2^273 by decide]
  grind

/-- Reuse the exact-cast proof for short significands on the binary32 grid. -/
private theorem short (m k : Nat) (hm : m < 2^24) (hk : k ≤ 253) :
    ∃ j, j < single.stop ∧ FP.grid (2^23) j = m * 2^k := by
  obtain ⟨z, _, he⟩ := GGML.F32.scaled_exact m k (by simpa using hm) hk
  refine ⟨z.code.val, z.code.isLt, ?_⟩
  have ht := congrArg Int.natAbs he
  simp only [GGML.F32.Number.value, GGML.F32.point, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast, Nat.pow_add, show Int.natAbs 2 = 2 from rfl] at ht
  split at ht <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, ← Nat.mul_assoc] at ht <;> omega

set_option exponentiation.threshold 512 in
/-- Includes i = 0 (half the minimum subnormal) and the final finite
boundary with the first hypothetical number in the next binade. -/
theorem midpoint_exact {i : Nat} (hi : i < half.stop) :
    ∃ j, j < single.stop ∧ half.point i + half.point (i+1) = 2 * single.point j := by
  obtain ⟨j, hj, hjm⟩ := short (odd i) (bin i+124)
    (by have := odd_bounds i; omega) (by have := bin_bound hi; omega)
  refine ⟨j, hj, ?_⟩
  rw [half_sum]
  change _ = 2 * (FP.grid (2^23) j * 2^149)
  rw [hjm, Nat.mul_assoc, ← Nat.pow_add]

/-- The residual has the wrong sign for the parity of the lower endpoint. -/
def Trap (x m i : Nat) : Prop :=
  2*m = half.point i + half.point (i+1) ∧
  ((i % 2 = 0 ∧ m < x) ∨ (i % 2 = 1 ∧ x < m))

private theorem unique_trap {x m i j : Nat} (a : Trap x m i) (b : Trap x m j) : i = j := by
  have ha := a.1
  have hb := b.1
  by_cases h : i < j
  · have smaller := half.increasing h
    have larger := half.increasing (Nat.add_lt_add_right h 1)
    omega
  by_cases h : j < i
  · have smaller := half.increasing h
    have larger := half.increasing (Nat.add_lt_add_right h 1)
    omega
  omega

variable {x a r d : Nat}

/-- Crossing a particular boundary between the two results has a necessary
and sufficient local test. The two roundings need only satisfy their
mathematical nearest-even properties. -/
theorem crossed (first : Unbounded single.point x a)
    (second : Unbounded half.point (single.point a) r)
    (direct : Unbounded half.point x d) {i : Nat} (hi : i < half.stop) :
    ((r ≤ i ∧ i < d) ∨ (d ≤ i ∧ i < r)) ↔ Trap x (single.point a) i := by
  obtain ⟨j, _, hj⟩ := midpoint_exact hi
  have h₁ := second.overflow half.increasing i
  have h₂ := direct.overflow half.increasing i
  have h₃ := (first j).1
  unfold pastMidpoint at h₁ h₂
  unfold distance at h₃
  unfold Trap
  omega

def AdjacentError (x m r d : Nat) : Prop :=
  (d = r+1 ∧ m < x ∧ Trap x m r) ∨ (r = d+1 ∧ x < m ∧ Trap x m d)

/-- A mismatch between finite outputs is exactly an adjacent-code error
at the midpoint selected by the first rounding. -/
theorem mismatch_iff (first : Unbounded single.point x a)
    (second : Unbounded half.point (single.point a) r)
    (direct : Unbounded half.point x d) (hr : r < half.stop) (hd : d < half.stop) :
    r ≠ d ↔ AdjacentError x (single.point a) r d := by
  have atBoundary := fun {i} hi => crossed first second direct (i := i) hi
  unfold AdjacentError
  constructor
  · intro neq
    by_cases h : r < d
    · have h₁ := (atBoundary hr).mp (by omega)
      have h₂ := (atBoundary (i := d-1) (by omega)).mp (by omega)
      have := unique_trap h₁ h₂
      have side := direct.overflow half.increasing r
      unfold pastMidpoint at side
      unfold Trap at h₁
      exact Or.inl ⟨by omega, by omega, h₁⟩
    · have h₁ := (atBoundary hd).mp (by omega)
      have h₂ := (atBoundary (i := r-1) (by omega)).mp (by omega)
      have := unique_trap h₁ h₂
      have side := direct.overflow half.increasing d
      unfold pastMidpoint at side
      unfold Trap at h₁
      exact Or.inr ⟨by omega, by omega, h₁⟩
  · rintro (⟨eq, _⟩ | ⟨eq, _⟩) <;> omega

theorem AdjacentError.farther {x m r d : Nat} (h : AdjacentError x m r d) :
    distance x (half.point d) < distance x (half.point r) := by
  unfold AdjacentError Trap distance at *
  rcases h with ⟨rfl, _, e, side⟩ | ⟨rfl, _, e, side⟩
  · have := half.increasing (show r < r+1 by omega)
    omega
  · have := half.increasing (show d < d+1 by omega)
    omega

end MX.Narrow
