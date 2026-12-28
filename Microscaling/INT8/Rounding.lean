import Microscaling.INT8.Format

/-! Exact signed round-to-nearest, ties-to-even. Euclidean division
selects the lower neighbour even when the input is negative. -/
namespace MX.INT8

/-- Round at the given precision with no range limit. -/
def nearest (s : Scale) (x : Int) : Int :=
  let q := x / (step s : Int)
  let t := x % (step s : Int)
  if t < half s ∨ (t = half s ∧ q % 2 = 0) then q else q + 1

theorem centered (s : Scale) (x : Int) :
    (x - nearest s x * step s).natAbs ≤ half s ∧
    ((x - nearest s x * step s).natAbs = half s → nearest s x % 2 = 0) := by
  have hd : step s = 2 * half s := rfl
  have hp := step_pos s
  have hn : (step s : Int) ≠ 0 := by omega
  have h₀ := Int.emod_nonneg x hn
  have h₁ := Int.emod_lt x hn
  have h₂ := Int.emod_add_mul_ediv x (step s)
  rw [Int.mul_comm] at h₂
  simp only [nearest]
  split
  · omega
  · rw [Int.add_mul, Int.one_mul]
    omega

def clamp (r : IntRange) (z : Int) : Coeff r :=
  ⟨max (lower r) (min 127 z), by omega, by have := lower_bounds r; omega⟩

def round (r : IntRange) (s : Scale) (x : Int) : Coeff r := clamp r (nearest s x)

theorem round_clamp (r : IntRange) (s : Scale) (x : Int) :
    (round r s x).z = max (lower r) (min 127 (nearest s x)) := rfl

theorem separated (s : Scale) {a b : Int} (h : a < b) :
    a * step s + step s ≤ b * step s := by
  have h' := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega)
    (Int.natCast_nonneg (step s))
  rwa [Int.add_mul, Int.one_mul] at h'

/-- At either endpoint only the inward cell boundary is required. -/
theorem cell (r : IntRange) (s : Scale) (x : Int) :
    (lower r < (round r s x).z →
      -(half s : Int) ≤ x - (round r s x).value s ∧
      (x - (round r s x).value s = -(half s : Int) → (round r s x).z % 2 = 0)) ∧
    ((round r s x).z < 127 →
      x - (round r s x).value s ≤ half s ∧
      (x - (round r s x).value s = half s → (round r s x).z % 2 = 0)) := by
  have hc := centered s x
  have hd : step s = 2 * half s := rfl
  have hp := step_pos s
  have hb := round_clamp r s x
  unfold Coeff.value
  by_cases he : (round r s x).z = nearest s x
  · rw [he]; omega
  by_cases hl : (round r s x).z < nearest s x
  · have := separated s hl
    omega
  · have := separated s (show nearest s x < (round r s x).z by omega)
    omega

/-- Compare against every legal byte. A tie between distinct codes
forces an even output bit pattern, including at negative midpoints. -/
theorem rne (r : IntRange) (s : Scale) (x : Int) (q : Coeff r) :
    (x - (round r s x).value s).natAbs ≤ (x - q.value s).natAbs ∧
    ((x - (round r s x).value s).natAbs = (x - q.value s).natAbs →
      round r s x ≠ q → (round r s x).code.val % 2 = 0) := by
  by_cases he : (round r s x).z = q.z
  · rw [Coeff.ext he]
    simp
  have hc := cell r s x
  have hp := step_pos s
  have hd : step s = 2 * half s := rfl
  have hpar := code_parity (round r s x)
  unfold Coeff.value at hc ⊢
  by_cases hl : q.z < (round r s x).z
  · have := hc.1 (Int.lt_of_le_of_lt q.lo hl)
    have := separated s hl
    omega
  · have hg : (round r s x).z < q.z := by omega
    have := hc.2 (Int.lt_of_lt_of_le hg q.hi)
    have := separated s hg
    omega

theorem roundtrip (r : IntRange) (s : Scale) (q : Coeff r) :
    round r s (q.value s) = q := by
  have h := (rne r s (q.value s) q).1
  have hp := step_pos s
  apply Coeff.ext
  apply Int.eq_of_mul_eq_mul_right (show (step s : Int) ≠ 0 by omega)
  change (round r s (q.value s)).value s = q.value s
  omega

theorem round_zero (r : IntRange) (s : Scale) : round r s 0 = zero r := by
  simpa [Coeff.value, zero] using roundtrip r s (zero r)

theorem saturate_low (r : IntRange) (s : Scale) (x : Int)
    (hx : x ≤ (first r).value s) : round r s x = first r := by
  have h := (rne r s x (first r)).1
  apply Coeff.ext
  have hl : (first r).z ≤ (round r s x).z := (round r s x).lo
  apply Classical.byContradiction
  intro he
  have := separated s (show (first r).z < (round r s x).z by omega)
  have := step_pos s
  unfold Coeff.value at h hx
  omega

theorem saturate_high (r : IntRange) (s : Scale) (x : Int)
    (hx : (last r).value s ≤ x) : round r s x = last r := by
  have h := (rne r s x (last r)).1
  apply Coeff.ext
  have hl : (round r s x).z ≤ (last r).z := (round r s x).hi
  apply Classical.byContradiction
  intro he
  have := separated s (show (round r s x).z < (last r).z by omega)
  have := step_pos s
  unfold Coeff.value at h hx
  omega

end MX.INT8
