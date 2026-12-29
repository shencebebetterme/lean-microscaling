import Microscaling.Narrow.Construct

/-!
# A two-block double rounding for every finite adjacent half pair

The first MXFP4 term is the midpoint. The second has magnitude one
2⁻²⁶ fraction of the distance to either endpoint. Choose its sign toward
the odd endpoint. The binary32 sum loses the perturbation and the cast
chooses the even endpoint. Direct rounding chooses the odd endpoint.
-/
namespace MX.Narrow.Construct
open FP.Search

private theorem unsigned {g : Grid} {w : Nat} (lt : w < g.sign) :
    g.index w = w ∧ g.negative w = false := by
  simp [Grid.index, lt, Grid.negative, Nat.not_le_of_gt lt]

private theorem unsigned_iff {g : Grid} {x w : Nat} (hs : g.stop ≤ g.sign) (hw : w < g.stop) :
    g.Rounded false x w ↔ (w = 0 ∨ pastMidpoint g.point x (w-1)) ∧
      ¬pastMidpoint g.point x w := by
  obtain ⟨idx, sign⟩ := unsigned (Nat.lt_of_lt_of_le hw hs)
  rw [← Grid.passes_iff]
  simp only [Grid.passes, Grid.Finite, decide_eq_true_eq, idx, sign, hw,
    show w < 2 * g.sign by omega, and_self, true_and]

theorem separated (i : Nat) :
    half.point i + 2^26 * epsilon i = center i ∧
    center i + 2^26 * epsilon i = half.point (i+1) := by
  have h := half_gap i
  have eq : 2^(bin i+274) = 2^27 * epsilon i := by
    unfold epsilon
    rw [← Nat.pow_add, show 27 + (bin i+247) = bin i+274 by omega]
  rw [eq] at h
  have := center_eq i
  omega

private theorem power (e : Nat) :
    single.point ((e+1) * 8388608) = 2^(e+172) := by
  change FP.grid (2^23) ((e+1)*2^23) * 2^149 = _
  simp only [FP.grid, Nat.mul_div_cancel _ (by decide : 0 < 2^23), Nat.mul_mod_left,
    Nat.succ_ne_zero, ite_false, Nat.add_zero, Nat.add_sub_cancel, ← Nat.pow_add]
  congr 1
  omega

/-- Both neighbouring binary32 spacings are at least four perturbations. -/
private theorem spacing {i j : Nat} (hj : (bin i+101) * 8388608 ≤ j) :
    single.point j + 4 * epsilon i ≤ single.point (j+1) := by
  change FP.grid 8388608 j * 2^149 + _ ≤ FP.grid 8388608 (j+1) * 2^149
  rw [grid_step (by decide), Nat.add_mul]
  apply Nat.add_le_add_left
  unfold epsilon
  rw [show (4:Nat) = 2^2 from rfl, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem first {i j x : Nat} (hj : j < single.stop) (mid : single.point j = center i)
    (lower : center i ≤ x + epsilon i) (upper : x ≤ center i + epsilon i) :
    single.Rounded false x j := by
  have le : (bin i+102)*8388608 ≤ j := by
    apply Classical.byContradiction
    intro small
    have lt := single.increasing (show j < (bin i+102)*8388608 by omega)
    rw [mid, power (bin i+101)] at lt
    have base : 2^(bin i+101+172) = 2^26 * epsilon i := by
      unfold epsilon
      rw [← Nat.pow_add, show 26 + (bin i+247) = bin i+101+172 by omega]
    rw [base] at lt
    have := (separated i).1
    omega
  have lt : (bin i+101)*8388608 < j := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by decide)) le
  have gapBelow := spacing (i := i) (j := j-1) (Nat.le_sub_one_of_lt lt)
  have gapAbove := spacing (i := i) (j := j) (Nat.le_of_lt lt)
  rw [show j - 1 + 1 = j by omega] at gapBelow
  have pos : 0 < epsilon i := Nat.pow_pos (by decide)
  rw [unsigned_iff (by decide) hj]
  unfold pastMidpoint
  rw [show j - 1 + 1 = j by omega]
  omega

private theorem between {x i : Nat} (hi : i+1 < half.stop)
    (lo : half.point i < x) (up : x < half.point (i+1)) :
    half.Rounded false x (if pastMidpoint half.point x i then i+1 else i) := by
  split
  · rw [unsigned_iff (by decide) hi]
    have := half.increasing (show i+1 < i+1+1 by omega)
    rw [Nat.add_sub_cancel]
    unfold pastMidpoint at *
    omega
  · rw [unsigned_iff (by decide) (show i < half.stop by omega)]
    refine ⟨?_, by assumption⟩
    by_cases zero : i = 0
    · exact Or.inl zero
    have := half.increasing (show i-1 < i by omega)
    right
    unfold pastMidpoint
    rw [show i-1+1 = i by omega]
    omega

def evenWord (i : Nat) := if i%2 = 0 then i else i+1
def oddWord (i : Nat) := if i%2 = 0 then i+1 else i
def perturbed (i : Nat) := if i%2 = 0 then center i + epsilon i else center i - epsilon i

private theorem outputs {i : Nat} (hi : i+1 < half.stop) :
    half.Rounded false (center i) (evenWord i) ∧
    half.Rounded false (perturbed i) (oddWord i) := by
  obtain ⟨lo, up⟩ := separated i
  have pos : 0 < epsilon i := Nat.pow_pos (by decide)
  have mid := between (x := center i) hi (by omega) (by omega)
  have off := between (x := perturbed i) hi (by unfold perturbed; split <;> omega)
    (by unfold perturbed; split <;> omega)
  have hm : evenWord i = (if pastMidpoint half.point (center i) i then i+1 else i) := by
    unfold evenWord pastMidpoint
    split <;> split <;> omega
  have ho : oddWord i = (if pastMidpoint half.point (perturbed i) i then i+1 else i) := by
    unfold oddWord pastMidpoint perturbed
    split <;> split <;> omega
  rw [hm, ho]
  exact ⟨mid, off⟩

private theorem exact_term {j : Nat} (hj : j < single.stop) (pos : 0 < single.point j)
    (neg : Bool) (a b : Operand) (h : dot a.value b.value =
      if neg then -(single.point j : Int) else (single.point j : Int)) :
    ∃ term : Term, term.Exact ∧ term.ideal = dot a.value b.value := by
  have lt : j < single.sign := Nat.lt_of_lt_of_le hj (by decide)
  refine ⟨⟨a, b, if neg then j+single.sign else j⟩, ?_, rfl⟩
  cases neg
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨idx, sign⟩ := unsigned lt
    simp [Term.Exact, Term.ideal, h, Grid.Finite, Grid.value, Grid.magnitude, idx, sign, hj,
      show j < 2 * single.sign by omega]
  · simp only [ite_true] at h
    have idx : single.index (j+single.sign) = j := by unfold Grid.index; split <;> omega
    have sign : single.negative (j+single.sign) = true := by
      simp only [Grid.negative, decide_eq_true_eq]
      omega
    simp [Term.Exact, Term.ideal, h, Grid.Finite, Grid.value, Grid.magnitude, idx, sign, hj, pos,
      show j+single.sign < 2 * single.sign by omega]

private theorem two_terms {i : Nat} (hi : i < half.stop) :
    ∃ a b : Term, a.Exact ∧ b.Exact ∧ a.ideal + b.ideal = (perturbed i : Int) := by
  obtain ⟨j, hj, centerJ⟩ := midpoint_exact hi
  rw [center_eq] at centerJ
  have mid : single.point j = center i := by omega
  have thick := (separated i).1
  have small : 0 < epsilon i := Nat.pow_pos (by decide)
  obtain ⟨a, b, eq⟩ := midpoint_dot hi
  obtain ⟨left, hl, val⟩ := exact_term hj (by omega) false a b (by rw [mid]; exact eq)
  let k := (bin i + 76) * 8388608
  have hk : k < single.stop := by
    change (bin i+76)*8388608 < 2139095040
    have := bin_bound hi
    omega
  have pk : single.point k = epsilon i := power (bin i+75)
  let neg := decide (i%2 ≠ 0)
  obtain ⟨c, d, off⟩ := perturbation_dot hi neg
  obtain ⟨right, hr, value⟩ := exact_term hk (by omega) neg c d (by rw [pk]; exact off)
  refine ⟨left, right, hl, hr, ?_⟩
  rw [val, value, eq, off]
  unfold neg perturbed
  simp only [decide_eq_true_eq]
  by_cases even : i % 2 = 0 <;> simp [even] <;> omega

/-- Every adjacent pair of nonnegative finite half words admits a genuine
two-block MXFP4 counterexample. This includes the zero and subnormal bins. -/
theorem every_boundary {i : Nat} (hi : i+1 < half.stop) :
    ∃ r : Record, r.blocks.length = 2 ∧ r.ideal = (perturbed i : Int) ∧
      single.magnitude r.accumulator = center i ∧ r.output = evenWord i ∧
      r.comparison = oddWord i ∧ r.verdict = .doubleRounding := by
  have finite : i < half.stop := by omega
  obtain ⟨a, b, ha, hb, sum⟩ := two_terms finite
  obtain ⟨j, hj, centerJ⟩ := midpoint_exact finite
  rw [center_eq] at centerJ
  have mid : single.point j = center i := by omega
  have idx := unsigned (Nat.lt_of_lt_of_le hj (by decide : single.stop ≤ single.sign))
  have mag : single.magnitude j = center i := by rw [Grid.magnitude, idx.1, mid]
  let r : Record := ⟨[a,b], j, evenWord i, oddWord i⟩
  have exactSum : r.ideal = (perturbed i : Int) := by
    simp [r, Record.ideal, sum]
  refine ⟨r, rfl, exactSum, mag, rfl, rfl, ?_⟩
  obtain ⟨even, odd⟩ := outputs hi
  have lower : center i ≤ perturbed i + epsilon i := by unfold perturbed; split <;> omega
  have upper : perturbed i ≤ center i + epsilon i := by unfold perturbed; split <;> omega
  have s : r.Stages := by
    refine ⟨by simp [r], ?_, ?_, ?_, ?_⟩
    · simp [r, ha, hb]
    · rw [exactSum, Int.natAbs_natCast, decide_eq_false (by omega)]
      exact first hj mid lower upper
    · change half.Rounded (single.negative j) (single.magnitude j) (evenWord i)
      rw [idx.2, mag]
      exact even
    · rw [exactSum, Int.natAbs_natCast, decide_eq_false (by omega)]
      exact odd
  apply s.double_iff.mpr
  change evenWord i ≠ oddWord i
  unfold evenWord oddWord
  split <;> omega

end MX.Narrow.Construct
