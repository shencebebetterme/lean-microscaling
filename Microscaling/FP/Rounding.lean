import Microscaling.FP.Format
import Microscaling.FP.Search

/-! Saturating roundTiesToEven on the signed, scaled element grid. -/
namespace MX.FP
open Search

theorem increasing (k : Kind) (s : Scale) : Increasing (weight k s) :=
  fun _ _ h => weight_strict k s h

/-- Finite input in ticks. Round the magnitude and preserve the sign even
when a negative input rounds to a zero magnitude. -/
def round (k : Kind) (s : Scale) (x : Int) : Finite k :=
  ⟨decide (x < 0), ⟨nearest (weight k s) x.natAbs k.last,
    Nat.lt_succ_of_le (locate (weight_zero k s) _ _).le⟩⟩

theorem round_location (k : Kind) (s : Scale) (x : Int) :
    Location (weight k s) x.natAbs k.last (round k s x).idx.val :=
  locate (weight_zero k s) _ _

theorem round_error (k : Kind) (s : Scale) (x : Int) :
    (x - (round k s x).value s).natAbs =
      distance x.natAbs (weight k s (round k s x).idx.val) := by
  rw [value_signed]
  have hn : (round k s x).neg = decide (x < 0) := rfl
  simp only [hn, decide_eq_true_eq, distance]
  split <;> omega

theorem abs_value {k : Kind} (s : Scale) (c : Finite k) :
    (c.value s).natAbs = weight k s c.idx.val := by
  rw [value_signed]
  split <;> omega

theorem distance_le {k : Kind} (s : Scale) (x : Int) (c : Finite k) :
    distance x.natAbs (weight k s c.idx.val) ≤ (x - c.value s).natAbs := by
  rw [value_signed]
  unfold distance
  split <;> omega

private theorem index_zero {k : Kind} {s : Scale} (q : Finite k)
    (h : q.value s = 0) : q.idx.val = 0 := by
  have eq := abs_value s q
  by_cases hz : q.idx.val = 0
  · exact hz
  have := weight_strict k s (Nat.pos_of_ne_zero hz)
  rw [weight_zero] at this
  omega

theorem round_zero (k : Kind) (s : Scale) : (round k s 0).idx.val = 0 := by
  have h := (round_location k s 0).beats (increasing k s) 0 (Nat.zero_le _)
  unfold Beats at h
  rw [weight_zero] at h
  have he := round_error k s 0
  unfold distance at h
  unfold distance at he
  exact index_zero (s := s) _ (by omega)

/-- Every finite signed competitor is included, even the other zero.
On a tie with a different code the returned raw bit pattern is even. -/
theorem rne (k : Kind) (s : Scale) (x : Int) (c : Finite k) :
    (x - (round k s x).value s).natAbs ≤ (x - c.value s).natAbs ∧
    ((x - (round k s x).value s).natAbs = (x - c.value s).natAbs →
      round k s x ≠ c → (round k s x).code.val % 2 = 0) := by
  have h := (round_location k s x).beats (increasing k s) c.idx.val (Nat.le_of_lt_succ c.idx.isLt)
  have hc := distance_le s x c
  have he := round_error k s x
  refine ⟨he ▸ Nat.le_trans h.1 hc, ?_⟩
  intro tie different
  rw [code_parity]
  by_cases hi : (round k s x).idx.val = c.idx.val
  · by_cases hx : x = 0
    · subst x; rw [round_zero]
    have hn : (round k s x).neg ≠ c.neg := by
      intro eq
      exact different (Finite.ext eq (Fin.ext hi))
    have opp : (round k s x).value s = -c.value s := by
      rw [value_signed, value_signed, hi]
      split <;> split <;> simp_all
    have hz : c.value s = 0 := by omega
    rw [hi, index_zero c hz]
  · exact h.2 (Nat.le_antisymm h.1 (by omega)) hi

theorem exact_value (k : Kind) (s : Scale) (c : Finite k) :
    (round k s (c.value s)).value s = c.value s := by
  have h := (rne k s (c.value s) c).1
  omega

/-- The only lost bit when converting through an integer is the sign of zero. -/
theorem roundtrip (k : Kind) (s : Scale) (c : Finite k) :
    round k s (c.value s) = if c.isNegZero then ⟨false, c.idx⟩ else c := by
  have eq := congrArg Int.natAbs (exact_value k s c)
  rw [abs_value, abs_value] at eq
  have same : (round k s (c.value s)).idx = c.idx := by
    apply Fin.ext
    by_cases lt : (round k s (c.value s)).idx.val < c.idx.val
    · have := weight_strict k s lt; omega
    by_cases gt : c.idx.val < (round k s (c.value s)).idx.val
    · have := weight_strict k s gt; omega
    omega
  apply Finite.ext
  · change decide (c.value s < 0) = _
    rw [value_signed]
    by_cases hz : c.idx.val = 0
    · cases b : c.neg <;> simp [Finite.isNegZero, b, hz, weight_zero]
    · have hp := weight_strict k s (Nat.pos_of_ne_zero hz)
      rw [weight_zero] at hp
      cases b : c.neg <;> simp [Finite.isNegZero, b, hz, hp]
  · split <;> exact same

/-- Saturation agrees with rounding to the target precision with unbounded
upper exponent and then clamping the magnitude. -/
theorem round_clamp (k : Kind) (s : Scale) (x : Int) (i : Nat)
    (h : Unbounded (weight k s) x.natAbs i) :
    (round k s x).idx.val = min k.last i :=
  h.clamp (increasing k s) (weight_zero k s) _

end MX.FP
