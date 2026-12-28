import Microscaling.FP.Error

/-! A sharp peak-dependent error bound using only one rounding operation.
If q is the nearest magnitude index at peak p, it suffices to examine p
and the midpoint immediately preceding q. Earlier gaps are no larger.
At q = 0 the preceding gap is defined to be zero. -/
namespace MX.FP
open Search

def gap (k : Kind) (s : Scale) (i : Nat) := weight k s i - weight k s (i-1)

theorem gap_mono (k : Kind) (s : Scale) {i j : Nat} (hle : i ≤ j) (hj : j ≤ k.last) :
    gap k s i ≤ gap k s j := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have h : ∀ t : Fin k.last,
        units k t.val - units k (t.val-1) ≤ units k (t.val+1) - units k t.val := by
      cases k <;> decide +kernel
    apply Nat.le_trans (ih (by omega))
    have h' := Nat.mul_le_mul_right (factor s) (h ⟨j, hj⟩)
    rw [Nat.sub_mul, Nat.sub_mul] at h'
    exact h'

def worst (k : Kind) (s : Scale) (p : Nat) : Nat :=
  let q := nearest (weight k s) p k.last
  max (gap k s q / 2) (distance p (weight k s q))

theorem worst_upper (k : Kind) (s : Scale) (p : Nat) (x : Int) (hp : x.natAbs ≤ p) :
    (x - (round k s x).value s).natAbs ≤ worst k s p := by
  let q := nearest (weight k s) p k.last
  have hq : q ≤ k.last := (locate (weight_zero k s) p k.last).le
  by_cases hx : x.natAbs < weight k s q
  · have hpos : 0 < q := by
      by_cases z : q = 0
      · rw [z, weight_zero] at hx; omega
      omega
    obtain ⟨_, hi, hl, hu⟩ := bisect_spec (w := weight k s) (x := x.natAbs)
      0 q (by rw [weight_zero]; omega) hx hpos
    have h := half_spacing k s x _ (Nat.lt_of_lt_of_le hi hq) hl (Nat.le_of_lt hu)
    have hg := gap_mono k s (show bisect (weight k s) x.natAbs 0 q + 1 ≤ q from hi) hq
    rw [gap, Nat.add_sub_cancel] at hg
    apply Nat.le_trans _ (Nat.le_max_left (gap k s q / 2) _)
    omega
  · rw [round_error]
    have cmp := ((round_location k s x).beats (increasing k s) q hq).1
    apply Nat.le_trans cmp
    apply Nat.le_trans _ (Nat.le_max_right _ (distance p (weight k s q)))
    unfold distance
    omega

/-- The larger of the endpoint error and the preceding half-gap is attained
on the integer tick grid. The proof needs no density assumption on the grid. -/
theorem worst_attained (k : Kind) (s : Scale) (p : Nat) :
    ∃ x : Int, x.natAbs ≤ p ∧ (x - (round k s x).value s).natAbs = worst k s p := by
  let q := nearest (weight k s) p k.last
  let e := distance p (weight k s q)
  let r := gap k s q / 2
  change ∃ x : Int, x.natAbs ≤ p ∧ (x - (round k s x).value s).natAbs = max r e
  by_cases h : r ≤ e
  · refine ⟨p, by omega, ?_⟩
    rw [round_error, Nat.max_eq_right h]
    rfl
  · let m := weight k s q - r
    have hp : m ≤ p := by unfold m; unfold e distance at h; omega
    have hm : (m : Int).natAbs ≤ p := by omega
    have upper := worst_upper k s p m hm
    change ((m : Int) - (round k s m).value s).natAbs ≤ max r e at upper
    refine ⟨m, hm, Nat.le_antisymm upper ?_⟩
    rw [Nat.max_eq_left (by omega), round_error, Int.natAbs_natCast]
    let j := (round k s m).idx.val
    change r ≤ distance m (weight k s j)
    unfold distance m r gap
    by_cases hj : j < q
    · have := (increasing k s).mono (show j ≤ q-1 by omega)
      omega
    · have := (increasing k s).mono (show q ≤ j by omega)
      omega

/-- The least uniform bound on the entire symmetric tick interval. -/
theorem worst_le_iff (k : Kind) (s : Scale) (p b : Nat) :
    worst k s p ≤ b ↔ ∀ x : Int, x.natAbs ≤ p → (x - (round k s x).value s).natAbs ≤ b := by
  constructor
  · exact fun h x hx => Nat.le_trans (worst_upper k s p x hx) h
  · intro h
    obtain ⟨x, hx, he⟩ := worst_attained k s p
    rw [← he]
    exact h x hx

theorem worst_le_bound (k : Kind) (s : Scale) (p : Nat) : worst k s p ≤ bound k s p :=
  (worst_le_iff _ _ _ _).mpr fun x hx => error_bound k s x p hx

end MX.FP
