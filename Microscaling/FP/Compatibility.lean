import Microscaling.FP.Block
import Microscaling.Block

/-! The original E2M1 implementation uses seven hard-coded thresholds.
Prove that the general search computes the very same signed codes. -/
namespace MX.FP

private theorem fp4_weight (s : Scale) (i : Fin 8) :
    (weight .e2m1 s i.val : Int) = FP4.mag i * FP4.step s := by
  have hu : ∀ j : Fin 8, (units .e2m1 j.val : Int) = FP4.mag j * 32768 := by decide
  simp only [weight, Int.natCast_mul, hu, FP4.step, factor, Int.natCast_pow]
  rw [show s.val + 21 = s.val + 6 + 15 from rfl, Int.pow_add 2 (s.val + 6) 15,
      show (2 : Int)^15 = 32768 by decide]
  grind

private theorem fp4_distance (s : Scale) (x : Nat) (i : Fin 8) :
    Search.distance x (weight .e2m1 s i.val) = ((x : Int) - FP4.mag i * FP4.step s).natAbs := by
  rw [← fp4_weight]
  unfold Search.distance
  omega

theorem fp4_index (s : Scale) (x : Int) :
    (round .e2m1 s x).idx = FP4.nearestMag x.natAbs (FP4.step s) := by
  apply Fin.ext
  have hl := round_location .e2m1 s x
  have inc := increasing .e2m1 s
  refine Search.unique inc hl.le (Nat.le_of_lt_succ (FP4.nearestMag _ _).isLt)
    (hl.beats inc) ?_
  intro j hj
  let c : Fin 8 := ⟨j, Nat.lt_succ_of_le hj⟩
  have h := FP4.nearestMag_spec x.natAbs (FP4.step s) (by omega) (FP4.step_pos s) c
  unfold Search.Beats
  rw [fp4_distance, show Search.distance x.natAbs (weight .e2m1 s j) = _
    from fp4_distance s x.natAbs c]
  exact h

private theorem fp4_code (c : Finite .e2m1) : c.code = FP4.sign c.neg c.idx := by
  obtain ⟨b, i⟩ := c
  cases b <;> apply Fin.ext <;> simp [Finite.code, FP4.sign, Kind.signBit, Kind.format, Format.width]

theorem fp4_round (s : Scale) (x : Int) : (round .e2m1 s x).code = FP4.round s x := by
  rw [fp4_code, fp4_index]
  rfl

theorem fp4_value (s : Scale) (c : Finite .e2m1) : c.value s = FP4.value s c.code := by
  rw (config := {transparency := .default}) [value_signed, fp4_code, FP4.value, FP4.sign_coeff, fp4_weight]
  split <;> simp [Int.neg_mul]

theorem fp4_choose (a : Bool) (p : Nat) : choose .e2m1 a p = FP4.choose a p := rfl

theorem fp4_encode (a : Bool) (xs : Block Int) : encode .e2m1 a xs = FP4.encode a xs := by
  unfold encode FP4.encode
  exact congrArg (Encoded.mk (f := .e2m1) (FP4.choose a (peak xs)).castSucc)
    (funext fun i => fp4_round (FP4.choose a (peak xs)) (xs i))

theorem fp4_reconstruct (a : Bool) (xs : Block Int) :
    reconstruct .e2m1 a xs = FP4.reconstruct a xs := by
  funext i
  simp only [reconstruct, FP4.reconstruct, fp4_value, fp4_round, fp4_choose, FP4.round]

theorem fp4_loss (a : Bool) (xs : Block Int) : loss .e2m1 a xs = FP4.loss a xs := by
  change ((List.ofFn (fun i : Lane => i)).map
    (fun i => (xs i - reconstruct .e2m1 a xs i).natAbs ^ 2)).sum = _
  rw [List.map_ofFn, fp4_reconstruct]
  rfl

theorem fp4_best (xs : Block Int) : best .e2m1 xs = FP4.best xs := by
  simp only [best, FP4.best, fp4_loss]

end MX.FP
