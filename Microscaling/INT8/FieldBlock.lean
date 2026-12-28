import Microscaling.INT8.Fields

/-! Direct binary32-to-MXINT8 conversion at a supplied adjustment.
The scale calculation compares exponent bytes and the leading fraction
bit of subnormal inputs. It never constructs the full tick magnitudes. -/
namespace MX.INT8.Binary32

open MX.FP.Binary32 (Word exponent fraction special magnitude ticks inputs abs_ticks)

def isZero (w : Word) : Bool := expField w == 0 && (fracField w).toNat == 0

/-- A zero lane contributes byte zero to the maximum. The all-zero
case is handled separately. With adjustment, subnormals in the
upper half of their range select byte 1. -/
def laneScale (adj : Bool) (w : Word) : Nat :=
  if expField w = 0 then
    if (fracField w).toNat < 2^22 then 0 else adj.toNat
  else min 254 (expField w + adj.toNat)

theorem laneScale_bound (adj : Bool) (w : Word) : laneScale adj w < 255 := by
  unfold laneScale
  split
  · split <;> cases adj <;> decide
  · omega

theorem isZero_iff (w : Word) : isZero w ↔ (ticks w).natAbs = 0 := by
  simp only [isZero, exp_eq, frac_eq, Bool.and_eq_true, beq_iff_eq, abs_ticks]
  rw [magnitude]
  split
  · simp_all
  · have := Nat.mul_pos (show 0 < 2^23 + fraction w by omega)
      (Nat.two_pow_pos (exponent w - 1))
    omega

private theorem log_normal (w : Word) (he : exponent w ≠ 0) (hm : magnitude w ≠ 0) :
    (magnitude w).log2 = exponent w + 22 := by
  have lo : exponent w + 22 ≤ (magnitude w).log2 := by
    rw [Nat.le_log2 hm, show exponent w + 22 = 23 + (exponent w - 1) by omega,
      Nat.pow_add, magnitude, ite_eq_right he]
    exact Nat.mul_le_mul_right _ (by omega)
  have hi : (magnitude w).log2 < exponent w + 23 := by
    rw [Nat.log2_lt hm, show exponent w + 23 = 24 + (exponent w - 1) by omega,
      Nat.pow_add, magnitude_eq]
    exact Nat.mul_lt_mul_of_pos_right (significand_bound w) (Nat.two_pow_pos _)
  omega

theorem laneScale_eq (adj : Bool) (w : Word) :
    laneScale adj w =
      if (ticks w).natAbs = 0 then 0 else (choose adj (ticks w).natAbs).val := by
  simp only [laneScale, exp_eq, frac_eq, abs_ticks]
  by_cases he : exponent w = 0
  · have hf : fraction w < 2^23 := Nat.mod_lt _ (by decide)
    simp only [he, ite_true, magnitude]
    by_cases hz : fraction w = 0
    · simp [hz]
    have hi := (Nat.log2_lt hz).mpr hf
    have hl := Nat.log2_lt (k := 22) hz
    cases adj
    · simp [choose, hz]; omega
    · simp [choose, hz]; split <;> omega
  · have hm : magnitude w ≠ 0 := by
      rw [magnitude, ite_eq_right he]
      exact Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
    simp [he, hm, choose, log_normal w he hm]
    omega

def scaleBits (adj : Bool) (ws : Block Word) : Scale :=
  if (List.ofFn ws).all isZero then 127
  else
    ⟨peak (fun i => (laneScale adj (ws i) : Int)), by
      have h := peak_le (fun i => (laneScale adj (ws i) : Int)) 254 (by
        intro i
        have := laneScale_bound adj (ws i)
        omega)
      omega⟩

private theorem zeros_iff (ws : Block Word) :
    (List.ofFn ws).all isZero ↔ peak (inputs ws) = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply peak_le
    intro i
    exact Nat.le_of_eq ((isZero_iff _).mp (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  · intro h w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    apply (isZero_iff _).mpr
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (le_peak (inputs ws) i) (Nat.le_of_eq h))

theorem scaleBits_eq (adj : Bool) (ws : Block Word) :
    scaleBits adj ws = choose adj (peak (inputs ws)) := by
  rw [scaleBits]
  split
  · next h => rw [(zeros_iff ws).mp h, choose_zero]
  · next h =>
      have hp : peak (inputs ws) ≠ 0 := fun hz => h ((zeros_iff ws).mpr hz)
      apply Fin.ext
      change peak (fun i => (laneScale adj (ws i) : Int)) = (choose adj (peak (inputs ws))).val
      apply Nat.le_antisymm
      · apply peak_le
        intro i
        rw [Int.natAbs_natCast, laneScale_eq]
        split
        · exact Nat.zero_le _
        · next hn =>
            have hl : (ticks (ws i)).natAbs.log2 ≤ (peak (inputs ws)).log2 :=
              (Nat.le_log2 hp).mpr (Nat.le_trans ((Nat.le_log2 hn).mp (Nat.le_refl _))
                (le_peak (inputs ws) i))
            simp only [choose, ite_eq_right hp, ite_eq_right hn]
            omega
      · obtain ⟨i, hi⟩ := peak_attained (inputs ws)
        change (ticks (ws i)).natAbs = peak (inputs ws) at hi
        have hb := le_peak (fun j => (laneScale adj (ws j) : Int)) i
        rw [Int.natAbs_natCast, laneScale_eq, hi, ite_eq_right hp] at hb
        exact hb

def encodeBits (r : IntRange) (adj : Bool) (ws : Block Word) : Encoded .int8 :=
  if (List.ofFn ws).any (fun w => decide (expField w = 255)) then ⟨255, fun _ => 0⟩
  else
    let s := scaleBits adj ws
    ⟨s.castSucc, fun i => (roundBits r s (ws i)).code⟩

theorem encodeBits_eq (r : IntRange) (adj : Bool) (ws : Block Word) :
    encodeBits r adj ws = encode r adj ws := by
  have hf : (fun w => decide (expField w = 255)) = special := by
    funext w
    simp [exp_eq, special]
  rw [encodeBits, hf]
  split
  · next h =>
      obtain ⟨w, hw, hs⟩ := List.any_eq_true.mp h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      have h' : (List.ofFn fun j => FP.Binary32.source (ws j)).any Source.special = true :=
        List.any_eq_true.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by rw [FP.Binary32.source_special]; exact hs⟩
      rw [encode, convert, ite_eq_left h']
      rfl
  · next h =>
      have hn (i : Lane) : special (ws i) = false := by
        apply Bool.eq_false_iff.mpr
        intro hs
        exact h (List.any_eq_true.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hs⟩)
      rw [encode_finite _ _ _ hn, scaleBits_eq]
      simp only [roundBits_eq]
      rfl

end MX.INT8.Binary32
