import Microscaling.INT8.Overflow
import Microscaling.FP.Binary32

/-! Binary32 input uses the same raw word decoder for all MX formats.
Both signed input zeros have a single INT8 representation. -/
namespace MX.INT8.Binary32

open MX.FP.Binary32 (Word source source_special source_finite special ticks inputs peak_bound)

def scalar (r : IntRange) (s : Scale) (w : Word) : Byte :=
  (INT8.scalar r s (source w)).code

theorem scalar_finite (r : IntRange) (s : Scale) (w : Word) (hf : special w = false) :
    scalar r s w = (round r s (ticks w)).code := by
  rw [scalar, source_finite _ hf]
  rfl

theorem signed_zero (r : IntRange) (s : Scale) :
    scalar r s 0 = 0 ∧ scalar r s ⟨2^31, by decide⟩ = 0 := by
  have h (w : Word) (hz : ticks w = 0) (hf : special w = false) : scalar r s w = 0 := by
    rw [scalar_finite _ _ _ hf, hz, round_zero]
    rfl
  exact ⟨h _ (by decide) (by decide), h _ (by decide) (by decide)⟩

def encode (r : IntRange) (a : Bool) (ws : Block Word) : Encoded .int8 :=
  convert r a (fun _ => 0) (fun i => source (ws i))

theorem encode_special (r : IntRange) (a : Bool) (ws : Block Word) (i : Lane)
    (hi : special (ws i)) (p : Policy) (j : Lane) : decode p (encode r a ws) j = .nan :=
  convert_special r a _ _ i (by simpa only [source_special] using hi) p j

theorem encode_finite (r : IntRange) (a : Bool) (ws : Block Word)
    (hf : ∀ i, special (ws i) = false) : encode r a ws = INT8.encode r a (inputs ws) := by
  have he : (fun i => source (ws i)) = (fun i => Source.finite (inputs ws i)) :=
    funext fun i => source_finite _ (hf i)
  rw [encode, he, convert_finite]

theorem decode_finite_word (r : IntRange) (a : Bool) (ws : Block Word)
    (hf : ∀ i, special (ws i) = false) (i : Lane) :
    decode { intRange := r } (encode r a ws) i = .finite (reconstruct r a (inputs ws) i) := by
  rw [encode_finite _ _ _ hf, reconstruct_correct]

theorem block_error (r : IntRange) (a : Bool) (ws : Block Word)
    (hf : ∀ i, special (ws i) = false) (i : Lane) :
    (ticks (ws i) - reconstruct r a (inputs ws) i).natAbs ≤ uniformBudget a (peak (inputs ws)) :=
  block_uniform r a _ (peak_bound ws hf) i

theorem parse_encoded (r : IntRange) (a : Bool) (ws : Block Word)
    (hf : ∀ i, special (ws i) = false) :
    parse? r (encode r a ws).scale (encode r a ws).lanes = some (compress r a (inputs ws)) := by
  rw [encode_finite _ _ _ hf]
  exact parse_encode r a _

theorem parse_special (r : IntRange) (a : Bool) (ws : Block Word) (i : Lane) (hi : special (ws i)) :
    parse? r (encode r a ws).scale (encode r a ws).lanes = none := by
  have h : (List.ofFn fun j => source (ws j)).any Source.special = true :=
    List.any_eq_true.mpr ⟨source (ws i), List.mem_ofFn.mpr ⟨i, rfl⟩, by rw [source_special]; exact hi⟩
  rw [encode, convert, ite_eq_left h]
  rfl

end MX.INT8.Binary32
