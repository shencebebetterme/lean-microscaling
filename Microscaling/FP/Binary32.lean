import Microscaling.FP.Accumulator
import Microscaling.FP.Overflow

/-! A bit-preserving source interface for IEC 60559 binary32. Magnitudes
are evaluated as integers in units of 2⁻¹⁴⁹, without host floating point.
A sign bit is retained separately for negative zero. -/
namespace MX.FP.Binary32

abbrev Word := Fin (2^32)

def negative (w : Word) : Bool := decide (2^31 ≤ w.val)
def exponent (w : Word) := w.val / 2^23 % 256
def fraction (w : Word) := w.val % 2^23

theorem fields (w : Word) :
    (negative w).toNat * 2^31 + exponent w * 2^23 + fraction w = w.val := by
  unfold negative exponent fraction
  by_cases h : 2^31 ≤ w.val <;> simp [h] <;> omega

/-- For normals the hidden bit contributes 2²³. The exponent of the
least significant bit, relative to one tick, is E − 1. -/
def magnitude (w : Word) : Nat :=
  if exponent w = 0 then fraction w else (2^23 + fraction w) * 2^(exponent w - 1)

def ticks (w : Word) : Int :=
  if negative w then -(magnitude w : Int) else magnitude w

def special (w : Word) := decide (exponent w = 255)

def source (w : Word) : Source :=
  if special w then
    if fraction w = 0 then .inf (negative w) else .nan
  else .finite (ticks w)

theorem source_special (w : Word) : (source w).special = special w := by
  unfold source
  split
  · split <;> simp_all [Source.special]
  · simp_all [Source.special]

theorem source_finite (w : Word) (h : special w = false) : source w = .finite (ticks w) := by
  simp [source, h]

theorem abs_ticks (w : Word) : (ticks w).natAbs = magnitude w := by
  unfold ticks
  split <;> omega

theorem zero_iff (w : Word) : ticks w = 0 ↔ w.val = 0 ∨ w.val = 2^31 := by
  have ha := abs_ticks w
  have he : magnitude w = 0 ↔ exponent w = 0 ∧ fraction w = 0 := by
    unfold magnitude
    split
    · simp_all
    · have := Nat.mul_pos (by omega : 0 < 2^23 + fraction w)
        (Nat.pow_pos (n := exponent w - 1) (by decide : 0 < 2))
      omega
  unfold exponent fraction at he
  omega

theorem finite_bound (w : Word) (h : special w = false) : (ticks w).natAbs ≤ max32 := by
  have hf : fraction w < 2^23 := Nat.mod_lt _ (by decide)
  have hex : exponent w < 256 := Nat.mod_lt _ (by decide)
  have hn : exponent w ≠ 255 := by simpa [special] using h
  rw [abs_ticks]
  unfold magnitude
  split
  · exact Nat.le_trans (Nat.le_of_lt hf) (by decide)
  · exact Nat.mul_le_mul (by omega : 2^23 + fraction w ≤ 2^24 - 1)
      (Nat.pow_le_pow_right (by decide) (by omega : exponent w - 1 ≤ 104+149))

/-- Round a finite source word with its original sign. The magnitude is
unchanged by replacing the sign of an exact zero. -/
def roundedWord (k : Kind) (s : Scale) (w : Word) : Finite k :=
  ⟨negative w, (round k s (ticks w)).idx⟩

theorem word_round (k : Kind) (s : Scale) (w : Word) (h : w.val ≠ 2^31) :
    roundedWord k s w = round k s (ticks w) := by
  by_cases hz : ticks w = 0
  · have hv := (zero_iff w).mp hz
    have hn : negative w = false := by simp [negative]; omega
    simp [roundedWord, round, hn, hz]
  · have sign : decide (ticks w < 0) = negative w := by
      unfold ticks at *
      cases hs : negative w <;> simp [hs] at hz ⊢ <;> omega
    unfold roundedWord round
    rw [sign]

theorem word_value (k : Kind) (s : Scale) (w : Word) :
    (roundedWord k s w).value s = (round k s (ticks w)).value s := by
  by_cases h : w.val = 2^31
  · have hz := (zero_iff w).mpr (Or.inr h)
    rw [value_signed, value_signed]
    simp [roundedWord, hz, round_zero, weight_zero]
  · rw [word_round k s w h]

theorem negative_zero (k : Kind) (s : Scale) :
    (roundedWord k s ⟨2^31, by decide⟩).code.val = k.signBit := by
  have hz : ticks ⟨2^31, by decide⟩ = 0 := by decide
  have hn : negative ⟨2^31, by decide⟩ = true := by decide
  simp only [roundedWord, Finite.code, hn, hz, round_zero, ite_true, Nat.add_zero]

/-- Standalone scalar conversion. FP4/6 clamp infinities and use positive
zero for NaN (a local choice). FP8 uses Table 3. -/
def scalar (k : Kind) (mode : Mode) (s : Scale) (w : Word) : Code k.format :=
  if w.val = 2^31 then (roundedWord k s w).code
  else
    match k with
    | .e4m3 => Eight.e4m3.scalar mode s (source w)
    | .e5m2 => Eight.e5m2.scalar mode s (source w)
    | kind =>
      match source w with
      | .nan => (Finite.mk (k := kind) false ⟨0, by omega⟩).code
      | .inf neg => (Finite.mk (k := kind) neg (Fin.last kind.last)).code
      | .finite x => (round kind s x).code

theorem sat_finite (k : Kind) (s : Scale) (w : Word) (hf : special w = false) :
    scalar k .sat s w = (roundedWord k s w).code := by
  unfold scalar
  split
  · rfl
  · rw [word_round _ _ _ (by assumption), source_finite _ hf]
    cases k <;> rfl

theorem rne (k : Kind) (s : Scale) (w : Word) (c : Finite k) :
    (ticks w - (roundedWord k s w).value s).natAbs ≤ (ticks w - c.value s).natAbs ∧
    ((ticks w - (roundedWord k s w).value s).natAbs = (ticks w - c.value s).natAbs →
      roundedWord k s w ≠ c → (roundedWord k s w).code.val % 2 = 0) := by
  by_cases h : w.val = 2^31
  · have hz := (zero_iff w).mpr (Or.inr h)
    rw [word_value, code_parity]
    refine ⟨(FP.rne k s (ticks w) c).1, fun _ _ => ?_⟩
    simp [roundedWord, hz, round_zero]
  · rw [word_round k s w h]
    exact FP.rne k s _ c

def inputs (ws : Block Word) : Block Int := fun i => ticks (ws i)

theorem peak_bound (ws : Block Word) (hf : ∀ i, special (ws i) = false) :
    peak (inputs ws) ≤ max32 := by
  have aux (l : List Nat) (h : ∀ x ∈ l, x ≤ max32) : l.foldr max 0 ≤ max32 := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      apply Nat.max_le_of_le_of_le (h _ (by simp))
      exact ih fun t ht => h t (by simp [ht])
  apply aux
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact finite_bound _ (hf i)

def encode (k : Kind) (a : Bool) (ws : Block Word) : Encoded k.format :=
  if (List.ofFn ws).any special then
    ⟨255, fun _ => ⟨0, Nat.pow_pos (by decide)⟩⟩
  else
    let s := choose k a (peak (inputs ws))
    ⟨s.castSucc, fun i => (roundedWord k s (ws i)).code⟩

theorem encode_special (k : Kind) (a : Bool) (ws : Block Word) (i : Lane)
    (hi : special (ws i)) (p : Policy) (j : Lane) : decode p (encode k a ws) j = .nan := by
  have h : (List.ofFn ws).any special = true :=
    List.any_eq_true.mpr ⟨ws i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  rw [encode, ite_eq_left h]
  rfl

theorem encode_finite (k : Kind) (a : Bool) (ws : Block Word) (hf : ∀ i, special (ws i) = false) :
    let s := choose k a (peak (inputs ws))
    encode k a ws = ⟨s.castSucc, fun i => (roundedWord k s (ws i)).code⟩ := by
  have h : (List.ofFn ws).any special = false := by
    apply List.any_eq_false.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp [hf]
  rw [encode, h]
  rfl

theorem decode_finite_word (k : Kind) (a : Bool) (ws : Block Word)
    (hf : ∀ i, special (ws i) = false) (i : Lane) :
    let s := choose k a (peak (inputs ws))
    decode {} (encode k a ws) i =
      if (roundedWord k s (ws i)).isNegZero then .negZero
      else .finite (reconstruct k a (inputs ws) i) := by
  let s := choose k a (peak (inputs ws))
  have h := decode_value s (fun j => roundedWord k s (ws j)) i
  rw [word_value] at h
  rw [encode_finite _ _ _ hf]
  exact h

theorem block_error (k : Kind) (a : Bool) (ws : Block Word) (hf : ∀ i, special (ws i) = false)
    (i : Lane) :
    let s := choose k a (peak (inputs ws))
    (ticks (ws i) - (roundedWord k s (ws i)).value s).natAbs ≤ uniformBudget k a s := by
  simp only [word_value]
  exact block_uniform k a _ (peak_bound ws hf) i

/-- Finite packing retains negative zeros as raw bits. -/
def packed (k : Kind) (a : Bool) (ws : Block Word) : Packed k :=
  let s := choose k a (peak (inputs ws))
  pack s (fun i => roundedWord k s (ws i))

/-- The exact bytes returned by the finite branch of `encode` are accepted
by the checked packed-dot entry point. -/
theorem parse_encoded (k : Kind) (a : Bool) (ws : Block Word) (hf : ∀ i, special (ws i) = false) :
    parse? k (encode k a ws).scale (packBits k (encode k a ws).lanes) =
      some (packed k a ws) := by
  rw [encode_finite _ _ _ hf]
  exact parse_roundtrip (packed k a ws)

theorem parse_special (k : Kind) (a : Bool) (ws : Block Word) (i : Lane) (hi : special (ws i)) :
    parse? k (encode k a ws).scale (packBits k (encode k a ws).lanes) = none := by
  have h : (List.ofFn ws).any special = true :=
    List.any_eq_true.mpr ⟨ws i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  rw [encode, ite_eq_left h]
  rfl

theorem packed_values (k : Kind) (a : Bool) (ws : Block Word) :
    (packed k a ws).values = reconstruct k a (inputs ws) := by
  funext i
  simp only [Packed.values, packed, get_pack]
  exact word_value k (choose k a (peak (inputs ws))) (ws i)

/-- End to end, from the serialized blocks back to a dot in squared ticks.
Successful validation excludes nonfinite source words. -/
theorem serialized_dot_error (order : Order) (a b : Kind) (u v : Bool) (x y : Block Word)
    (p : Packed a) (q : Packed b)
    (hx : parse? a (encode a u x).scale (packBits a (encode a u x).lanes) = some p)
    (hy : parse? b (encode b v y).scale (packBits b (encode b v y).lanes) = some q) :
    (dot (inputs x) (inputs y) - fixedDot order p q).natAbs ≤
      dotBound a b u v (inputs x) (inputs y) := by
  have checked (k : Kind) (adj : Bool) (ws : Block Word) (z : Packed k)
      (h : parse? k (encode k adj ws).scale (packBits k (encode k adj ws).lanes) = some z) :
      packed k adj ws = z := by
    have hf : ∀ i, special (ws i) = false := by
      intro i
      cases hs : special (ws i) with
      | false => rfl
      | true => rw [parse_special _ _ _ _ hs] at h; contradiction
    rw [parse_encoded _ _ _ hf] at h
    exact Option.some.inj h
  rw [← checked _ _ _ _ hx, ← checked _ _ _ _ hy, fixed_eq_kernel, kernel_values,
    packed_values, packed_values]
  exact dot_error _ _ _ _ _ _

end MX.FP.Binary32
