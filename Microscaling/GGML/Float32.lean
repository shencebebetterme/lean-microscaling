import Microscaling.FP.Binary32

/-!
# Binary32 output rounding for the GGML dot

The smallest positive Q8_0 delta, 2⁻²⁴, times the smallest halved MX
scale, 2⁻¹²⁸, is one 2⁻¹⁵² unit. All exact operations below stay on this
grid. One binary32 subnormal step is eight such units. Include the first
point of the next binade as a sentinel to detect overflow before encoding.
-/
namespace MX.GGML.F32
open FP.Search

abbrev endCode : Nat := 0x7f800000

def point (n : Nat) := FP.grid (2^23) n * 8

theorem increasing : Increasing point := fun _ _ h =>
  Nat.mul_lt_mul_of_pos_right (FP.grid_strict (by decide) h) (by decide)

theorem origin : point 0 = 0 := by decide

structure Number where
  negative : Bool
  code : Fin endCode
  deriving DecidableEq, Repr

def zero : Number := ⟨false, 0⟩

def Number.value (a : Number) : Int :=
  if a.negative then -(point a.code : Int) else point a.code

def Number.word (a : Number) : FP.Binary32.Word :=
  ⟨a.negative.toNat * 2^31 + a.code.val, by
    have h := a.code.isLt
    unfold endCode at h
    cases a.negative <;> simp <;> omega⟩

/-- The number consumed by the next operation agrees with the reported
raw bits, including unsigned magnitudes in the subnormal binade. -/
theorem fields (a : Number) :
    FP.Binary32.special a.word = false ∧ FP.Binary32.ticks a.word * 8 = a.value := by
  have h := a.code.isLt
  unfold endCode at h
  have hneg : FP.Binary32.negative a.word = a.negative := by
    unfold FP.Binary32.negative
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [Number.word]
    cases a.negative <;> simp <;> omega
  have hex : FP.Binary32.exponent a.word = a.code.val / 2^23 := by
    simp only [FP.Binary32.exponent, Number.word]
    cases a.negative <;> simp <;> omega
  have hm : FP.Binary32.fraction a.word = a.code.val % 2^23 := by
    simp only [FP.Binary32.fraction, Number.word]
    cases a.negative <;> simp <;> omega
  constructor
  · simp only [FP.Binary32.special, hex, decide_eq_false_iff_not]
    omega
  · simp only [FP.Binary32.ticks, FP.Binary32.magnitude, hex, hm, hneg, Number.value,
      point, FP.grid]
    by_cases z : a.code.val / 2^23 = 0
    · simp only [z, ite_true, Nat.zero_sub, Nat.pow_zero, Nat.mul_one, Int.natCast_mul]
      split <;> omega
    · simp only [ite_eq_right z, Int.natCast_mul]
      split <;> omega

/-- Exact zero maps to +0. Nonzero inputs that underflow to zero retain
their sign. No infinities or NaNs enter the next operation. -/
def round? (x : Int) : Option Number :=
  let q := nearest point x.natAbs endCode
  if h : q < endCode then some ⟨decide (x < 0), ⟨q, h⟩⟩ else none

variable {x : Int} {a : Number}

theorem chosen (h : round? x = some a) :
    a.negative = decide (x < 0) ∧ a.code.val = nearest point x.natAbs endCode := by
  unfold round? at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- The odd final finite bit pattern loses a tie to the sentinel. -/
theorem overflow_iff (x : Int) :
    round? x = none ↔ point (endCode - 1) + point endCode ≤ 2 * x.natAbs := by
  obtain ⟨i, hi⟩ := unbounded_exists increasing origin x.natAbs
  have h := hi.overflow increasing (endCode - 1)
  have o : (endCode - 1) % 2 = 1 := by decide
  rw [pastMidpoint, show endCode - 1 + 1 = endCode by decide] at h
  unfold round?
  dsimp only
  have hc := hi.clamp increasing origin endCode
  split <;> simp only [reduceCtorEq, true_iff, false_iff] <;> omega

theorem round_error (h : round? x = some a) :
    (x - a.value).natAbs = distance x.natAbs (point a.code) := by
  simp only [Number.value, (chosen h).1, decide_eq_true_eq, distance]
  split <;> omega

/-- Nearest-even against every finite signed binary32 competitor. -/
theorem rne (h : round? x = some a) (b : Number) :
    (x - a.value).natAbs ≤ (x - b.value).natAbs ∧
    ((x - a.value).natAbs = (x - b.value).natAbs → a ≠ b → a.word.val % 2 = 0) := by
  have cmp := (locate origin x.natAbs endCode).beats increasing b.code (Nat.le_of_lt b.code.isLt)
  rw [← (chosen h).2] at cmp
  have eb : distance x.natAbs (point b.code) ≤ (x - b.value).natAbs := by
    unfold distance Number.value
    split <;> omega
  have ea := round_error h
  refine ⟨by rw [ea]; exact Nat.le_trans cmp.1 eb, fun tie hne => ?_⟩
  have parity : a.word.val % 2 = a.code.val % 2 := by
    unfold Number.word
    dsimp only
    omega
  rw [parity]
  by_cases same : a.code.val = b.code.val
  · have opp : a.negative ≠ b.negative := by
      intro he
      apply hne
      cases a; cases b
      simp_all [Fin.ext_iff]
    have eq : a.value = -b.value := by
      simp only [Number.value, same]
      split <;> split <;> simp_all
    have cz : x ≠ 0 → b.value = 0 := by omega
    have hz : point a.code = 0 := by
      by_cases hx : x = 0
      · have best := (locate origin x.natAbs endCode).beats increasing 0 (Nat.zero_le _)
        rw [← (chosen h).2] at best
        simpa [Beats, distance, hx, origin] using best.1
      · have zeroB := cz hx
        unfold Number.value at zeroB
        rw [same]
        split at zeroB <;> omega
    have := increasing.self_le a.code
    omega
  · exact cmp.2 (Nat.le_antisymm cmp.1 (by omega)) same

/-- Half of the spacing that brackets the exact operand. -/
def radius (x : Int) : Nat :=
  let i := bisect point x.natAbs 0 endCode
  (point (i+1) - point i) / 2

theorem error_le (h : round? x = some a) : (x - a.value).natAbs ≤ radius x := by
  have hf : round? x ≠ none := by rw [h]; simp
  rw [Ne, overflow_iff] at hf
  have hg := increasing (show endCode - 1 < endCode by decide)
  obtain ⟨_, hi, hl, hu⟩ := bisect_spec (w := point) (x := x.natAbs)
    0 endCode (by rw [origin]; omega) (by omega) (by decide)
  have c := (locate origin x.natAbs endCode)
  have lo := (c.beats increasing _ (Nat.le_of_lt hi)).1
  have up := (c.beats increasing (bisect point x.natAbs 0 endCode + 1) hi).1
  rw [round_error h, (chosen h).2]
  unfold distance at lo up
  unfold radius distance
  dsimp only
  omega

theorem exact_value (a : Number) :
    ∃ b, round? a.value = some b ∧ b.value = a.value := by
  have low := increasing a.code.isLt
  have le := increasing.mono (show a.code.val ≤ endCode - 1 by omega)
  cases h : round? a.value with
  | none =>
    rw [overflow_iff] at h
    unfold Number.value at h
    split at h <;> omega
  | some b =>
    have := (rne h a).1
    exact ⟨b, rfl, by omega⟩

end MX.GGML.F32
