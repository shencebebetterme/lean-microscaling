import Microscaling.GGML.Cast

/-!
# Exact midpoint tests for a binary32 accumulator stored as binary16

Use 2⁻²⁹⁸ units throughout so that a product of two MX operands fits exactly.
Checking an observed word needs only its two neighbouring boundaries.
The specification compares to *every* magnitude on the unbounded grid,
including the would-be next binade beyond the last finite word.
-/
namespace MX.Narrow
open FP.Search

structure Grid where
  stride : Nat
  positive : 0 < stride
  shift : Nat
  sign : Nat
  stop : Nat

def half : Grid := ⟨2^10, by decide, 274, 2^15, 0x7c00⟩
def single : Grid := ⟨2^23, by decide, 149, 2^31, 0x7f800000⟩

namespace Grid

def point (g : Grid) (i : Nat) := FP.grid g.stride i * 2^g.shift

theorem increasing (g : Grid) : Increasing g.point := fun _ _ h =>
  Nat.mul_lt_mul_of_pos_right (FP.grid_strict g.positive h) (Nat.pow_pos (by decide))

theorem zero (g : Grid) : g.point 0 = 0 := by simp [point, FP.grid]

def index (g : Grid) (w : Nat) := if w < g.sign then w else w - g.sign
def negative (g : Grid) (w : Nat) := decide (g.sign ≤ w)
def magnitude (g : Grid) (w : Nat) := g.point (g.index w)
def value (g : Grid) (w : Nat) : Int :=
  if g.negative w then -(g.magnitude w : Int) else g.magnitude w

def Finite (g : Grid) (w : Nat) : Prop := w < 2 * g.sign ∧ g.index w < g.stop

instance (g : Grid) (w : Nat) : Decidable (g.Finite w) := by
  unfold Finite
  infer_instance

/-- A signed zero may arrive at a cast even when the integer magnitude is zero. -/
def Rounded (g : Grid) (neg : Bool) (x w : Nat) : Prop :=
  g.Finite w ∧ g.negative w = neg ∧ Unbounded g.point x (g.index w)

/-- Executable test against adjacent grid points, including the overflow tie. -/
def passes (g : Grid) (neg : Bool) (x w : Nat) : Bool :=
  let i := g.index w
  decide (g.Finite w ∧ g.negative w = neg ∧
    (i = 0 ∨ pastMidpoint g.point x (i-1)) ∧ ¬pastMidpoint g.point x i)

theorem passes_iff (g : Grid) (neg : Bool) (x w : Nat) :
    g.passes neg x w = true ↔ g.Rounded neg x w := by
  simp only [passes, decide_eq_true_eq, Rounded]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨lo, hi⟩
    obtain ⟨q, hq⟩ := unbounded_exists g.increasing g.zero x
    rw [← hq.overflow g.increasing] at lo hi
    rwa [show g.index w = q by omega]
  · intro h
    rw [← h.overflow g.increasing, ← h.overflow g.increasing]
    omega

variable {g : Grid} {x : Nat} {w u : Nat} {neg : Bool}

/-- The next binade wins the upper tie for both binary16 and binary32.
A finite output cannot witness this rounding. -/
theorem no_finite (past : pastMidpoint g.point x (g.stop-1)) :
    ¬g.Rounded neg x w := by
  intro h
  have above := (h.2.2.overflow g.increasing _).mpr past
  have finite := h.1.2
  omega

theorem Rounded.unique (h : g.Rounded neg x w) (k : g.Rounded neg x u) : w = u := by
  have mag : g.index w = g.index u :=
    FP.Search.unique g.increasing (Nat.le_of_lt h.1.2) (Nat.le_of_lt k.1.2)
      (fun i _ => h.2.2 i) (fun i _ => k.2.2 i)
  have sign := h.2.1.trans k.2.1.symm
  simp only [negative, decide_eq_decide] at sign
  unfold index at mag
  split at mag <;> split at mag <;> omega

/-- A signed competitor may have either sign. Ties with a different
magnitude force an even low bit on the selected magnitude. -/
def Nearest (g : Grid) (t : Int) (w : Nat) : Prop :=
  ∀ u : Nat, g.Finite u →
    (t - g.value w).natAbs ≤ (t - g.value u).natAbs ∧
    ((t - g.value w).natAbs = (t - g.value u).natAbs →
      g.index w ≠ g.index u → g.index w % 2 = 0)

theorem Rounded.nearest {t : Int} (h : g.Rounded (decide (t < 0)) t.natAbs w) :
    g.Nearest t w := by
  intro b _
  have hb := h.2.2 (g.index b)
  have eq : (t - g.value w).natAbs = distance t.natAbs (g.point (g.index w)) := by
    simp only [value, h.2.1, decide_eq_true_eq, magnitude, distance]
    split <;> omega
  have le : distance t.natAbs (g.point (g.index b)) ≤ (t - g.value b).natAbs := by
    unfold distance value magnitude
    split <;> omega
  rw [eq]
  exact ⟨Nat.le_trans hb.1 le, fun ht => hb.2 (Nat.le_antisymm hb.1 (by omega))⟩

end Grid

end MX.Narrow
