import Microscaling.Common
import Microscaling.FP.Rounding

/-! The two FP8 scalar overflow modes in OCP MX 1.1 §5.3.1, Table 3.
The block converter in §6.3 has a separate rule for nonfinite inputs. -/
namespace MX.FP

inductive Mode where
  | sat | nonsat
  deriving DecidableEq, Repr

/-- Restrict the FP8-specific interface to the two eight-bit formats. -/
inductive Eight where
  | e4m3 | e5m2
  deriving DecidableEq, Repr

namespace Eight

def kind : Eight → Kind
  | .e4m3 => .e4m3
  | .e5m2 => .e5m2

/-- Canonical positive quiet NaNs. -/
def nanCode : (e : Eight) → Code e.kind.format
  | .e4m3 => 127
  | .e5m2 => 126

def exceptional (e : Eight) (negative : Bool) : Code e.kind.format :=
  match e with
  | .e4m3 => 127
  | .e5m2 => if negative then 252 else 124

def maxCode (e : Eight) (negative : Bool) : Code e.kind.format :=
  (Finite.mk (k := e.kind) negative (Fin.last e.kind.last)).code

def overflowCode (e : Eight) (mode : Mode) (negative : Bool) : Code e.kind.format :=
  match mode with
  | .sat => e.maxCode negative
  | .nonsat => e.exceptional negative

def overflows (e : Eight) (s : Scale) (x : Int) : Bool :=
  decide (Search.pastMidpoint (weight e.kind s) x.natAbs e.kind.last)

/-- A scalar input is expressed in ticks before dividing by S. For standalone
FP8 conversion (no block scaling), set the scale byte to 127. -/
def scalar (e : Eight) (mode : Mode) (s : Scale) : Source → Code e.kind.format
  | .nan => e.nanCode
  | .inf neg => e.overflowCode mode neg
  | .finite x =>
    if mode = .nonsat ∧ e.overflows s x then e.exceptional (x < 0)
    else (round e.kind s x).code

theorem scalar_nan (e : Eight) (mode : Mode) (s : Scale) :
    element .full e.kind.format (e.scalar mode s .nan) = .nan := by
  cases e <;> rfl

theorem exceptional_value (e : Eight) (b : Bool) :
    element .full e.kind.format (e.exceptional b) =
      if e = .e4m3 then .nan else .inf b := by
  cases e <;> cases b <;> rfl

theorem scalar_infinity (e : Eight) (mode : Mode) (s : Scale) (b : Bool) :
    e.scalar mode s (.inf b) = e.overflowCode mode b := rfl

theorem sat_finite (e : Eight) (s : Scale) (x : Int) :
    e.scalar .sat s (.finite x) = (round e.kind s x).code := by simp [scalar]

theorem overflow_iff (e : Eight) (s : Scale) (x : Int) (i : Nat)
    (h : Search.Unbounded (weight e.kind s) x.natAbs i) :
    e.overflows s x = true ↔ i > e.kind.last := by
  simp only [overflows, decide_eq_true_eq, h.overflow (increasing e.kind s)]

/-- Rounding the unbounded grid first produces the same code as the
executable midpoint test, for both modes and every finite input. -/
theorem scalar_spec (e : Eight) (mode : Mode) (s : Scale) (x : Int) (i : Nat)
    (h : Search.Unbounded (weight e.kind s) x.natAbs i) :
    e.scalar mode s (.finite x) =
      if hi : i ≤ e.kind.last then
        (Finite.mk (k := e.kind) (decide (x < 0)) ⟨i, by omega⟩).code
      else e.overflowCode mode (x < 0) := by
  have hc := round_clamp e.kind s x i h
  have ho := e.overflow_iff s x i h
  simp only [scalar, ho]
  by_cases fit : i ≤ e.kind.last
  · rw [dite_eq_left fit, ite_eq_right (by omega)]
    rw [Nat.min_eq_right fit] at hc
    exact congrArg Finite.code (Finite.ext rfl (Fin.ext hc))
  · rw [dite_eq_right fit]
    rw [Nat.min_eq_left (by omega)] at hc
    cases mode
    · rw [ite_eq_right (by simp)]
      exact congrArg Finite.code (Finite.ext rfl (Fin.ext hc))
    · rw [ite_eq_left (by simp; omega)]
      rfl

/-- E4M3 payload 126 is even. The tie at 464 S stays finite. -/
theorem e4m3_threshold (s : Scale) (x : Int) :
    e4m3.overflows s x = true ↔ 464 * 65536 * factor s < x.natAbs := by
  rw [overflows, decide_eq_true_eq]
  unfold Search.pastMidpoint weight
  change 448 * 65536 * factor s + 480 * 65536 * factor s < 2*x.natAbs ∨
    (448 * 65536 * factor s + 480 * 65536 * factor s = 2*x.natAbs ∧ 126 % 2 = 1) ↔ _
  omega

/-- E5M2 payload 123 is odd. The tie at 61440 S rounds up. -/
theorem e5m2_threshold (s : Scale) (x : Int) :
    e5m2.overflows s x = true ↔ 61440 * 65536 * factor s ≤ x.natAbs := by
  rw [overflows, decide_eq_true_eq]
  unfold Search.pastMidpoint weight
  change 57344 * 65536 * factor s + 65536 * 65536 * factor s < 2*x.natAbs ∨
    (57344 * 65536 * factor s + 65536 * 65536 * factor s = 2*x.natAbs ∧ 123 % 2 = 1) ↔ _
  omega

end Eight
end MX.FP
