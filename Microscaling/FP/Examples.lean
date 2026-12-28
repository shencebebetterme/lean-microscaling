import Microscaling.FP.Accumulator
import Microscaling.FP.Overflow

/-! Concrete witnesses for error bounds and fixed-point overflow. -/
namespace MX.FP.Examples

/-- The two adjusted/unadjusted bounds are sharp at scale 1. The last
midpoint below the top binade attains the adjusted budget. One tick below
the next power of two attains the largest possible unadjusted error. -/
theorem sharp (k : Kind) :
    let s : Scale := 127
    let low := ((k.top - k.lowerRadius) * factor s : Nat)
    let high := (2 * k.top * factor s - 1 : Nat)
    choose k true low = s ∧ choose k false high = s ∧
    ((low : Int) - (round k s low).value s).natAbs = uniformBudget k true s ∧
    ((high : Int) - (round k s high).value s).natAbs + 1 = uniformBudget k false s := by
  cases k <;> decide +kernel

theorem same_format_widths :
    width .e2m1 .e2m1 = 14 ∧ width .e2m3 .e2m3 = 18 ∧ width .e3m2 .e3m2 = 24 ∧
    width .e4m3 .e4m3 = 42 ∧ width .e5m2 .e5m2 = 70 := by decide

/-- Two copies of this ordinary binary32 input suffice to exhibit the sign flip. -/
def maxBlock : Block Int := fun _ => 57344 * 2^149

theorem maxBlock_best : best .e5m2 maxBlock = false := by decide +kernel

theorem maxBlock_packed : compress .e5m2 false maxBlock = full .e5m2 := by
  apply Packed.ext
  · decide +kernel
  · funext i
    revert i
    decide +kernel

/-- Same payload and scaling, with only the coefficient MAC width changed. -/
theorem e5m2_wrap :
    let p := compress .e5m2 (best .e5m2 maxBlock) maxBlock
    let squaredTickUnit : Int := (2 ^ 149)^2
    dot maxBlock maxBlock = 105226698752 * squaredTickUnit ∧
    fixedDot forward p p = dot maxBlock maxBlock ∧
    (mac 64 forward.lanes p p).toInt * (step .e5m2 p.scale)^2 =
      -2147483648 * squaredTickUnit := by
  simp only [maxBlock_best, maxBlock_packed]
  decide +kernel

/-- The two FP8 midpoints lie on opposite sides of the NONSAT decision. -/
theorem nonsat_edges :
    let u : Int := 2^149
    (Eight.e4m3.scalar .nonsat 127 (.finite (464*u))).val = 126 ∧
    (Eight.e4m3.scalar .nonsat 127 (.finite (464*u+1))).val = 127 ∧
    (Eight.e5m2.scalar .nonsat 127 (.finite (61440*u-1))).val = 123 ∧
    (Eight.e5m2.scalar .nonsat 127 (.finite (61440*u))).val = 124 ∧
    (Eight.e5m2.scalar .nonsat 127 (.finite (-(61440*u)))).val = 252 := by
  decide +kernel

end MX.FP.Examples
