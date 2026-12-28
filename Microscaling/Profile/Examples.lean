import Microscaling.Profile.Binary32
import Microscaling.INT8.Examples

/-! The extra accumulator bit is required even on blocks produced by
the binary32 encoder with SSE-minimizing adjustment. -/
namespace MX.Profile.Examples

def full : Profile := .int8 .full

/-- Every lane is the exactly representable number −511/256. -/
def words : Block FP.Binary32.Word := fun _ => 0xbfff8000

theorem best_default : full.best (FP.Binary32.inputs words) = false := by decide +kernel

theorem encoded_extreme :
    full.checked (full.best (FP.Binary32.inputs words)) words = some full.extreme := by
  have hf : ∀ i, FP.Binary32.special (words i) = false := by
    intro i
    change FP.Binary32.special 0xbfff8000 = false
    decide +kernel
  rw [best_default, parse_encoded _ _ _ hf]
  apply congrArg some
  apply INT8.Packed.ext (r := .full)
  · decide +kernel
  · funext i
    change (INT8.rounded .full false (FP.Binary32.inputs words) i).code =
      (INT8.first .full).code
    change (INT8.round .full (INT8.choose false (peak (FP.Binary32.inputs words)))
      (FP.Binary32.ticks 0xbfff8000)).code = (INT8.first .full).code
    decide +kernel

theorem wrap (order : Order) :
    let x := full.extreme
    (mac full full 20 order.lanes x x).toInt = -524288 ∧
    (mac full full 21 order.lanes x x).toInt = 524288 ∧
    fixedDot order full full x x = 128 * (2^149)^2 := by
  have h (w : Nat) : mac full full w order.lanes full.extreme full.extreme =
      BitVec.ofInt w 524288 := by
    rw [mac, MAC.mac_mod, extreme_limit]
    rfl
  dsimp only
  rw [fixedDot, h, h, h]
  decide +kernel

/-- Probing the second lane distinguishes the optimized reconstructions. -/
theorem tail_probe :
    let x := INT8.Examples.tailBlock
    let y : Block Int := fun i => if i = 1 then 2^149 else 0
    let sym := Profile.int8 .symmetric
    fixedDot forward full (.fp .e2m1)
        (full.compress (full.best x) x) (compress (.fp .e2m1) false y) = 2^292 ∧
    fixedDot forward sym (.fp .e2m1)
        (sym.compress (sym.best x) x) (compress (.fp .e2m1) false y) = 0 := by
  simp only [fixed_correct]
  decide +kernel

end MX.Profile.Examples
