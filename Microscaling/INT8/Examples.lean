import Microscaling.INT8.Binary32
import Microscaling.INT8.Optimize

/-! Kernel-checked witnesses for the two INT8 ranges. -/
namespace MX.INT8.Examples

/-- Physical inputs −511/256, 5/512, then thirty zeros. -/
def tailBlock : Block Int := fun i =>
  if i = 0 then -1022 * 2^140 else if i = 1 then 5 * 2^140 else 0

theorem tail_loss :
    let squaredUnit : Nat := (2^140)^2
    loss .full false tailBlock = 13 * squaredUnit ∧
    loss .symmetric false tailBlock = 45 * squaredUnit ∧
    loss .full true tailBlock = 29 * squaredUnit ∧
    loss .symmetric true tailBlock = 29 * squaredUnit := by
  decide +kernel

theorem tail_best :
    best .full tailBlock = false ∧ best .symmetric tailBlock = true := by
  decide +kernel

theorem tail_codes :
    let f := encode .full (best .full tailBlock) tailBlock
    let s := encode .symmetric (best .symmetric tailBlock) tailBlock
    f.scale.val = 127 ∧ (f.lanes 0).val = 128 ∧ (f.lanes 1).val = 1 ∧
    s.scale.val = 128 ∧ (s.lanes 0).val = 192 ∧ (s.lanes 1).val = 0 := by
  simp only [tail_best.1, tail_best.2]
  decide +kernel

theorem negative_midpoint :
    let x : Int := -255 * 2^142
    (round .full 127 x).code.val = 128 ∧ (round .symmetric 127 x).code.val = 129 ∧
    error .full 127 x = error .symmetric 127 x := by
  decide +kernel

/-- Both uniform budgets are attained with S = 1. The default
witness uses one tick below 2, on the positive clipping tail. -/
theorem sharp (r : IntRange) :
    let p : Nat := 2^150 - 1
    let q : Nat := 127 * 2^142
    choose false p = 127 ∧ choose true q = 127 ∧
    error r 127 p = uniformBudget false p ∧ error r 127 q = uniformBudget true q := by
  cases r <;> decide +kernel

/-- Physical inputs −1, 1/128, then thirty zeros. Scale 1/2
represents both exactly only when the −128 code is available. -/
def downBlock : Block Int := fun i =>
  if i = 0 then -(2^149) else if i = 1 then 2^142 else 0

theorem down_gain :
    best .full downBlock = false ∧ best .symmetric downBlock = false ∧
    optimalScale .full downBlock = 126 ∧ optimalScale .symmetric downBlock = 127 ∧
    lossAt .full 126 downBlock = 0 ∧
    lossAt .symmetric 127 downBlock = (2^142)^2 ∧
    loss .full false downBlock = (2^142)^2 := by
  decide +kernel

/-- Each of the three candidates can be selected, in either range. -/
theorem three_candidates (r : IntRange) :
    let down : Block Int := fun i => if i = 0 then 2^149 else 2^142
    let stay : Block Int := fun _ => 65 * 2^143
    let up : Block Int := fun _ => 511 * 2^141
    choose false (peak down) = 127 ∧ optimalScale r down = 126 ∧
    choose false (peak stay) = 127 ∧ optimalScale r stay = 127 ∧
    choose false (peak up) = 127 ∧ optimalScale r up = 128 := by
  cases r <;> decide +kernel

end MX.INT8.Examples
