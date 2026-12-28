import Microscaling.Packed

/-! Two ways implementation choices become observable. -/
namespace MX.Examples
open FP4

def one : Int := 2 ^ 149

/-- One outlier at 7.5, n values at 0.5, then zeros. -/
def outlier (n : Lane) : Block Int := fun i =>
  if i = 0 then 15 * (one / 2) else if i ≤ n then one / 2 else 0

def probe : Block Int := fun i => if i = 0 then one else 0

set_option maxHeartbeats 4000000 in
theorem switch_point : ∀ n : Lane, best (outlier n) = decide (n.val < 8) := by
  decide +kernel

/-- Minimizing reconstruction loss can give the less accurate dot. -/
theorem tradeoff :
    loss false (outlier 31) < loss true (outlier 31) ∧
    dot (outlier 31) probe = 15 * (one / 2) * one ∧
    kernel forward (· + ·) (compress false (outlier 31)) (compress false probe) = 6 * one * one ∧
    kernel forward (· + ·) (compress true (outlier 31)) (compress false probe) = 8 * one * one := by
  decide +kernel

/-- Saturate after each addition, in coefficient product units. -/
def sat8 (x y : Int) : Int := max (-128) (min 127 (x + y))

def lhs : Packed := pack 127 fun i => if i.val < 3 then 6 else 0
def rhs : Packed := pack 127 fun i => if i.val = 2 then 14 else 6

/-- Products 64,64,-64 in a right fold. Reversing the list makes the first
two positive terms meet before cancellation. Each product unit is 1/4. -/
theorem order_matters :
    kernel forward sat8 lhs rhs = 16 * one * one ∧
    kernel backward sat8 lhs rhs = 63 * (one / 2) * (one / 2) := by
  decide +kernel

end MX.Examples
