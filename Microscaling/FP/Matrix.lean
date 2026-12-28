import Microscaling.FP.Block

/-! Exact products and sums of independently quantized blocks. The two
matrix operands may use different formats and adjustment strategies. -/
namespace MX.FP

def dotBound (a b : Kind) (u v : Bool) (x y : Block Int) : Nat :=
  let ex := budget a u x
  let ey := budget b v y
  ((List.finRange 32).map fun i =>
    (x i).natAbs * ey + (y i).natAbs * ex + ex * ey).sum

theorem dot_error (a b : Kind) (u v : Bool) (x y : Block Int) :
    (dot x y - dot (reconstruct a u x) (reconstruct b v y)).natAbs ≤ dotBound a b u v x y := by
  apply sum_error
  intro i
  exact product_error _ _ _ _ _ _ (block_error a u x i) (block_error b v y i)

variable {m n k : Nat}

def quantize (a : Kind) (strategy : Strategy) (A : Rows m k) : Rows m k :=
  fun i t => reconstruct a (strategy (A i t)) (A i t)

def entryBound (a b : Kind) (left right : Strategy) (A : Rows m k) (Bcols : Rows n k)
    (i : Fin m) (j : Fin n) : Nat :=
  ((List.finRange k).map fun t =>
    dotBound a b (left (A i t)) (right (Bcols j t)) (A i t) (Bcols j t)).sum

/-- The peak-aware bound includes any clipping at the largest scale. Thus
the theorem also covers ticks larger than the binary32 limit under the
default exact-product overflow policy. -/
theorem matmul_error (a b : Kind) (left right : Strategy) (A : Rows m k) (Bcols : Rows n k)
    (i : Fin m) (j : Fin n) :
    (matmul A Bcols i j - matmul (quantize a left A) (quantize b right Bcols) i j).natAbs ≤
      entryBound a b left right A Bcols i j := by
  apply sum_error
  exact fun t => dot_error a b _ _ (A i t) (Bcols j t)

end MX.FP
