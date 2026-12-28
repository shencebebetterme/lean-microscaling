import Microscaling.Block

/-! Exact dot products, with products and error bounds measured in 2⁻²⁹⁸.
The matrix representation groups rows of A and columns of B into blocks of 32. -/
namespace MX.FP4

export MX (dot product_error Rows Strategy matmul)

def dotBound (a b : Bool) (x y : Block Int) : Nat :=
  let ea := budget a x
  let eb := budget b y
  ((List.finRange 32).map fun i =>
    (x i).natAbs * eb + (y i).natAbs * ea + ea * eb).sum

theorem dot_error (a b : Bool) (x y : Block Int) (hx : peak x ≤ max32) (hy : peak y ≤ max32) :
    (dot x y - dot (reconstruct a x) (reconstruct b y)).natAbs ≤ dotBound a b x y := by
  apply sum_error
  intro i
  exact product_error _ _ _ _ _ _ (block_error a x hx i) (block_error b y hy i)

variable {m n k : Nat}

def quantize (strategy : Strategy) (A : Rows m k) : Rows m k :=
  fun i t => reconstruct (strategy (A i t)) (A i t)

def entryBound (left right : Strategy) (A : Rows m k) (Bcols : Rows n k)
    (i : Fin m) (j : Fin n) : Nat :=
  ((List.finRange k).map fun t =>
    dotBound (left (A i t)) (right (Bcols j t)) (A i t) (Bcols j t)).sum

/-- Entrywise bound for (m × 32k) times (32k × n). Strategies may depend on
each block independently. No rounding of the products or sums is included. -/
theorem matmul_error (left right : Strategy) (A : Rows m k) (Bcols : Rows n k)
    (ha : ∀ i t, peak (A i t) ≤ max32) (hb : ∀ j t, peak (Bcols j t) ≤ max32)
    (i : Fin m) (j : Fin n) :
    (matmul A Bcols i j - matmul (quantize left A) (quantize right Bcols) i j).natAbs ≤
      entryBound left right A Bcols i j := by
  apply sum_error
  exact fun t => dot_error _ _ _ _ (ha i t) (hb j t)

end MX.FP4
