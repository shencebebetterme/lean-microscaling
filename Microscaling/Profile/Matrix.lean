import Microscaling.Profile.Accumulator

/-! Independent operand profiles and blockwise adjustment strategies.
All entrywise bounds are in squared ticks, including any clipping. -/
namespace MX.Profile

def dotBound (a b : Profile) (u v : Bool) (x y : Block Int) : Nat :=
  let ex := a.budget u x
  let ey := b.budget v y
  ((List.finRange 32).map fun i =>
    (x i).natAbs * ey + (y i).natAbs * ex + ex * ey).sum

theorem dot_error (a b : Profile) (u v : Bool) (x y : Block Int) :
    (dot x y - dot (a.reconstruct u x) (b.reconstruct v y)).natAbs ≤ dotBound a b u v x y := by
  apply sum_error
  intro i
  exact product_error _ _ _ _ _ _ (a.block_error u x i) (b.block_error v y i)

theorem fixed_error (order : Order) (a b : Profile) (u v : Bool) (x y : Block Int) :
    (dot x y - fixedDot order a b (a.compress u x) (b.compress v y)).natAbs ≤
      dotBound a b u v x y := by
  rw [fixed_correct]
  exact dot_error a b u v x y

variable {m n k : Nat}

def quantize (a : Profile) (strategy : Strategy) (A : Rows m k) : Rows m k :=
  fun i t => a.reconstruct (strategy (A i t)) (A i t)

def entryBound (a b : Profile) (left right : Strategy) (A : Rows m k) (Bcols : Rows n k)
    (i : Fin m) (j : Fin n) : Nat :=
  ((List.finRange k).map fun t =>
    dotBound a b (left (A i t)) (right (Bcols j t)) (A i t) (Bcols j t)).sum

theorem matmul_error (a b : Profile) (left right : Strategy) (A : Rows m k) (Bcols : Rows n k)
    (i : Fin m) (j : Fin n) :
    (matmul A Bcols i j - matmul (a.quantize left A) (b.quantize right Bcols) i j).natAbs ≤
      entryBound a b left right A Bcols i j := by
  apply sum_error
  exact fun t => dot_error a b _ _ (A i t) (Bcols j t)

def packedMatmul (order : Order) (a b : Profile) (left right : Strategy) (A : Rows m k)
    (Bcols : Rows n k) (i : Fin m) (j : Fin n) : Int :=
  ((List.finRange k).map fun t =>
    fixedDot order a b (a.compress (left (A i t)) (A i t))
      (b.compress (right (Bcols j t)) (Bcols j t))).sum

theorem packedMatmul_correct (order : Order) (a b : Profile) (left right : Strategy)
    (A : Rows m k) (Bcols : Rows n k) (i : Fin m) (j : Fin n) :
    packedMatmul order a b left right A Bcols i j =
      matmul (a.quantize left A) (b.quantize right Bcols) i j := by
  simp only [packedMatmul, fixed_correct, matmul, quantize]

theorem packedMatmul_error (order : Order) (a b : Profile) (left right : Strategy)
    (A : Rows m k) (Bcols : Rows n k) (i : Fin m) (j : Fin n) :
    (matmul A Bcols i j - packedMatmul order a b left right A Bcols i j).natAbs ≤
      entryBound a b left right A Bcols i j := by
  rw [packedMatmul_correct]
  exact matmul_error a b left right A Bcols i j

end MX.Profile
