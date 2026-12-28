import Microscaling.Block

/-! Exact dot products, with products and error bounds measured in 2⁻²⁹⁸.
The matrix representation groups rows of A and columns of B into blocks of 32. -/
namespace MX.FP4

def dot (x y : Block Int) : Int :=
  ((List.finRange 32).map fun i => x i * y i).sum

private theorem sum_error {α : Type} (idx : List α) (f g : α → Int) (bound : α → Nat)
    (h : ∀ i, (f i - g i).natAbs ≤ bound i) :
    ((idx.map f).sum - (idx.map g).sum).natAbs ≤ (idx.map bound).sum := by
  induction idx with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show f i + (l.map f).sum - (g i + (l.map g).sum) =
        (f i - g i) + ((l.map f).sum - (l.map g).sum) by omega]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h i) ih)

/-- Expand the product difference using the original inputs and both
residuals. The cross term is necessary when both operands are rounded. -/
theorem product_error (x y a b : Int) (ea eb : Nat)
    (ha : (x - a).natAbs ≤ ea) (hb : (y - b).natAbs ≤ eb) :
    (x*y - a*b).natAbs ≤ x.natAbs * eb + y.natAbs * ea + ea * eb := by
  rw [show x*y - a*b = x*(y-b) + y*(x-a) - (x-a)*(y-b) by grind]
  refine Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add
    (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ?_)) ?_)
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hb
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ ha
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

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

abbrev Rows (m k : Nat) := Fin m → Fin k → Block Int
abbrev Strategy := Block Int → Bool

variable {m n k : Nat}

def quantize (strategy : Strategy) (A : Rows m k) : Rows m k :=
  fun i t => reconstruct (strategy (A i t)) (A i t)

def matmul (A : Rows m k) (Bcols : Rows n k) (i : Fin m) (j : Fin n) : Int :=
  ((List.finRange k).map fun t => dot (A i t) (Bcols j t)).sum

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
