import Microscaling.FP.Packed
import Microscaling.MAC

/-! Exact fixed-point reduction with a signed bit-vector accumulator.
This is a property of the specific coefficient units in `Finite.integer`.
The final product with the shared scales is evaluated in unbounded Int. -/
namespace MX.FP

def Kind.maxCoeff (k : Kind) := k.magnitude k.last

/-- Largest absolute sum for a length-32 dot of integer coefficients. -/
def limit (a b : Kind) := MAC.limit a.maxCoeff b.maxCoeff

/-- Magnitude bits plus one sign bit. -/
def width (a b : Kind) := MAC.width a.maxCoeff b.maxCoeff

variable {a b : Kind}

theorem integer_bound {k : Kind} (q : Finite k) : q.integer.natAbs ≤ k.maxCoeff := by
  have h : ∀ i : Fin (k.last+1), k.magnitude i.val ≤ k.maxCoeff := by
    cases k <;> decide +kernel
  simp only [Finite.integer]
  split <;> simp [h]

def intSum (l : List Lane) (x : Packed a) (y : Packed b) : Int :=
  MAC.intSum l x.ints y.ints

theorem partial_bound (l : List Lane) (x : Packed a) (y : Packed b) :
    (intSum l x y).natAbs ≤ l.length * (a.maxCoeff * b.maxCoeff) :=
  MAC.partial_bound l x.ints y.ints (fun i => integer_bound (x.get i))
    (fun i => integer_bound (y.get i))

/-- Multiply and add directly at width w, allowing bit-vector wraparound. -/
def mac (w : Nat) (l : List Lane) (x : Packed a) (y : Packed b) : BitVec w :=
  MAC.mac w l x.ints y.ints

theorem mac_mod (w : Nat) (l : List Lane) (x : Packed a) (y : Packed b) :
    mac w l x y = BitVec.ofInt w (intSum l x y) :=
  MAC.mac_mod w l x.ints y.ints

/-- Every intermediate reduction is exact at sufficient width, for every
ordering, since even a list with repetitions of length ≤ 32 is safe. -/
theorem mac_exact (w : Nat) (hw : width a b ≤ w) (l : List Lane) (hl : l.length ≤ 32)
    (x : Packed a) (y : Packed b) : (mac w l x y).toInt = intSum l x y :=
  MAC.mac_exact w (a := a.maxCoeff) (b := b.maxCoeff) hw l hl x.ints y.ints
    (fun i => integer_bound (x.get i)) (fun i => integer_bound (y.get i))

/-- A realizable block attaining the positive endpoint. -/
def full (k : Kind) : Packed k := pack 127 fun _ => ⟨false, Fin.last k.last⟩

theorem full_limit (order : Order) (a b : Kind) :
    intSum order.lanes (full a) (full b) = (limit a b : Int) := by
  have len : order.lanes.length = 32 := order.valid.length_eq.trans List.length_finRange
  simp only [intSum, MAC.intSum, MAC.limit, Packed.ints, full, get_pack, Finite.integer, Bool.false_eq_true,
    ite_false, Fin.val_last, List.map_const', List.sum_replicate_int, len, limit,
    Kind.maxCoeff, Int.natCast_mul]

theorem too_narrow (order : Order) (a b : Kind) (w : Nat) (hw : w < width a b) :
    (mac w order.lanes (full a) (full b)).toInt ≠ intSum order.lanes (full a) (full b) := by
  have pos (k : Kind) : 0 < k.maxCoeff := by cases k <;> decide
  exact MAC.too_narrow (pos a) (pos b) w hw order.lanes (full a).ints (full b).ints
    (full_limit order a b)

theorem exact_iff (order : Order) (a b : Kind) (w : Nat) :
    (∀ (x : Packed a) (y : Packed b), (mac w order.lanes x y).toInt = intSum order.lanes x y) ↔
      width a b ≤ w := by
  constructor
  · intro h
    by_cases hw : width a b ≤ w
    · exact hw
    exact False.elim (too_narrow order a b w (by omega) (h _ _))
  · intro hw
    exact mac_exact w hw _ (Nat.le_of_eq (order.valid.length_eq.trans List.length_finRange))

def fixedDot (order : Order) (x : Packed a) (y : Packed b) : Int :=
  (mac (width a b) order.lanes x y).toInt * (step a x.scale * step b y.scale)

theorem fixed_eq_kernel (order : Order) (x : Packed a) (y : Packed b) :
    fixedDot order x y = kernel order (· + ·) x y := by
  rw [fixedDot, (exact_iff order a b _).mpr (Nat.le_refl _) x y]
  simp only [intSum, MAC.intSum, kernel, accumulate, List.sum_eq_foldr]

theorem fixed_error (order : Order) (a b : Kind) (u v : Bool) (x y : Block Int) :
    (dot x y - fixedDot order (compress a u x) (compress b v y)).natAbs ≤
      dotBound a b u v x y := by
  rw [fixed_eq_kernel]
  exact kernel_error order a b u v x y

variable {m n k : Nat}

/-- Compute each output entry through packed blocks and the proved-width MAC. -/
def packedMatmul (order : Order) (a b : Kind) (left right : Strategy) (A : Rows m k)
    (Bcols : Rows n k) (i : Fin m) (j : Fin n) : Int :=
  ((List.finRange k).map fun t =>
    fixedDot order (compress a (left (A i t)) (A i t))
      (compress b (right (Bcols j t)) (Bcols j t))).sum

theorem packedMatmul_correct (order : Order) (a b : Kind) (left right : Strategy)
    (A : Rows m k) (Bcols : Rows n k) (i : Fin m) (j : Fin n) :
    packedMatmul order a b left right A Bcols i j =
      matmul (quantize a left A) (quantize b right Bcols) i j := by
  simp only [packedMatmul, fixed_eq_kernel, kernel_correct, matmul, quantize]

theorem packedMatmul_error (order : Order) (a b : Kind) (left right : Strategy)
    (A : Rows m k) (Bcols : Rows n k) (i : Fin m) (j : Fin n) :
    (matmul A Bcols i j - packedMatmul order a b left right A Bcols i j).natAbs ≤
      entryBound a b left right A Bcols i j := by
  rw [packedMatmul_correct]
  exact matmul_error a b left right A Bcols i j

end MX.FP
