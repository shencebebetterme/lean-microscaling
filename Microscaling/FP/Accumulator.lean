import Microscaling.FP.Packed

/-! Exact fixed-point reduction with a signed bit-vector accumulator.
This is a property of the specific coefficient units in `Finite.integer`.
The final product with the shared scales is evaluated in unbounded Int. -/
namespace MX.FP

def Kind.maxCoeff (k : Kind) := k.magnitude k.last

/-- Largest absolute sum for a length-32 dot of integer coefficients. -/
def limit (a b : Kind) := 32 * (a.maxCoeff * b.maxCoeff)

/-- Magnitude bits plus one sign bit. -/
def width (a b : Kind) := (limit a b).log2 + 2

variable {a b : Kind}

theorem integer_bound {k : Kind} (q : Finite k) : q.integer.natAbs ≤ k.maxCoeff := by
  have h : ∀ i : Fin (k.last+1), k.magnitude i.val ≤ k.maxCoeff := by
    cases k <;> decide +kernel
  simp only [Finite.integer]
  split <;> simp [h]

def intSum (l : List Lane) (x : Packed a) (y : Packed b) : Int :=
  (l.map fun i => x.ints i * y.ints i).sum

theorem partial_bound (l : List Lane) (x : Packed a) (y : Packed b) :
    (intSum l x y).natAbs ≤ l.length * (a.maxCoeff * b.maxCoeff) := by
  unfold intSum
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ ih
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (integer_bound (x.get i)) (integer_bound (y.get i))

/-- Multiply and add directly at width w, allowing bit-vector wraparound. -/
def mac (w : Nat) (l : List Lane) (x : Packed a) (y : Packed b) : BitVec w :=
  l.foldr (fun i acc => BitVec.ofInt w (x.ints i) * BitVec.ofInt w (y.ints i) + acc)
    (BitVec.ofInt w 0)

theorem mac_mod (w : Nat) (l : List Lane) (x : Packed a) (y : Packed b) :
    mac w l x y = BitVec.ofInt w (intSum l x y) := by
  unfold mac intSum
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons, BitVec.ofInt_add, BitVec.ofInt_mul, ih]

/-- Every intermediate reduction is exact at sufficient width, for every
ordering, since even a list with repetitions of length ≤ 32 is safe. -/
theorem mac_exact (w : Nat) (hw : width a b ≤ w) (l : List Lane) (hl : l.length ≤ 32)
    (x : Packed a) (y : Packed b) : (mac w l x y).toInt = intSum l x y := by
  have hb : (intSum l x y).natAbs ≤ limit a b :=
    Nat.le_trans (partial_bound l x y) (Nat.mul_le_mul_right _ hl)
  unfold width at hw
  have hs : limit a b < 2 ^ (w-1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hi := Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hb hs)
  rw [Int.natCast_pow] at hi
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hi
  rw [mac_mod, BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]

/-- A realizable block attaining the positive endpoint. -/
def full (k : Kind) : Packed k := pack 127 fun _ => ⟨false, Fin.last k.last⟩

theorem full_limit (order : Order) (a b : Kind) :
    intSum order.lanes (full a) (full b) = (limit a b : Int) := by
  have len : order.lanes.length = 32 := order.valid.length_eq.trans List.length_finRange
  simp only [intSum, Packed.ints, full, get_pack, Finite.integer, Bool.false_eq_true,
    ite_false, Fin.val_last, List.map_const', List.sum_replicate_int, len, limit,
    Kind.maxCoeff, Int.natCast_mul]

theorem too_narrow (order : Order) (a b : Kind) (w : Nat) (hw : w < width a b) :
    (mac w order.lanes (full a) (full b)).toInt ≠ intSum order.lanes (full a) (full b) := by
  have pos (k : Kind) : 0 < k.maxCoeff := by cases k <;> decide
  have hn : limit a b ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.mul_pos (pos a) (pos b)))
  unfold width at hw
  have he := (Nat.le_log2 (k := w - 1) hn).mp (by omega)
  have hi := Int.ofNat_le.mpr he
  rw [Int.natCast_pow] at hi
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hi
  rw [full_limit]
  exact Int.ne_of_lt (Int.lt_of_lt_of_le BitVec.toInt_lt hi)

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
  simp only [intSum, kernel, accumulate, List.sum_eq_foldr]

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
