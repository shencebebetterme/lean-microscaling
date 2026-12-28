import Microscaling.FP.Layout
import Microscaling.FP.Matrix

/-! A finite packed block and an exact mixed-format dot kernel. Only the
32 coefficients are multiplied in the reduction. The two scales and
subnormal units are applied once after accumulating. -/
namespace MX.FP

@[ext] structure Packed (k : Kind) where
  scale : Scale
  data : Bytes k
  valid : ∀ i, (read? k (unpackBits k data i)).isSome

variable {k a b : Kind}

def Packed.get (p : Packed k) (i : Lane) : Finite k :=
  (read? k (unpackBits k p.data i)).get (p.valid i)

theorem Packed.get_code (p : Packed k) (i : Lane) :
    (p.get i).code = unpackBits k p.data i :=
  code_read (Option.some_get (p.valid i)).symm

/-- Reject a NaN scale or any reserved scalar code before integer arithmetic. -/
def parse? (k : Kind) (s : Byte) (data : Bytes k) : Option (Packed k) :=
  match readScale s with
  | none => none
  | some scale =>
    if h : ∀ i, (read? k (unpackBits k data i)).isSome then some ⟨scale, data, h⟩
    else none

theorem parse_iff (k : Kind) (s : Byte) (data : Bytes k) :
    (parse? k s data).isSome ↔
      s.val < 255 ∧ ∀ i, read? k (unpackBits k data i) ≠ none := by
  by_cases h : s.val < 255 <;> simp [parse?, readScale, h, Option.isSome_iff_ne_none]

def pack (s : Scale) (qs : Block (Finite k)) : Packed k :=
  ⟨s, packBits k (fun i => (qs i).code), by
    intro i
    rw [unpack_pack, read_code]
    rfl⟩

theorem get_pack (s : Scale) (qs : Block (Finite k)) (i : Lane) : (pack s qs).get i = qs i := by
  apply Option.get_of_eq_some
  simp only [pack, unpack_pack, read_code]

theorem repack (p : Packed k) : pack p.scale p.get = p := by
  have hg : (fun i => (p.get i).code) = unpackBits k p.data := funext p.get_code
  have data : (pack p.scale p.get).data = p.data := by
    simp only [pack, hg, pack_unpack]
  exact Packed.ext rfl data

theorem parse_roundtrip (p : Packed k) : parse? k p.scale.castSucc p.data = some p := by
  simp only [parse?, readScale_encode, dite_eq_left p.valid]

def compress (k : Kind) (adj : Bool) (xs : Block Int) : Packed k :=
  pack (choose k adj (peak xs)) (rounded k adj xs)

theorem unpack_compress (k : Kind) (adj : Bool) (xs : Block Int) (i : Lane) :
    ((compress k adj xs).get i).value (compress k adj xs).scale = reconstruct k adj xs i := by
  unfold compress
  rw [get_pack]
  rfl

/-- Each fixed-point coefficient uses the smallest subnormal of its own
format as unit. This avoids carrying redundant trailing zeros. -/
def Finite.integer (q : Finite k) : Int :=
  if q.neg then -(k.magnitude q.idx.val : Int) else k.magnitude q.idx.val

def step (k : Kind) (s : Scale) : Int := (k.quantum : Int) * factor s

theorem value_integer (q : Finite k) (s : Scale) : q.value s = q.integer * step k s := by
  simp only [Finite.value, Finite.coeff, units, Int.natCast_mul, Finite.integer, step]
  split <;> simp [Int.neg_mul, Int.mul_assoc]

def Packed.ints (p : Packed k) : Block Int := fun i => (p.get i).integer
def Packed.values (p : Packed k) : Block Int := fun i => (p.get i).value p.scale

def accumulate (order : Order) (add : Int → Int → Int) (x y : Block Int) : Int :=
  (order.lanes.map fun i => x i * y i).foldr add 0

theorem accumulate_exact (order : Order) (x y : Block Int) :
    accumulate order (· + ·) x y = dot x y := by
  unfold accumulate dot
  rw [← List.sum_eq_foldr]
  exact perm_sum (order.valid.map _)

def kernel (order : Order) (add : Int → Int → Int) (x : Packed a) (y : Packed b) : Int :=
  accumulate order add x.ints y.ints * (step a x.scale * step b y.scale)

private theorem factor_dot (x : Packed a) (y : Packed b) (l : List Lane) :
    (l.map fun i => x.ints i * y.ints i).sum * (step a x.scale * step b y.scale) =
    (l.map fun i => x.values i * y.values i).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Int.add_mul, ih]
    simp only [Packed.ints, Packed.values, value_integer]
    grind

theorem kernel_values (order : Order) (x : Packed a) (y : Packed b) :
    kernel order (· + ·) x y = dot x.values y.values := by
  rw [kernel, accumulate_exact]
  exact factor_dot x y _

theorem kernel_correct (order : Order) (a b : Kind) (u v : Bool) (x y : Block Int) :
    kernel order (· + ·) (compress a u x) (compress b v y) =
      dot (reconstruct a u x) (reconstruct b v y) := by
  rw [kernel_values]
  unfold Packed.values
  simp only [unpack_compress]

theorem kernel_error (order : Order) (a b : Kind) (u v : Bool) (x y : Block Int) :
    (dot x y - kernel order (· + ·) (compress a u x) (compress b v y)).natAbs ≤
      dotBound a b u v x y := by
  rw [kernel_correct]
  exact dot_error a b u v x y

end MX.FP
