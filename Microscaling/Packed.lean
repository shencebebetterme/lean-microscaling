import Microscaling.Matrix

/-! A local software layout, with even lanes in the low nibble. OCP MX
§5.1 leaves memory layout open. The kernel accumulates signed integer
coefficient products and applies both shared factors just once. -/
namespace MX.FP4

structure Packed where
  scale : Scale
  data : Fin 16 → Byte

def pair (lo hi : Nibble) : Byte := ⟨lo.val + 16 * hi.val, by omega⟩

def pack (s : Scale) (cs : Block Nibble) : Packed :=
  ⟨s, fun j => pair (cs ⟨2*j.val, by omega⟩) (cs ⟨2*j.val + 1, by omega⟩)⟩

def Packed.get (p : Packed) (i : Lane) : Nibble :=
  let b := p.data ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then ⟨b.val % 16, by omega⟩ else ⟨b.val / 16, by omega⟩

theorem get_pack (s : Scale) (cs : Block Nibble) (i : Lane) :
    (pack s cs).get i = cs i := by
  apply Fin.ext
  unfold Packed.get pack pair
  dsimp
  split
  · have he : (⟨2 * (i.val / 2), by omega⟩ : Lane) = i := by apply Fin.ext; dsimp; omega
    dsimp
    rw [he]
    omega
  · have ho : (⟨2 * (i.val / 2) + 1, by omega⟩ : Lane) = i := by apply Fin.ext; dsimp; omega
    dsimp
    rw [ho]
    omega

def compress (a : Bool) (x : Block Int) : Packed :=
  pack (choose a (peak x)) (encode a x).lanes

theorem unpack_compress (a : Bool) (x : Block Int) (i : Lane) :
    value (compress a x).scale ((compress a x).get i) = reconstruct a x i := by
  exact congrArg (value (choose a (peak x))) (get_pack _ (encode a x).lanes i)

/-- An order must visit each lane exactly once. -/
structure Order where
  lanes : List Lane
  valid : lanes.Perm (List.finRange 32)

def forward : Order := ⟨List.finRange 32, .refl _⟩
def backward : Order := ⟨(List.finRange 32).reverse, List.reverse_perm _⟩

def kernel (order : Order) (add : Int → Int → Int) (x y : Packed) : Int :=
  let products := order.lanes.map fun i => coeff (x.get i) * coeff (y.get i)
  (products.foldr add 0) * (step x.scale * step y.scale)

private theorem perm_sum {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem factor (x y : Packed) (l : List Lane) :
    (l.map fun i => coeff (x.get i) * coeff (y.get i)).sum * (step x.scale * step y.scale) =
    (l.map fun i => value x.scale (x.get i) * value y.scale (y.get i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Int.add_mul, ih]
    unfold value
    grind

/-- With exact accumulation every permutation computes the same dot.
The proof includes the layout and the single final rescaling. -/
theorem kernel_correct (order : Order) (a b : Bool) (x y : Block Int) :
    kernel order (· + ·) (compress a x) (compress b y) =
      dot (reconstruct a x) (reconstruct b y) := by
  simp only [kernel]
  rw [← List.sum_eq_foldr, perm_sum (order.valid.map _), factor]
  simp only [unpack_compress, dot]

theorem kernel_error (order : Order) (a b : Bool) (x y : Block Int)
    (hx : peak x ≤ max32) (hy : peak y ≤ max32) :
    (dot x y - kernel order (· + ·) (compress a x) (compress b y)).natAbs ≤
      dotBound a b x y := by
  rw [kernel_correct]
  exact dot_error a b x y hx hy

end MX.FP4
