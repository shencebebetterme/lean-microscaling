import Microscaling.Profile.Matrix
import Microscaling.INT8.FieldBlock

/-! From raw binary32 words through both byte layouts and the validated
fixed-width kernel to a dot or matrix entry, for every profile pair. -/
namespace MX.Profile

open MX.FP.Binary32 (Word inputs special)

def encode32 : (a : Profile) → Bool → Block Word → Encoded a.format
  | .fp k => FP.Binary32.encode k
  | .int8 r => INT8.Binary32.encodeBits r

def packBits : (a : Profile) → Block (Code a.format) → a.Bytes
  | .fp k => FP.packBits k
  | .int8 _ => id

/-- Serialize and parse the actual bytes emitted by the word encoder. -/
def checked (a : Profile) (adj : Bool) (ws : Block Word) : Option a.Packed :=
  let e := a.encode32 adj ws
  a.parse? e.scale (a.packBits e.lanes)

def packed32 : (a : Profile) → Bool → Block Word → a.Packed
  | .fp k => FP.Binary32.packed k
  | .int8 r => fun adj ws => INT8.compress r adj (inputs ws)

theorem parse_encoded (a : Profile) (adj : Bool) (ws : Block Word)
    (hf : ∀ i, special (ws i) = false) : a.checked adj ws = some (a.packed32 adj ws) := by
  cases a with
  | fp k => exact FP.Binary32.parse_encoded k adj ws hf
  | int8 r =>
    simp only [checked, encode32, INT8.Binary32.encodeBits_eq]
    exact INT8.Binary32.parse_encoded r adj ws hf

theorem parse_special (a : Profile) (adj : Bool) (ws : Block Word) (i : Lane) (hi : special (ws i)) :
    a.checked adj ws = none := by
  cases a with
  | fp k => exact FP.Binary32.parse_special k adj ws i hi
  | int8 r =>
    simp only [checked, encode32, INT8.Binary32.encodeBits_eq]
    exact INT8.Binary32.parse_special r adj ws i hi

theorem checked_iff (a : Profile) (adj : Bool) (ws : Block Word) :
    (a.checked adj ws).isSome ↔ ∀ i, special (ws i) = false := by
  constructor
  · intro h i
    cases hs : special (ws i) with
    | false => rfl
    | true => rw [parse_special a adj ws i hs] at h; contradiction
  · intro h
    rw [parse_encoded _ _ _ h]
    rfl

theorem checked_values (a : Profile) (adj : Bool) (ws : Block Word) (p : a.Packed)
    (h : a.checked adj ws = some p) : a.values p = a.reconstruct adj (inputs ws) := by
  have hf := (checked_iff a adj ws).mp (by rw [h]; rfl)
  rw [parse_encoded _ _ _ hf] at h
  rw [← Option.some.inj h]
  cases a with
  | fp k => exact FP.Binary32.packed_values k adj ws
  | int8 r => exact INT8.unpack_compress r adj (inputs ws)

theorem serialized_dot_error (order : Order) (a b : Profile) (u v : Bool) (x y : Block Word)
    (p : a.Packed) (q : b.Packed) (hx : a.checked u x = some p) (hy : b.checked v y = some q) :
    (dot (inputs x) (inputs y) - fixedDot order a b p q).natAbs ≤
      dotBound a b u v (inputs x) (inputs y) := by
  rw [fixed_values, checked_values _ _ _ _ hx, checked_values _ _ _ _ hy]
  exact dot_error _ _ _ _ _ _

abbrev WordRows (m k : Nat) := Fin m → Fin k → Block Word
abbrev PackedRows (a : Profile) (m k : Nat) := Fin m → Fin k → a.Packed

variable {m n k : Nat}

def inputRows (X : WordRows m k) : Rows m k := fun i t => inputs (X i t)

def ValidEncoding (a : Profile) (strategy : Strategy) (X : WordRows m k) (P : a.PackedRows m k) :=
  ∀ i t, a.checked (strategy (inputs (X i t))) (X i t) = some (P i t)

def serializedMatmul (order : Order) (a b : Profile)
    (P : a.PackedRows m k) (Q : b.PackedRows n k) (i : Fin m) (j : Fin n) : Int :=
  ((List.finRange k).map fun t => fixedDot order a b (P i t) (Q j t)).sum

theorem serialized_matmul_error (order : Order) (a b : Profile) (left right : Strategy)
    (X : WordRows m k) (Y : WordRows n k) (P : a.PackedRows m k) (Q : b.PackedRows n k)
    (hx : a.ValidEncoding left X P) (hy : b.ValidEncoding right Y Q) (i : Fin m) (j : Fin n) :
    (matmul (inputRows X) (inputRows Y) i j - serializedMatmul order a b P Q i j).natAbs ≤
      entryBound a b left right (inputRows X) (inputRows Y) i j := by
  apply sum_error
  intro t
  exact serialized_dot_error order a b _ _ (X i t) (Y j t) (P i t) (Q j t) (hx i t) (hy j t)

end MX.Profile
