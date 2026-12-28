import Microscaling.FP.Accumulator
import Microscaling.INT8.Packed

/-! One checked interface for the five floating-point grids and the
two INT8 ranges. Left and right operands choose profiles independently. -/
namespace MX

inductive Profile where
  | fp (kind : FP.Kind)
  | int8 (range : IntRange)
  deriving DecidableEq, Repr

namespace Profile

def format : Profile → Format
  | .fp k => k.format
  | .int8 _ => .int8

abbrev Bytes (a : Profile) := Fin (4 * a.format.width) → Byte

def Packed : Profile → Type
  | .fp k => FP.Packed k
  | .int8 r => INT8.Packed r

def parse? : (a : Profile) → Byte → a.Bytes → Option a.Packed
  | .fp k => FP.parse? k
  | .int8 r => INT8.parse? r

def scale : (a : Profile) → a.Packed → Scale
  | .fp _ => FP.Packed.scale
  | .int8 _ => INT8.Packed.scale

def data : (a : Profile) → a.Packed → a.Bytes
  | .fp _ => FP.Packed.data
  | .int8 _ => INT8.Packed.data

theorem parse_roundtrip (a : Profile) (p : a.Packed) :
    a.parse? (a.scale p).castSucc (a.data p) = some p := by
  cases a with
  | fp k => exact FP.parse_roundtrip (k := k) p
  | int8 r => exact INT8.parse_roundtrip (r := r) p

def ints : (a : Profile) → a.Packed → Block Int
  | .fp _ => FP.Packed.ints
  | .int8 _ => INT8.Packed.ints

def values : (a : Profile) → a.Packed → Block Int
  | .fp _ => FP.Packed.values
  | .int8 _ => INT8.Packed.values

def step : Profile → Scale → Int
  | .fp k => FP.step k
  | .int8 _ => fun s => INT8.step s

theorem values_eq (a : Profile) (p : a.Packed) :
    a.values p = fun i => a.ints p i * a.step (a.scale p) := by
  cases a with
  | fp k =>
    funext i
    exact FP.value_integer ((p : FP.Packed k).get i) p.scale
  | int8 _ => rfl

def compress : (a : Profile) → Bool → Block Int → a.Packed
  | .fp k => FP.compress k
  | .int8 r => INT8.compress r

def reconstruct : Profile → Bool → Block Int → Block Int
  | .fp k => FP.reconstruct k
  | .int8 r => INT8.reconstruct r

def budget : Profile → Bool → Block Int → Nat
  | .fp k => FP.budget k
  | .int8 r => INT8.budget r

def loss : Profile → Bool → Block Int → Nat
  | .fp k => FP.loss k
  | .int8 r => INT8.loss r

def best : Profile → Block Int → Bool
  | .fp k => FP.best k
  | .int8 r => INT8.best r

theorem unpack_compress (a : Profile) (adj : Bool) (xs : Block Int) :
    a.values (a.compress adj xs) = a.reconstruct adj xs := by
  cases a with
  | fp k => exact funext (FP.unpack_compress k adj xs)
  | int8 r => exact INT8.unpack_compress r adj xs

theorem block_error (a : Profile) (adj : Bool) (xs : Block Int) (i : Lane) :
    (xs i - a.reconstruct adj xs i).natAbs ≤ a.budget adj xs := by
  cases a with
  | fp k => exact FP.block_error k adj xs i
  | int8 r => exact INT8.block_error r adj xs i

/-- The selected SSE is minimal among all checked payloads at
either candidate scale, including payloads produced by other encoders. -/
theorem best_optimal (a : Profile) (xs : Block Int) (adj : Bool) (p : a.Packed)
    (hs : a.scale p = a.scale (a.compress adj xs)) :
    a.loss (a.best xs) xs ≤
      ((List.finRange 32).map fun i => (xs i - a.values p i).natAbs ^ 2).sum := by
  cases a with
  | fp k =>
    change (p : FP.Packed k).scale = FP.choose k adj (peak xs) at hs
    simp only [values, FP.Packed.values, hs]
    exact FP.best_optimal k xs adj (p : FP.Packed k).get
  | int8 r =>
    change (p : INT8.Packed r).scale = INT8.choose adj (peak xs) at hs
    simp only [values, INT8.Packed.values, hs]
    exact INT8.best_optimal r xs adj (p : INT8.Packed r).get

/-- Each profile uses its own smallest positive element as coefficient unit. -/
def maxCoeff : Profile → Nat
  | .fp k => k.maxCoeff
  | .int8 r => INT8.capacity r

theorem coeff_pos (a : Profile) : 0 < a.maxCoeff := by
  cases a with
  | fp k => cases k <;> decide
  | int8 r => cases r <;> decide

theorem integer_bound (a : Profile) (p : a.Packed) (i : Lane) :
    (a.ints p i).natAbs ≤ a.maxCoeff := by
  cases a with
  | fp k => exact FP.integer_bound ((p : FP.Packed k).get i)
  | int8 r => exact ((p : INT8.Packed r).get i).bound

/-- The negative extreme realizes the largest magnitude in every profile,
including the asymmetric INT8 range. -/
def extreme : (a : Profile) → a.Packed
  | .fp k => FP.pack 127 fun _ => (⟨true, Fin.last k.last⟩ : FP.Finite k)
  | .int8 r => INT8.pack 127 fun _ => INT8.first r

theorem extreme_coeff (a : Profile) (i : Lane) :
    a.ints a.extreme i = -(a.maxCoeff : Int) := by
  cases a with
  | fp k =>
    simp only [ints, extreme, FP.Packed.ints, FP.get_pack]
    rfl
  | int8 r =>
    simp only [ints, extreme, INT8.Packed.ints, INT8.get_pack]
    rfl

end Profile
end MX
