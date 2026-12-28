import Microscaling.INT8.Optimal

/-! One two's-complement byte per lane, in lane order. The scale is
stored separately. A checked block cannot contain an unused byte. -/
namespace MX.INT8

@[ext] structure Packed (r : IntRange) where
  scale : Scale
  data : Block Byte
  valid : ∀ i, (read? r (data i)).isSome

variable {r : IntRange}

def Packed.get (p : Packed r) (i : Lane) : Coeff r :=
  (read? r (p.data i)).get (p.valid i)

theorem Packed.get_code (p : Packed r) (i : Lane) : (p.get i).code = p.data i :=
  code_read (Option.some_get (p.valid i)).symm

def parse? (r : IntRange) (s : Byte) (data : Block Byte) : Option (Packed r) :=
  match readScale s with
  | none => none
  | some scale =>
    if h : ∀ i, (read? r (data i)).isSome then some ⟨scale, data, h⟩ else none

theorem parse_iff (r : IntRange) (s : Byte) (data : Block Byte) :
    (parse? r s data).isSome ↔
      s.val < 255 ∧ ∀ i, ¬(r = .symmetric ∧ (data i).val = 128) := by
  cases r <;> by_cases h : s.val < 255 <;>
    simp [parse?, readScale, h, Option.isSome_iff_ne_none, Ne, reserved_iff]

def pack (s : Scale) (qs : Block (Coeff r)) : Packed r :=
  ⟨s, fun i => (qs i).code, by intro i; rw [read_code]; rfl⟩

theorem get_pack (s : Scale) (qs : Block (Coeff r)) (i : Lane) : (pack s qs).get i = qs i := by
  apply Option.get_of_eq_some
  exact read_code _

theorem repack (p : Packed r) : pack p.scale p.get = p :=
  Packed.ext rfl (funext p.get_code)

theorem parse_roundtrip (p : Packed r) : parse? r p.scale.castSucc p.data = some p := by
  simp only [parse?, readScale_encode, dite_eq_left p.valid]

def compress (r : IntRange) (adj : Bool) (xs : Block Int) : Packed r :=
  pack (choose adj (peak xs)) (rounded r adj xs)

theorem parse_encode (r : IntRange) (adj : Bool) (xs : Block Int) :
    parse? r (encode r adj xs).scale (encode r adj xs).lanes = some (compress r adj xs) :=
  parse_roundtrip (compress r adj xs)

def Packed.ints (p : Packed r) : Block Int := fun i => (p.get i).z
def Packed.values (p : Packed r) : Block Int := fun i => (p.get i).value p.scale

theorem unpack_compress (r : IntRange) (adj : Bool) (xs : Block Int) :
    (compress r adj xs).values = reconstruct r adj xs := by
  funext i
  simp only [Packed.values, compress, get_pack]
  rfl

/-- Decoding with the default exact-integer overflow policy agrees
with the arithmetic interpretation of every checked block. -/
theorem Packed.decode_get (p : Packed r) (i : Lane) :
    decode { intRange := r } (f := .int8) ⟨p.scale.castSucc, p.data⟩ i =
      .finite (p.values i) := by
  have h := decode_value p.scale p.get i
  rw [show (fun j => (p.get j).code) = p.data from funext p.get_code] at h
  exact h

end MX.INT8
