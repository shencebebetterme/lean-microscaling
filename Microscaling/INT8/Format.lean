import Microscaling.Common

/-! OCP MX 1.1 §5.3.4. A signed two's-complement byte has six
fractional bits. The symmetric profile leaves byte 0x80 unused.
The range is a type index so it cannot change while processing a block. -/
namespace MX.INT8

def capacity : IntRange → Nat
  | .full => 128
  | .symmetric => 127

def lower (r : IntRange) : Int := -(capacity r : Int)

theorem capacity_bounds (r : IntRange) : 127 ≤ capacity r ∧ capacity r ≤ 128 := by
  cases r <;> decide

theorem lower_bounds (r : IntRange) : -128 ≤ lower r ∧ lower r ≤ -127 := by
  cases r <;> decide

structure Coeff (r : IntRange) where
  z : Int
  lo : lower r ≤ z
  hi : z ≤ 127
  deriving DecidableEq, Repr

variable {r : IntRange}

@[ext] theorem Coeff.ext {a b : Coeff r} (h : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

def zero (r : IntRange) : Coeff r := ⟨0, by have := lower_bounds r; omega, by decide⟩
def first (r : IntRange) : Coeff r := ⟨lower r, Int.le_refl _, by have := lower_bounds r; omega⟩
def last (r : IntRange) : Coeff r := ⟨127, by have := lower_bounds r; omega, Int.le_refl _⟩

theorem Coeff.bound (q : Coeff r) : q.z.natAbs ≤ capacity r := by
  have := capacity_bounds r
  have h := q.lo
  unfold lower at h
  have := q.hi
  omega

def signed (c : Byte) : Int :=
  if c.val < 128 then c.val else (c.val : Int) - 256

def Coeff.code (q : Coeff r) : Byte :=
  ⟨(if q.z < 0 then q.z + 256 else q.z).toNat, by
    have := lower_bounds r
    have := q.lo
    have := q.hi
    split <;> omega⟩

theorem signed_code (q : Coeff r) : signed q.code = q.z := by
  have := lower_bounds r
  have := q.lo
  have := q.hi
  simp only [signed, Coeff.code]
  split <;> split <;> omega

theorem code_parity (q : Coeff r) : (q.code.val : Int) % 2 = q.z % 2 := by
  have h := signed_code q
  unfold signed at h
  split at h <;> omega

def read? (r : IntRange) (c : Byte) : Option (Coeff r) :=
  if h : lower r ≤ signed c then some ⟨signed c, h, by unfold signed; split <;> omega⟩
  else none

theorem read_code (q : Coeff r) : read? r q.code = some q := by
  have h : lower r ≤ signed q.code := (signed_code q).symm ▸ q.lo
  rw [read?, dite_eq_left h]
  exact congrArg some (Coeff.ext (signed_code q))

theorem code_read {c : Byte} {q : Coeff r} (h : read? r c = some q) : q.code = c := by
  unfold read? at h
  split at h
  · cases h
    apply Fin.ext
    simp only [Coeff.code, signed]
    split <;> split <;> omega
  · contradiction

theorem reserved_iff (r : IntRange) (c : Byte) :
    read? r c = none ↔ r = .symmetric ∧ c.val = 128 := by
  have h : read? r c = none ↔ ¬ lower r ≤ signed c := by
    unfold read?
    split <;> simp_all
  rw [h]
  cases r <;> simp [lower, capacity, signed] <;> split <;> omega

theorem element_code (q : Coeff r) :
    element r .int8 q.code = .finite (q.z * 1024) := by
  have h : ¬(r = .symmetric ∧ q.code.val = 128) := by
    rw [← reserved_iff, read_code]
    simp
  change (if r = .symmetric ∧ q.code.val = 128 then Value.unused
    else .finite (signed q.code * 1024)) = _
  rw [ite_eq_right h]
  exact congrArg (fun z => Value.finite (z * 1024)) (signed_code q)

/-- A half-step and a full step in 2⁻¹⁴⁹ ticks. The step is S/64. -/
def half (s : Scale) : Nat := 2 ^ (s.val + 15)
def step (s : Scale) : Nat := 2 * half s

theorem half_pos (s : Scale) : 0 < half s := Nat.pow_pos (by decide)
theorem step_pos (s : Scale) : 0 < step s := Nat.mul_pos (by decide) (half_pos s)

theorem step_pow (s : Scale) : step s = 2 ^ (s.val + 16) := by
  rw [step, half, Nat.mul_comm, ← Nat.pow_succ]

def Coeff.value (q : Coeff r) (s : Scale) : Int := q.z * step s

theorem step_units (s : Scale) : (step s : Int) = 1024 * 2 ^ (s.val + 6) := by
  rw [step_pow, show s.val + 16 = 10 + (s.val + 6) by omega, Nat.pow_add,
    Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
  rfl

theorem decode_value (s : Scale) (qs : Block (Coeff r)) (i : Lane) :
    decode { intRange := r } (f := .int8) ⟨s.castSucc, fun j => (qs j).code⟩ i =
      .finite ((qs i).value s) := by
  simp [decode, readScale_encode, element_code, scaleValue, Coeff.value, step_units, Int.mul_assoc]

end MX.INT8
