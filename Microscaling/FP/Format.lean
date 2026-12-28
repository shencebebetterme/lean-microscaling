import Microscaling.Format

/-! A common positive grid for all five floating-point element formats.
`units k i` uses 2⁻¹⁶ units. Its exponent field is deliberately unbounded
so that rounding before FP8 overflow can be specified on the same grid.
Only indices through `k.last` are finite, representable magnitudes. -/
namespace MX.FP

inductive Kind where
  | e2m1 | e2m3 | e3m2 | e4m3 | e5m2
  deriving DecidableEq, Repr

namespace Kind

def format : Kind → Format
  | .e2m1 => .e2m1
  | .e2m3 => .e2m3
  | .e3m2 => .e3m2
  | .e4m3 => .e4m3
  | .e5m2 => .e5m2

def mantissa : Kind → Nat
  | .e2m1 => 1
  | .e2m3 | .e4m3 => 3
  | .e3m2 | .e5m2 => 2

def bias : Kind → Nat
  | .e2m1 | .e2m3 => 1
  | .e3m2 => 3
  | .e4m3 => 7
  | .e5m2 => 15

/-- Largest unbiased exponent of a finite element. -/
def maxExp : Kind → Nat
  | .e2m1 | .e2m3 => 2
  | .e3m2 => 4
  | .e4m3 => 8
  | .e5m2 => 15

def signBit (k : Kind) := 2 ^ (k.format.width - 1)

/-- E4M3 excludes payload 127. E5M2 excludes payloads 124 through 127. -/
def last : Kind → Nat
  | .e2m1 => 7
  | .e2m3 | .e3m2 => 31
  | .e4m3 => 126
  | .e5m2 => 123

theorem last_lt_sign (k : Kind) : k.last < k.signBit := by cases k <;> decide

theorem width_eq (k : Kind) : 2 ^ k.format.width = 2 * k.signBit := by cases k <;> decide

theorem sign_even (k : Kind) : k.signBit % 2 = 0 := by cases k <;> decide

end Kind

/-- `r` is the number of mantissa patterns. The first r entries include
zero and the subnormal numbers. Crossing a binade doubles the spacing. -/
private def grid (r i : Nat) : Nat :=
  let e := i / r
  let m := i % r
  (if e = 0 then m else r + m) * 2 ^ (e - 1)

private theorem grid_strict {r i j : Nat} (hr : 0 < r) (h : i < j) :
    grid r i < grid r j := by
  unfold grid
  dsimp only
  have hm := Nat.mod_lt i hr
  have hn := Nat.mod_lt j hr
  have he : i / r ≤ j / r := Nat.div_le_div_right (Nat.le_of_lt h)
  by_cases same : i / r = j / r
  · have lo := Nat.div_add_mod i r
    have hi := Nat.div_add_mod j r
    rw [same] at lo ⊢
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
    split <;> omega
  · have hpos : j / r ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne he same))
    rw [ite_eq_right hpos]
    by_cases sub : i / r = 0
    · rw [ite_eq_left sub, sub]
      simp only [Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_of_lt_of_le (by omega : i % r < r + j % r)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    rw [ite_eq_right sub]
    calc
      _ < (r + r) * 2 ^ (i / r - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
      _ = r * 2 ^ (i / r) := by
        rw [show r + r = r * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2,
          ← Nat.pow_succ, show (i / r - 1).succ = i / r from Nat.sub_add_cancel (Nat.pos_of_ne_zero sub)]
      _ ≤ (r + j % r) * 2 ^ (j / r - 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Magnitude measured in multiples of the minimum subnormal. -/
def Kind.magnitude (k : Kind) (i : Nat) := grid (2 ^ k.mantissa) i

def Kind.quantum (k : Kind) := 2 ^ (17 - k.bias - k.mantissa)

def units (k : Kind) (i : Nat) := k.magnitude i * k.quantum

/-- Multiplier converting an element integer to scaled 2⁻¹⁴⁹ ticks. -/
def factor (s : Scale) : Nat := 2 ^ (s.val + 6)

def weight (k : Kind) (s : Scale) (i : Nat) := units k i * factor s

theorem factor_pos (s : Scale) : 0 < factor s := Nat.pow_pos (by decide)

theorem weight_zero (k : Kind) (s : Scale) : weight k s 0 = 0 := by
  have hz : units k 0 = 0 := by cases k <;> decide
  simp [weight, hz]

theorem weight_strict (k : Kind) (s : Scale) {i j : Nat} (h : i < j) :
    weight k s i < weight k s j :=
  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
    (grid_strict (Nat.pow_pos (by decide)) h) (Nat.pow_pos (by decide))) (factor_pos s)

/-- A finite sign and magnitude, including both zeros. -/
structure Finite (k : Kind) where
  neg : Bool
  idx : Fin (k.last + 1)
  deriving DecidableEq, Repr

variable {k : Kind}

@[ext] theorem Finite.ext {a b : Finite k} (hn : a.neg = b.neg) (hi : a.idx = b.idx) :
    a = b := by
  cases a; cases b; simp_all

def Finite.code (q : Finite k) : Code k.format :=
  ⟨(if q.neg then k.signBit else 0) + q.idx.val, by
    rw [k.width_eq]
    have := k.last_lt_sign
    split <;> omega⟩

def payload (k : Kind) (c : Code k.format) : Nat :=
  if c.val < k.signBit then c.val else c.val - k.signBit

def read? (k : Kind) (c : Code k.format) : Option (Finite k) :=
  if h : payload k c ≤ k.last then
    some ⟨decide (c.val ≥ k.signBit), ⟨payload k c, by omega⟩⟩
  else none

theorem read_code (q : Finite k) : read? k q.code = some q := by
  obtain ⟨neg, i⟩ := q
  have lt := k.last_lt_sign
  cases neg <;> simp [read?, payload, Finite.code, show i.val < k.signBit by omega,
    show i.val ≤ k.last by omega, show ¬i.val ≥ k.signBit by omega,
    show ¬k.signBit + i.val < k.signBit by omega]

theorem code_read {c : Code k.format} {q : Finite k} (h : read? k c = some q) :
    q.code = c := by
  unfold read? at h
  split at h
  · cases h
    apply Fin.ext
    simp only [Finite.code, payload, decide_eq_true_eq]
    split <;> split <;> omega
  · contradiction

theorem code_parity (q : Finite k) : q.code.val % 2 = q.idx.val % 2 := by
  have := k.sign_even
  simp only [Finite.code]
  split <;> omega

def Finite.coeff (q : Finite k) : Int :=
  let u : Int := units k q.idx.val
  if q.neg then -u else u

def Finite.value (q : Finite k) (s : Scale) : Int := q.coeff * factor s

theorem value_signed (q : Finite k) (s : Scale) :
    q.value s = if q.neg then -(weight k s q.idx.val : Int) else (weight k s q.idx.val : Int) := by
  simp only [Finite.value, Finite.coeff, weight, Int.natCast_mul]
  split <;> simp [Int.neg_mul]

def Finite.isNegZero (q : Finite k) := q.neg && q.idx.val == 0

/-- Kernel-checked agreement with the independent §5.3 bit-field decoder,
including the last finite payloads before the reserved FP8 patterns. -/
theorem element_code (r : IntRange) (q : Finite k) :
    element r k.format q.code = if q.isNegZero then .negZero else .finite q.coeff := by
  have all : ∀ b : Bool, ∀ i : Fin (k.last + 1),
      element .full k.format (Finite.code (k := k) ⟨b, i⟩) =
        if (Finite.mk (k := k) b i).isNegZero then .negZero
        else .finite (Finite.mk (k := k) b i).coeff := by
    cases k <;> decide +kernel
  cases k <;> exact all q.neg q.idx

theorem reserved_iff (k : Kind) (c : Code k.format) :
    read? k c = none ↔
      (element .full k.format c = .nan ∨ element .full k.format c = .inf false ∨
        element .full k.format c = .inf true) := by
  revert c
  cases k <;> decide +kernel

theorem decode_value (s : Scale) (qs : Block (Finite k)) (i : Lane) :
    decode {} (f := k.format) ⟨s.castSucc, fun j => (qs j).code⟩ i =
      if (qs i).isNegZero then .negZero else .finite ((qs i).value s) := by
  simp only [decode, readScale_encode, element_code]
  split
  · rfl
  · simp only [scaleValue, Finite.value, factor, Int.natCast_pow]
    split <;> rfl

end MX.FP
