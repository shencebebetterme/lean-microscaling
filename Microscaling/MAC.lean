import Microscaling.Common

/-! A signed fixed-width multiply-accumulate for arbitrary bounded
coefficients. Scale factors are applied after the integer reduction. -/
namespace MX.MAC

def limit (a b : Nat) := 32 * (a * b)
def width (a b : Nat) := (limit a b).log2 + 2

def intSum (l : List Lane) (x y : Block Int) : Int :=
  (l.map fun i => x i * y i).sum

theorem partial_bound {a b : Nat} (l : List Lane) (x y : Block Int)
    (hx : ∀ i, (x i).natAbs ≤ a) (hy : ∀ i, (y i).natAbs ≤ b) :
    (intSum l x y).natAbs ≤ l.length * (a * b) := by
  unfold intSum
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ ih
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hx i) (hy i)

def mac (w : Nat) (l : List Lane) (x y : Block Int) : BitVec w :=
  l.foldr (fun i acc => BitVec.ofInt w (x i) * BitVec.ofInt w (y i) + acc)
    (BitVec.ofInt w 0)

theorem mac_mod (w : Nat) (l : List Lane) (x y : Block Int) :
    mac w l x y = BitVec.ofInt w (intSum l x y) := by
  unfold mac intSum
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons, BitVec.ofInt_add, BitVec.ofInt_mul, ih]

/-- Repetitions are permitted, so this also covers each intermediate sum. -/
theorem mac_exact {a b : Nat} (w : Nat) (hw : width a b ≤ w) (l : List Lane) (hl : l.length ≤ 32)
    (x y : Block Int) (hx : ∀ i, (x i).natAbs ≤ a) (hy : ∀ i, (y i).natAbs ≤ b) :
    (mac w l x y).toInt = intSum l x y := by
  have hb : (intSum l x y).natAbs ≤ limit a b :=
    Nat.le_trans (partial_bound l x y hx hy) (Nat.mul_le_mul_right _ hl)
  unfold width at hw
  have hs : limit a b < 2 ^ (w-1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hi := Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hb hs)
  rw [Int.natCast_pow] at hi
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hi
  rw [mac_mod, BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]

/-- A positive sum attaining the limit witnesses failure at every smaller width. -/
theorem too_narrow {a b : Nat} (ha : 0 < a) (hb : 0 < b) (w : Nat) (hw : w < width a b)
    (l : List Lane) (x y : Block Int) (h : intSum l x y = (limit a b : Int)) :
    (mac w l x y).toInt ≠ intSum l x y := by
  have hn : limit a b ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.mul_pos ha hb))
  unfold width at hw
  have he := (Nat.le_log2 (k := w - 1) hn).mp (by omega)
  have hi := Int.ofNat_le.mpr he
  rw [Int.natCast_pow] at hi
  rw [show ((2 : Nat) : Int) = 2 from rfl] at hi
  rw [h]
  exact Int.ne_of_lt (Int.lt_of_lt_of_le BitVec.toInt_lt hi)

theorem sum_eq_dot (order : Order) (x y : Block Int) : intSum order.lanes x y = dot x y :=
  perm_sum (order.valid.map _)

theorem rescale (x y : Block Int) (sx sy : Int) :
    dot x y * (sx * sy) = dot (fun i => x i * sx) (fun i => y i * sy) := by
  unfold dot
  generalize List.finRange 32 = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Int.add_mul, ih]
    grind

end MX.MAC
