import Microscaling.Profile.Block

/-! The minimum signed MAC width for any ordered pair of MX profiles.
The product of the two integer steps is applied once in unbounded Int. -/
namespace MX.Profile

def width (a b : Profile) := MAC.width a.maxCoeff b.maxCoeff

def mac (a b : Profile) (w : Nat) (l : List Lane) (x : a.Packed) (y : b.Packed) : BitVec w :=
  MAC.mac w l (a.ints x) (b.ints y)

theorem mac_exact (a b : Profile) (w : Nat) (hw : width a b ≤ w) (l : List Lane)
    (hl : l.length ≤ 32) (x : a.Packed) (y : b.Packed) :
    (mac a b w l x y).toInt = MAC.intSum l (a.ints x) (b.ints y) :=
  MAC.mac_exact w (a := a.maxCoeff) (b := b.maxCoeff) hw l hl _ _
    (a.integer_bound x) (b.integer_bound y)

/-- A pair of realizable blocks attains the positive limit, even if
the largest magnitude exists only on the negative side. -/
theorem extreme_limit (order : Order) (a b : Profile) :
    MAC.intSum order.lanes (a.ints a.extreme) (b.ints b.extreme) =
      (MAC.limit a.maxCoeff b.maxCoeff : Int) := by
  have len : order.lanes.length = 32 := order.valid.length_eq.trans List.length_finRange
  simp only [MAC.intSum, extreme_coeff, Int.neg_mul_neg, List.map_const',
    List.sum_replicate_int, len, MAC.limit, Int.natCast_mul]

theorem too_narrow (order : Order) (a b : Profile) (w : Nat) (hw : w < width a b) :
    (mac a b w order.lanes a.extreme b.extreme).toInt ≠
      MAC.intSum order.lanes (a.ints a.extreme) (b.ints b.extreme) :=
  MAC.too_narrow a.coeff_pos b.coeff_pos w hw _ _ _ (extreme_limit order a b)

theorem exact_iff (order : Order) (a b : Profile) (w : Nat) :
    (∀ (x : a.Packed) (y : b.Packed),
      (mac a b w order.lanes x y).toInt = dot (a.ints x) (b.ints y)) ↔ width a b ≤ w := by
  constructor
  · intro h
    by_cases hw : width a b ≤ w
    · exact hw
    have hn := too_narrow order a b w (by omega)
    rw [MAC.sum_eq_dot] at hn
    exact False.elim (hn (h _ _))
  · intro hw x y
    have hl := Nat.le_of_eq (order.valid.length_eq.trans List.length_finRange)
    rw [mac_exact _ _ _ hw _ hl, MAC.sum_eq_dot]

/-- An implementation can choose its own certified ordering and addition rule.
The equality below requires exact addition. -/
def kernel (order : Order) (add : Int → Int → Int) (a b : Profile)
    (x : a.Packed) (y : b.Packed) : Int :=
  FP.accumulate order add (a.ints x) (b.ints y) * (a.step (a.scale x) * b.step (b.scale y))

theorem kernel_values (order : Order) (a b : Profile) (x : a.Packed) (y : b.Packed) :
    kernel order (· + ·) a b x y = dot (a.values x) (b.values y) := by
  rw [kernel, FP.accumulate_exact, MAC.rescale, values_eq a x, values_eq b y]

def fixedDot (order : Order) (a b : Profile) (x : a.Packed) (y : b.Packed) : Int :=
  (mac a b (width a b) order.lanes x y).toInt * (a.step (a.scale x) * b.step (b.scale y))

theorem fixed_values (order : Order) (a b : Profile) (x : a.Packed) (y : b.Packed) :
    fixedDot order a b x y = dot (a.values x) (b.values y) := by
  rw [fixedDot, (exact_iff order a b _).mpr (Nat.le_refl _) x y, MAC.rescale,
    values_eq a x, values_eq b y]

theorem fixed_eq_kernel (order : Order) (a b : Profile) (x : a.Packed) (y : b.Packed) :
    fixedDot order a b x y = kernel order (· + ·) a b x y := by
  rw [fixed_values, kernel_values]

theorem fixed_correct (order : Order) (a b : Profile) (u v : Bool) (x y : Block Int) :
    fixedDot order a b (a.compress u x) (b.compress v y) =
      dot (a.reconstruct u x) (b.reconstruct v y) := by
  rw [fixed_values, unpack_compress, unpack_compress]

/-- The unified implementation preserves the original floating-point kernel. -/
theorem fixed_fp (order : Order) (a b : FP.Kind) (x : FP.Packed a) (y : FP.Packed b) :
    fixedDot order (.fp a) (.fp b) x y = FP.fixedDot order x y := rfl

theorem int8_widths :
    width (.int8 .full) (.int8 .full) = 21 ∧
    width (.int8 .full) (.int8 .symmetric) = 20 ∧
    width (.int8 .symmetric) (.int8 .full) = 20 ∧
    width (.int8 .symmetric) (.int8 .symmetric) = 20 := by decide

end MX.Profile
