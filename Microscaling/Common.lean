import Microscaling.Format

/-! Format-independent input, scale limits and exact linear algebra.
All inputs are in 2⁻¹⁴⁹ ticks. Dots and their error bounds use squared ticks. -/
namespace MX

/-- Conversion input, with numeric zeros canonicalized to +0. -/
inductive Source where
  | finite (ticks : Int)
  | nan
  | inf (negative : Bool)
  deriving DecidableEq, Repr

def Source.special : Source → Bool
  | .finite _ => false
  | _ => true

def peak (xs : Block Int) : Nat :=
  (List.ofFn fun i => (xs i).natAbs).foldr max 0

theorem le_peak (xs : Block Int) (i : Lane) : (xs i).natAbs ≤ peak xs := by
  have aux : ∀ l : List Nat, (xs i).natAbs ∈ l → (xs i).natAbs ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons, List.foldr_cons]
      rintro (h | h)
      · exact h ▸ Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact aux _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem peak_le (xs : Block Int) (p : Nat) (h : ∀ i, (xs i).natAbs ≤ p) : peak xs ≤ p := by
  have aux (l : List Nat) (hl : ∀ x ∈ l, x ≤ p) : l.foldr max 0 ≤ p := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      apply Nat.max_le_of_le_of_le (hl _ (by simp))
      exact ih fun t ht => hl t (by simp [ht])
  apply aux
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem peak_attained (xs : Block Int) : ∃ i, (xs i).natAbs = peak xs := by
  by_cases hz : peak xs = 0
  · exact ⟨0, by have := le_peak xs 0; omega⟩
  apply Classical.byContradiction
  intro h
  have he (i : Lane) : (xs i).natAbs ≠ peak xs := fun hi => h ⟨i, hi⟩
  have := peak_le xs (peak xs - 1) (fun i => by have := he i; have := le_peak xs i; omega)
  omega

set_option exponentiation.threshold 512 in
/-- Bound the log of any finite binary32 magnitude measured in ticks. -/
theorem fits32 (p : Nat) (hp : p ≤ max32) : p.log2 ≤ 276 := by
  by_cases hz : p = 0
  · subst p; decide
  have hmax : max32 < 2^277 := by decide
  have hn : ¬277 ≤ p.log2 := by
    rw [Nat.le_log2 hz]
    omega
  omega

def dot (x y : Block Int) : Int :=
  ((List.finRange 32).map fun i => x i * y i).sum

theorem sum_error {α : Type} (idx : List α) (f g : α → Int) (bound : α → Nat)
    (h : ∀ i, (f i - g i).natAbs ≤ bound i) :
    ((idx.map f).sum - (idx.map g).sum).natAbs ≤ (idx.map bound).sum := by
  induction idx with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show f i + (l.map f).sum - (g i + (l.map g).sum) =
        (f i - g i) + ((l.map f).sum - (l.map g).sum) by omega]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h i) ih)

/-- Expand the product difference using the original inputs and both
residuals. The cross term is necessary when both operands are rounded. -/
theorem product_error (x y a b : Int) (ea eb : Nat)
    (ha : (x - a).natAbs ≤ ea) (hb : (y - b).natAbs ≤ eb) :
    (x*y - a*b).natAbs ≤ x.natAbs * eb + y.natAbs * ea + ea * eb := by
  rw [show x*y - a*b = x*(y-b) + y*(x-a) - (x-a)*(y-b) by grind]
  refine Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add
    (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ?_)) ?_)
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hb
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ ha
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

abbrev Rows (m k : Nat) := Fin m → Fin k → Block Int
abbrev Strategy := Block Int → Bool

variable {m n k : Nat}

def matmul (A : Rows m k) (Bcols : Rows n k) (i : Fin m) (j : Fin n) : Int :=
  ((List.finRange k).map fun t => dot (A i t) (Bcols j t)).sum

/-- An order must visit each lane exactly once. -/
structure Order where
  lanes : List Lane
  valid : lanes.Perm (List.finRange 32)

def forward : Order := ⟨List.finRange 32, .refl _⟩
def backward : Order := ⟨(List.finRange 32).reverse, List.reverse_perm _⟩

theorem perm_sum {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end MX
