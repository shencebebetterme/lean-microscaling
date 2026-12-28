import Std

/-! Binary search on an increasing nonnegative grid. Indices are consecutive
magnitude codes, so the parity of an index is its low significand bit. -/
namespace MX.FP.Search

def distance (x y : Nat) := x - y + (y - x)

def Increasing (w : Nat → Nat) := ∀ ⦃i j : Nat⦄, i < j → w i < w j

variable {w : Nat → Nat} {x n q : Nat}

theorem Increasing.mono (inc : Increasing w) {i j : Nat} (h : i ≤ j) : w i ≤ w j := by
  by_cases eq : i = j
  · rw [eq]; exact Nat.le_refl _
  exact Nat.le_of_lt (inc (Nat.lt_of_le_of_ne h eq))

theorem Increasing.self_le (inc : Increasing w) (i : Nat) : i ≤ w i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (inc (Nat.lt_succ_self i))

/-- Find the left endpoint of the interval bracketing x. -/
def bisect (w : Nat → Nat) (x lo hi : Nat) : Nat :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    if w mid ≤ x then bisect w x mid hi else bisect w x lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem bisect_spec (lo hi : Nat) (hl : w lo ≤ x) (hh : x < w hi) (hlt : lo < hi) :
    let i := bisect w x lo hi
    lo ≤ i ∧ i < hi ∧ w i ≤ x ∧ x < w (i+1) := by
  rw [bisect]
  split
  · dsimp only
    split
    · have h := bisect_spec ((lo + hi) / 2) hi (by assumption) hh (by omega)
      exact ⟨Nat.le_trans (by omega) h.1, h.2⟩
    · have h := bisect_spec lo ((lo + hi) / 2) hl (by omega) (by omega)
      exact ⟨h.1, Nat.lt_trans h.2.1 (by omega), h.2.2⟩
  · have he : lo + 1 = hi := by omega
    exact ⟨Nat.le_refl _, hlt, hl, he.symm ▸ hh⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- The endpoint n is included. Magnitudes beyond it saturate. -/
def nearest (w : Nat → Nat) (x n : Nat) : Nat :=
  if w n ≤ x then n
  else
    let i := bisect w x 0 n
    let a := x - w i
    let b := w (i+1) - x
    if a < b ∨ (a = b ∧ i % 2 = 0) then i else i+1

/-- Local certificate giving either saturation or the two adjacent codes. -/
inductive Location (w : Nat → Nat) (x n : Nat) : Nat → Prop
  | top (h : w n ≤ x) : Location w x n n
  | lower (i : Nat) (hi : i < n) (hl : w i ≤ x) (hu : x < w (i+1))
      (close : 2*x ≤ w i + w (i+1))
      (even : 2*x = w i + w (i+1) → i % 2 = 0) : Location w x n i
  | upper (i : Nat) (hi : i < n) (hl : w i ≤ x) (hu : x < w (i+1))
      (close : w i + w (i+1) ≤ 2*x)
      (even : 2*x = w i + w (i+1) → (i+1) % 2 = 0) : Location w x n (i+1)

theorem locate (zero : w 0 = 0) (x n : Nat) : Location w x n (nearest w x n) := by
  unfold nearest
  split
  · exact .top (by assumption)
  · have hn : 0 < n := by
      by_cases nz : n = 0
      · subst n; omega
      · omega
    obtain ⟨_, hi, hl, hu⟩ := bisect_spec (w := w) (x := x) 0 n (by omega) (by omega) hn
    dsimp only
    split
    · exact .lower _ hi hl hu (by omega) (by omega)
    · exact .upper _ hi hl hu (by omega) (by omega)

theorem Location.le (h : Location w x n q) : q ≤ n := by cases h <;> omega

/-- Compare the selected index to any competitor. -/
def Beats (w : Nat → Nat) (x q j : Nat) : Prop :=
  distance x (w q) ≤ distance x (w j) ∧
  (distance x (w q) = distance x (w j) → q ≠ j → q % 2 = 0)

theorem Location.beats {i : Nat} (h : Location w x n i) (inc : Increasing w) (j : Nat) (hj : j ≤ n) :
    Beats w x i j := by
  unfold Beats distance
  cases h with
  | top =>
    by_cases eq : j = n
    · subst j; omega
    have := inc (Nat.lt_of_le_of_ne hj eq)
    omega
  | lower i hi hl hu close even | upper i hi hl hu close even =>
    by_cases lt : j < i
    · have := inc lt; omega
    by_cases gt : i+1 < j
    · have := inc gt; omega
    rcases (show j = i ∨ j = i+1 by omega) with eq | eq <;> subst j <;> omega

/-- A distance tie between two different even indices would put another
representable value strictly closer, so nearest-even has a unique answer. -/
private theorem no_two (inc : Increasing w) {a b : Nat} (lt : a < b)
    (ha : Beats w x a b) (hb : Beats w x b a) (hm : Beats w x a (a+1)) : False := by
  unfold Beats distance at *
  have gt : a+1 < b := by omega
  have := inc gt
  have := inc (show a < a+1 by omega)
  omega

theorem unique (inc : Increasing w) {a b : Nat} (ha : a ≤ n) (hb : b ≤ n)
    (left : ∀ i, i ≤ n → Beats w x a i) (right : ∀ i, i ≤ n → Beats w x b i) : a = b := by
  by_cases lt : a < b
  · exact False.elim (no_two inc lt (left b hb) (right a ha) (left _ (by omega)))
  by_cases gt : b < a
  · exact False.elim (no_two inc gt (right a ha) (left b hb) (right _ (by omega)))
  omega

/-- Rounding with no upper limit on the exponent. This is a specification,
not a request to materialize a grid as large as the input in ticks. -/
def Unbounded (w : Nat → Nat) (x q : Nat) : Prop := ∀ j, Beats w x q j

theorem unbounded_exists (inc : Increasing w) (zero : w 0 = 0) (x : Nat) :
    ∃ q, Unbounded w x q := by
  have h := locate zero x x
  refine ⟨nearest w x x, fun j => ?_⟩
  by_cases hj : j ≤ x
  · exact h.beats inc j hj
  have chosen := h.beats inc x (Nat.le_refl _)
  have := inc.self_le x
  have := inc (show x < j by omega)
  unfold Beats distance at *
  omega

theorem Unbounded.clamp (h : Unbounded w x q) (inc : Increasing w) (zero : w 0 = 0) (n : Nat) :
    nearest w x n = min n q := by
  have hn := locate zero x n
  by_cases fit : q ≤ n
  · rw [Nat.min_eq_right fit]
    exact unique inc hn.le fit (hn.beats inc) (fun j _ => h j)
  · have gt := inc (show n < q by omega)
    have cmp := h n
    unfold Beats distance at cmp
    have large : w n ≤ x := by omega
    rw [Nat.min_eq_left (by omega), nearest, ite_eq_left large]

/-- Overflow happens past the last midpoint. At the midpoint itself it
occurs exactly when the last finite index is odd. -/
def pastMidpoint (w : Nat → Nat) (x n : Nat) : Prop :=
  w n + w (n+1) < 2*x ∨ (w n + w (n+1) = 2*x ∧ n % 2 = 1)

instance (w : Nat → Nat) (x n : Nat) : Decidable (pastMidpoint w x n) := by
  unfold pastMidpoint
  infer_instance

theorem Unbounded.overflow (h : Unbounded w x q) (inc : Increasing w) (n : Nat) :
    q > n ↔ pastMidpoint w x n := by
  have gap := inc (show n < n+1 by omega)
  unfold pastMidpoint
  by_cases low : q ≤ n
  · have cmp := h (n+1)
    unfold Beats distance at cmp
    by_cases eq : q = n
    · subst q; omega
    have := inc (Nat.lt_of_le_of_ne low eq)
    omega
  · have cmp := h n
    unfold Beats distance at cmp
    by_cases eq : q = n+1
    · subst q; omega
    have := inc (show n+1 < q by omega)
    omega

end MX.FP.Search
