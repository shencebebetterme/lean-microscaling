import Microscaling.FP4

/-! Finite-input profile of OCP MX 1.1 §6.3. Inputs are signed ticks.
An all-zero vector gets scale 1. Excess scale exponents saturate at 127. -/
namespace MX.FP4
set_option exponentiation.threshold 512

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

/-- The biased scale exponent is floor(log₂ peakTicks) − 149 − 2 + adj + 127.
Natural subtraction implements the lower clamp. -/
def choose (adj : Bool) (p : Nat) : Scale :=
  if p = 0 then 127
  else ⟨min 254 (p.log2 + adj.toNat - 24), by omega⟩

theorem scale_formula (adj : Bool) (p : Nat) (hp : p ≠ 0) :
    (choose adj p).exponent =
      max (-127) (min 127 ((p.log2 : Int) - 149 - 2 + adj.toNat)) := by
  simp only [Scale.exponent, choose, ite_eq_right hp]
  omega

def encode (adj : Bool) (xs : Block Int) : Encoded .e2m1 :=
  let s := choose adj (peak xs)
  ⟨s.castSucc, fun i => round s (xs i)⟩

def reconstruct (adj : Bool) (xs : Block Int) : Block Int :=
  let s := choose adj (peak xs)
  fun i => value s (round s (xs i))

theorem reconstruct_correct (adj : Bool) (xs : Block Int) (i : Lane) :
    decode {} (encode adj xs) i =
      if (encode adj xs).lanes i = 8 then .negZero else .finite (reconstruct adj xs i) :=
  decode_value .full (choose adj (peak xs)) (fun j => round (choose adj (peak xs)) (xs j)) i

/-- Sufficient for either adjustment to fit the upper scale limit. -/
theorem fits32 (p : Nat) (hp : p ≤ max32) : p.log2 ≤ 276 := by
  by_cases hz : p = 0
  · subst p; decide
  have hmax : max32 < 2^277 := by decide
  have hn : ¬277 ≤ p.log2 := by
    rw [Nat.le_log2 hz]
    omega
  omega

/-- With adjustment, the peak is below 4S, avoiding saturation. With no
adjustment it is below 8S and may be above the largest E2M1 value 6S. -/
theorem peak_range (adj : Bool) (p : Nat) (hp : p.log2 + adj.toNat ≤ 278) :
    (p : Int) < (if adj then 8 else 16) * step (choose adj p) := by
  have he : p.log2 + 1 ≤ (choose adj p).val + 21 + (if adj then 3 else 4) := by
    unfold choose
    split
    · subst p; cases adj <;> decide
    · cases adj <;> simp at hp ⊢ <;> omega
  have h := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := p))
    (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [Nat.pow_add 2 ((choose adj p).val + 21), Nat.mul_comm] at h
  have hc : (p : Int) < ((2 ^ (if adj then 3 else 4) * 2 ^ ((choose adj p).val + 21) : Nat) : Int) :=
    by omega
  rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at hc
  cases adj <;> exact hc

/-- Worst-case absolute error in ticks for an entire finite input block. -/
def budget (adj : Bool) (xs : Block Int) : Nat :=
  (if adj then 1 else 4) * (step (choose adj (peak xs))).natAbs

theorem block_error (adj : Bool) (xs : Block Int) (hp : peak xs ≤ max32) (i : Lane) :
    (xs i - reconstruct adj xs i).natAbs ≤ budget adj xs := by
  have hf := fits32 _ hp
  have hl := le_peak xs i
  have hr := peak_range adj (peak xs) (by cases adj <;> simp <;> omega)
  have he := error_bounds (choose adj (peak xs)) (xs i)
  unfold reconstruct budget
  cases adj <;> simp only [ite_true, Bool.false_eq_true, ite_false] at * <;> omega

def loss (adj : Bool) (xs : Block Int) : Nat :=
  (List.ofFn fun i => (xs i - reconstruct adj xs i).natAbs ^ 2).sum

/-- Choose the smaller total squared error, preferring the default on ties. -/
def best (xs : Block Int) : Bool := decide (loss true xs < loss false xs)

theorem best_minimizes (xs : Block Int) (adj : Bool) : loss (best xs) xs ≤ loss adj xs := by
  unfold best
  by_cases h : loss true xs < loss false xs <;> cases adj <;> simp [h] <;> omega

/-- Conversion input, with numeric zeros canonicalized to +0. -/
inductive Source where
  | finite (ticks : Int)
  | nan
  | inf (negative : Bool)
  deriving DecidableEq, Repr

def Source.special : Source → Bool
  | .finite _ => false
  | _ => true

/-- §6.3 allows the implementation to choose all element bits under a NaN scale. -/
def convert (adj : Bool) (payload : Block Nibble) (xs : Block Source) : Encoded .e2m1 :=
  if (List.ofFn xs).any Source.special then ⟨255, payload⟩
  else encode adj (fun i => match xs i with | .finite x => x | _ => 0)

theorem convert_special (adj : Bool) (payload : Block Nibble) (xs : Block Source)
    (i : Lane) (hi : (xs i).special = true) (p : Policy) (j : Lane) :
    decode p (convert adj payload xs) j = .nan := by
  have h : (List.ofFn xs).any Source.special = true := List.any_eq_true.mpr
    ⟨xs i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  rw [convert, ite_eq_left h]
  rfl

theorem convert_finite (adj : Bool) (payload : Block Nibble) (xs : Block Int) :
    convert adj payload (fun i => .finite (xs i)) = encode adj xs := by
  have h : (List.ofFn (fun i => Source.finite (xs i))).any Source.special = false := by
    apply List.any_eq_false.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Source.special, Bool.false_eq_true, not_false_eq_true]
  rw [convert, h]
  rfl

end MX.FP4
