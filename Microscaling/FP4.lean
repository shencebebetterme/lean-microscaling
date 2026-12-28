import Microscaling.Format

namespace MX.FP4

abbrev Nibble := Fin 16

/-- Half-units for the nonnegative E2M1 codes in bit order. -/
def mag (c : Fin 8) : Int :=
  match c.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 4 | 5 => 6 | 6 => 8 | _ => 12

def sign (neg : Bool) (c : Fin 8) : Nibble :=
  if neg then ⟨8 + c.val, by omega⟩ else ⟨c.val, by omega⟩

def coeff (c : Nibble) : Int :=
  let a := mag ⟨c.val % 8, by omega⟩
  if c.val < 8 then a else -a

theorem sign_coeff : ∀ (b : Bool) (m : Fin 8),
    coeff (sign b m) = if b then -mag m else mag m := by decide

theorem table_correct : ∀ c : Nibble, ∀ r : IntRange,
    element r .e2m1 c = (if c = 8 then .negZero else .finite (coeff c * 32768)) := by
  intro c r
  have h : ∀ d : Code .e2m1, element .full .e2m1 d =
      (if d = 8 then .negZero else .finite (coeff d * 32768)) := by decide
  exact h c

/-- Step in ticks at the bottom of the E2M1 grid, equal to S/2. -/
def step (s : Scale) : Int := 2 ^ (s.val + 21)

theorem step_pos (s : Scale) : 0 < step s := by
  exact Int.pow_pos (by decide)

def value (s : Scale) (c : Nibble) : Int := coeff c * step s

theorem decode_value (r : IntRange) (s : Scale) (cs : Block Nibble) (i : Lane) :
    decode { intRange := r } (f := .e2m1) ⟨s.castSucc, cs⟩ i =
      if cs i = 8 then .negZero else .finite (value s (cs i)) := by
  simp only [decode, readScale_encode, table_correct, value, step]
  split
  · rfl
  · simp only [scaleValue, show s.val + 21 = (s.val + 6) + 15 from rfl, Int.pow_add 2 (s.val + 6) 15]
    have h : (2 : Int)^15 = 32768 := by decide
    rw [h]
    split <;> congr 1 <;> grind

/-- Compare twice the input against sums of adjacent levels. The strict
inequality changes side at each midpoint so the even low bit wins. -/
def nearestMag (x u : Int) : Fin 8 :=
  if 2*x ≤ u then ⟨0, by decide⟩
  else if 2*x < 3*u then ⟨1, by decide⟩
  else if 2*x ≤ 5*u then ⟨2, by decide⟩
  else if 2*x < 7*u then ⟨3, by decide⟩
  else if 2*x ≤ 10*u then ⟨4, by decide⟩
  else if 2*x < 14*u then ⟨5, by decide⟩
  else if 2*x ≤ 20*u then ⟨6, by decide⟩
  else ⟨7, by decide⟩

def roundAt (u x : Int) : Nibble :=
  sign (x < 0) (nearestMag x.natAbs u)

def round (s : Scale) : Int → Nibble := roundAt (step s)

def error (x u : Int) (c : Nibble) : Nat := (x - coeff c * u).natAbs

set_option maxHeartbeats 3000000 in
theorem nearestMag_spec (x u : Int) (hx : 0 ≤ x) (hu : 0 < u) :
    ∀ c : Fin 8,
      (x - mag (nearestMag x u) * u).natAbs ≤ (x - mag c * u).natAbs ∧
      ((x - mag (nearestMag x u) * u).natAbs = (x - mag c * u).natAbs →
        (nearestMag x u).val ≠ c.val → (nearestMag x u).val % 2 = 0) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  unfold nearestMag
  repeat' split
  all_goals simp only [mag, Fin.val_succ, Nat.reduceAdd, Fin.val_zero]
  all_goals simp +decide only [implies_true, and_true] <;> omega

private theorem sign_error (x u : Int) :
    error x u (roundAt u x) =
      ((x.natAbs : Int) - mag (nearestMag x.natAbs u) * u).natAbs := by
  simp only [error, roundAt, sign_coeff, decide_eq_true_eq]
  split
  · rw [Int.neg_mul]
    omega
  · omega

/-- Compare against every signed code, including either zero.
A tie with another magnitude forces the low bit of the result to zero. -/
theorem rne (s : Scale) (x : Int) (c : Nibble) :
    (x - value s (round s x)).natAbs ≤ (x - value s c).natAbs ∧
    ((x - value s (round s x)).natAbs = (x - value s c).natAbs →
      (round s x).val % 8 ≠ c.val % 8 → (round s x).val % 2 = 0) := by
  let m : Fin 8 := ⟨c.val % 8, by omega⟩
  have hm : ∀ i : Fin 8, 0 ≤ mag i := by decide
  have hp := Int.mul_nonneg (hm m) (Int.le_of_lt (step_pos s))
  have h := nearestMag_spec x.natAbs (step s) (by omega) (step_pos s) m
  have hc : ((x.natAbs : Int) - mag m * step s).natAbs ≤ (x - value s c).natAbs := by
    change _ ≤ (x - (if c.val < 8 then mag m else -mag m) * step s).natAbs
    split
    · omega
    · rw [Int.neg_mul]
      omega
  have he : (x - value s (round s x)).natAbs =
      ((x.natAbs : Int) - mag (nearestMag x.natAbs (step s)) * step s).natAbs :=
    sign_error x (step s)
  rw [he]
  refine ⟨Nat.le_trans h.1 hc, ?_⟩
  intro ht hd
  have even := h.2 (Nat.le_antisymm h.1 (ht.symm ▸ hc))
  unfold round roundAt sign at hd ⊢
  dsimp [m] at even
  by_cases hn : x < 0 <;> simp [hn] at hd ⊢ <;> omega

theorem exact_value (s : Scale) (c : Nibble) :
    value s (round s (value s c)) = value s c := by
  have h := (rne s (value s c) c).1
  omega

/-- Numeric inputs have no sign at zero. Re-encoding a negative zero
therefore produces positive zero. All other codes survive bit for bit. -/
theorem roundtrip (s : Scale) (c : Nibble) :
    round s (value s c) = if c = 8 then 0 else c := by
  have unique : ∀ a b : Nibble, coeff a = coeff b → coeff b ≠ 0 → a = b := by
    decide +kernel
  have zeros : ∀ b : Nibble, coeff b = 0 → b = 0 ∨ b = 8 := by decide
  have hs := step_pos s
  by_cases h : coeff c = 0
  · have hv : value s c = 0 := by simp [value, h]
    have hz : round s 0 = 0 := by
      simp [round, roundAt, nearestMag, sign, Int.le_of_lt hs]
      <;> rfl
    rw [hv, hz]
    rcases zeros c h with h0 | h8
    · subst c; decide
    · subst c; decide
  · have hc : c ≠ 8 := by intro he; subst c; exact h rfl
    rw [ite_eq_right hc]
    exact unique _ _ (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hs) (exact_value s c)) h

/-- Below 4S the error is at most S/2. Up to 6S it is at most S.
The last interval also covers saturation up to 8S (exclusive). -/
theorem error_bounds (s : Scale) (x : Int) :
    let u := step s
    let e : Int := (x - value s (round s x)).natAbs
    ((x.natAbs : Int) ≤ 8*u → e ≤ u) ∧
    ((x.natAbs : Int) ≤ 12*u → e ≤ 2*u) ∧
    ((x.natAbs : Int) < 16*u → e < 4*u) := by
  have hp := step_pos s
  have he : (x - value s (round s x)).natAbs =
      ((x.natAbs : Int) - mag (nearestMag x.natAbs (step s)) * step s).natAbs :=
    sign_error x (step s)
  simp only [he, nearestMag]
  repeat' split
  all_goals simp only [mag] <;> omega

end MX.FP4
