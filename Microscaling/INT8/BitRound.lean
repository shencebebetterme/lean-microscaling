import Microscaling.INT8.Range

/-! A fixed-width guard and parity implementation of right-shift
rounding. No division is needed in the bit-vector operation. -/
namespace MX.INT8.BitRound

/-- For a shift by t+1, add t low one bits and the retained
least significant bit before shifting. -/
def shift (m : BitVec 32) (t : Nat) : BitVec 32 :=
  let parity := (m >>> (t+1)) &&& 1#32
  (m + BitVec.ofNat 32 (2^t - 1) + parity) >>> (t+1)

def biased (m h : Nat) : Nat :=
  (m + (h-1) + m / (2*h) % 2) / (2*h)

/-- The two additions cannot wrap for a binary32 significand and
a right shift of 1 through 24 places. -/
theorem shift_eq (m : BitVec 32) (hm : m.toNat < 2^24) (t : Nat) (ht : t ≤ 23) :
    (shift m t).toNat = biased m.toNat (2^t) := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have h₁ : 2^t - 1 < 2^32 := by omega
  have h₂ : m.toNat + (2^t - 1) < 2^32 := by omega
  have h₃ : m.toNat + (2^t - 1) + m.toNat / (2 * 2^t) % 2 < 2^32 := by omega
  simp only [shift, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_and, BitVec.toNat_one (by decide : 0 < 32), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
  rw [show 2^(t+1) = 2 * 2^t by rw [Nat.pow_succ, Nat.mul_comm],
    show ∀ x : Nat, x &&& 1 = x % 2 from fun x => Nat.and_two_pow_sub_one_eq_mod x 1,
    Nat.mod_eq_of_lt h₃]
  rfl

private theorem centered (m h : Nat) (hh : 0 < h) :
    let q := biased m h
    ((m : Int) - (q : Int) * ↑(2*h)).natAbs ≤ h ∧
    (((m : Int) - (q : Int) * ↑(2*h)).natAbs = h → (q : Int) % 2 = 0) := by
  let d := 2*h
  let n := m / d
  let a := m + (h-1) + n % 2
  let q := a / d
  have hd : 0 < d := by unfold d; omega
  have h₀ : n*d ≤ m := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have h₁ : m < (n+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m hd
  have h₂ : q*d ≤ a := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have h₃ : a < (q+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ a hd
  have ha : a = m + (h-1) + n % 2 := rfl
  have he : d = 2*h := rfl
  have hl : n ≤ q := Nat.div_le_div_right (show m ≤ a by omega)
  have hu : q < n + 2 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.add_mul] at h₁ ⊢
    omega
  change ((m : Int) - (q : Int) * d).natAbs ≤ h ∧
    (((m : Int) - (q : Int) * d).natAbs = h → (q : Int) % 2 = 0)
  rw [← Int.natCast_mul]
  rw [Nat.add_mul, Nat.one_mul] at h₁ h₃
  by_cases hn : q = n
  · rw [hn] at h₂ h₃ ⊢; omega
  · have hq : q = n+1 := by omega
    rw [hq, Nat.add_mul, Nat.one_mul] at h₂ ⊢
    omega

/-- Rescaling both numerator and denominator by a common power of
two preserves the centered residual and the parity of the quotient. -/
theorem shift_nearest (s : Scale) (m : BitVec 32) (hm : m.toNat < 2^24) (t a : Nat)
    (ht : t ≤ 23) (hs : t + a = s.val + 15) :
    nearest s ((m.toNat * 2^a : Nat) : Int) = (shift m t).toNat := by
  rw [shift_eq m hm t ht]
  let q := biased m.toNat (2^t)
  have hc := centered m.toNat (2^t) (Nat.pow_pos (by decide))
  have hd : half s = 2^t * 2^a := by rw [half, ← Nat.pow_add, hs]
  have hv :
      (((m.toNat * 2^a : Nat) : Int) - (q : Int) * step s).natAbs =
      ((m.toNat : Int) - (q : Int) * ↑(2*2^t : Nat)).natAbs * 2^a := by
    rw [step, hd, ← Nat.mul_assoc, Int.natCast_mul, Int.natCast_mul (2*2^t : Nat),
      ← Int.mul_assoc, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
  apply nearest_unique
  · rw [hv, hd]
    exact Nat.mul_le_mul_right _ hc.1
  · rw [hv, hd]
    exact fun h => hc.2 (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h)

end MX.INT8.BitRound
