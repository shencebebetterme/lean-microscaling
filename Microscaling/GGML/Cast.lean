import Microscaling.GGML.Block
import Microscaling.GGML.Float32

/-! Exact binary32 embeddings of the three inputs to the floating-point loop. -/

namespace MX.GGML
namespace F32

private theorem normal {m k : Nat} (lo : 2^23 ≤ m) (hi : m < 2^24) (hk : k ≤ 253) :
    ∃ c : Fin endCode, point c.val = m * 2^(k+3) := by
  let n := (k+1) * 2^23 + (m-2^23)
  have h : n < endCode := by unfold n endCode; omega
  refine ⟨⟨n, h⟩, ?_⟩
  have div : n / 2^23 = k+1 := by unfold n; omega
  have mod : n % 2^23 = m-2^23 := by unfold n; omega
  simp only [point, FP.grid, div, mod, Nat.succ_ne_zero, ite_false, Nat.add_sub_of_le lo,
    Nat.add_sub_cancel, Nat.pow_add, Nat.mul_assoc]

/-- Shift a short significand into the normal range, or stop once the
subnormal spacing has been reached. -/
private theorem magnitude (m k : Nat) (hm : m < 2^24) (hk : k ≤ 253) :
    ∃ c : Fin endCode, point c.val = m * 2^(k+3) := by
  induction k generalizing m with
  | zero =>
    by_cases h : 2^23 ≤ m
    · exact normal h hm hk
    · refine ⟨⟨m, by unfold endCode; omega⟩, ?_⟩
      simp only [point, FP.grid, Nat.div_eq_of_lt (show m < 2^23 by omega),
        Nat.mod_eq_of_lt (show m < 2^23 by omega), ite_true, Nat.zero_sub, Nat.pow_zero,
        Nat.mul_one]
  | succ k ih =>
    by_cases h : 2^23 ≤ m
    · exact normal h hm hk
    · obtain ⟨c, hc⟩ := ih (m*2) (by omega) (by omega)
      exact ⟨c, by rw [hc, Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_add]⟩

def Exact (x : Int) : Prop := ∃ z, round? x = some z ∧ z.value = x

theorem scaled_exact (m : Int) (k : Nat) (hm : m.natAbs < 2^24) (hk : k ≤ 253) :
    Exact (m * 2^(k+3)) := by
  obtain ⟨c, hc⟩ := magnitude m.natAbs k hm hk
  let z : Number := ⟨decide (m < 0), c⟩
  have eq : z.value = m * 2^(k+3) := by
    simp only [z, Number.value, hc, decide_eq_true_eq, Int.natCast_mul, Int.natCast_pow,
      Int.cast_ofNat_Int]
    split
    · rw [← Int.neg_mul, show -(m.natAbs : Int) = m by omega]
    · rw [show (m.natAbs : Int) = m by omega]
  rw [← eq]
  exact exact_value z

end F32

/-- The half-scale lookup, including its two subnormal patterns. -/
theorem scale_exact (e : Scale) : F32.Exact (2^(e.val+24)) := by
  by_cases small : e.val < 2
  · rw [show e.val + 24 = e.val + 21 + (0+3) by omega, Int.pow_add]
    apply F32.scaled_exact _ _ _ (by decide)
    have : e.val = 0 ∨ e.val = 1 := by omega
    rcases this with a | a <;> rw [a] <;> decide
  · rw [show e.val + 24 = 23 + ((e.val-2)+3) by omega, Int.pow_add]
    exact F32.scaled_exact _ _ (by decide) (by have := e.isLt; omega)

/-- A finite binary16 value is exactly representable before scale multiplication. -/
theorem delta_exact (d : Half) (hd : allowed d) : F32.Exact (halfValue d * 2^128) := by
  let e := d.val % 32768 / 1024
  let m := d.val % 32768 % 1024
  let a := if e = 0 then m else 1024 + m
  let signed : Int := if d.val < 32768 then a else -(a : Int)
  have hk : e - 1 + 125 ≤ 253 := by unfold e; unfold allowed at hd; omega
  have hm : signed.natAbs < 2^24 := by
    have : m < 1024 := by unfold m; omega
    unfold signed a
    split <;> split <;> omega
  have eq : halfValue d = signed * 2^(e-1) := by
    simp only [halfValue, FP.grid, signed, a, m, e, Int.natCast_mul, Int.natCast_pow,
      Int.cast_ofNat_Int]
    split <;> simp [Int.neg_mul]
  rw [eq, Int.mul_assoc, ← Int.pow_add, show e-1 + 128 = e-1 + 125 + 3 by omega]
  exact F32.scaled_exact _ _ hm hk

/-- No rounding is hidden inside conversion of the combined integer sum. -/
theorem sum_cast_exact (p : Pair) : F32.Exact (p.sum * 2^152) :=
  F32.scaled_exact p.sum 149 (by have := sum_bound p; omega) (by decide)

end MX.GGML
