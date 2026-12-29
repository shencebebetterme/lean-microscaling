import Microscaling.Narrow.Every

/-!
# Negating a dot preserves the midpoint criterion

Toggle the sign of each left-hand lane, maintain canonical +0 for exact
zero block dots, and toggle all three final signs. The exact total must be
nonzero. A final negative underflow therefore retains its negative-zero bit.
-/
namespace MX.Narrow

private def flip (sign w : Nat) := if w < sign then w+sign else w-sign

private theorem flip_lt {s w : Nat} (h : w < 2*s) : flip s w < 2*s := by
  unfold flip
  split <;> omega

def Operand.negated (x : Operand) : Operand :=
  ⟨x.scale, x.codes.map (flip 8), x.valid.1, by simp [x.valid.2.1], by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact flip_lt (s := 8) (x.valid.2.2 _ hk)⟩

theorem Operand.negated_value (x : Operand) (i : Lane) : x.negated.value i = -x.value i := by
  have all : ∀ c : FP4.Nibble,
      FP4.coeff ⟨flip 8 c.val, flip_lt (s := 8) c.isLt⟩ = -FP4.coeff c := by decide
  have lane : x.negated.lane i =
      (⟨flip 8 (x.lane i).val, flip_lt (s := 8) (x.lane i).isLt⟩ : FP4.Nibble) := by
    apply Fin.ext
    simp [negated, Operand.lane]
  rw [value, value, FP4.value, FP4.value, lane, all, Int.neg_mul]
  rfl

private theorem sum_neg {α : Type} (xs : List α) (f : α → Int) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

namespace Grid
def negated (g : Grid) := flip g.sign

variable {g : Grid} {w x : Nat} {neg : Bool}

theorem Finite.flip_index (h : g.Finite w) : g.index (g.negated w) = g.index w := by
  have := h.1
  unfold index negated flip
  split <;> split <;> omega

theorem Finite.flip_sign (h : g.Finite w) : g.negative (g.negated w) = !g.negative w := by
  have := h.1
  apply Bool.eq_iff_iff.mpr
  simp [negative, negated, flip]
  split <;> rw [decide_eq_true_eq] <;> omega

theorem Finite.negated (h : g.Finite w) : g.Finite (g.negated w) :=
  ⟨flip_lt h.1, by rw [h.flip_index]; exact h.2⟩

theorem Finite.flip_value (h : g.Finite w) : g.value (g.negated w) = -g.value w := by
  simp only [value, magnitude, h.flip_index, h.flip_sign]
  cases g.negative w <;> simp

theorem Rounded.negated (h : g.Rounded neg x w) : g.Rounded (!neg) x (g.negated w) :=
  ⟨h.1.negated, by rw [h.1.flip_sign, h.2.1], by rw [h.1.flip_index]; exact h.2.2⟩

end Grid

private theorem sign {n : Int} (nz : n ≠ 0) : decide (-n < 0) = !decide (n < 0) := by
  apply Bool.eq_iff_iff.mpr
  simp
  omega

def Term.negated (b : Term) : Term :=
  { b with left := b.left.negated, word := if b.ideal = 0 then b.word else single.negated b.word }

theorem Term.negated_ideal (b : Term) : b.negated.ideal = -b.ideal := by
  simp only [ideal, negated, dot, Operand.negated_value, Int.neg_mul]
  exact sum_neg _ _

theorem Term.Exact.negated {b : Term} (h : b.Exact) : b.negated.Exact := by
  unfold Term.Exact
  rw [b.negated_ideal]
  by_cases z : b.ideal = 0
  · simpa only [Term.Exact, Term.negated, z, Int.neg_zero, ite_true] using h
  · simp only [Term.negated, ite_eq_right z, sign z, h.1.flip_sign, h.1.flip_value, h.2.1, h.2.2]
    exact ⟨h.1.negated, trivial, trivial⟩

def Record.negated (r : Record) : Record :=
  ⟨r.blocks.map Term.negated, single.negated r.accumulator, half.negated r.output,
    half.negated r.comparison⟩

theorem Record.negated_ideal (r : Record) : r.negated.ideal = -r.ideal := by
  simp only [ideal, negated, List.map_map, Function.comp_def, Term.negated_ideal]
  exact sum_neg _ _

variable {r : Record}

theorem Record.Stages.negated (s : r.Stages) (nz : r.ideal ≠ 0) : r.negated.Stages := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Record.negated, s.nonempty]
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (s.exact a ha).negated
  · rw [r.negated_ideal, Int.natAbs_neg, sign nz]
    exact s.first.negated
  · simp only [Record.negated, Grid.magnitude, s.first.1.flip_index, s.first.1.flip_sign]
    exact s.second.negated
  · rw [r.negated_ideal, Int.natAbs_neg, sign nz]
    exact s.reference.negated

theorem Record.Stages.negated_iff (s : r.Stages) (nz : r.ideal ≠ 0) :
    r.negated.verdict = .doubleRounding ↔ r.verdict = .doubleRounding := by
  rw [(s.negated nz).trap_iff, s.trap_iff, r.negated_ideal, Int.natAbs_neg]
  simp only [Record.negated, Grid.magnitude, s.first.1.flip_index]

namespace Construct

/-- Both signs occur at every finite adjacent magnitude pair. At i = 0
the negative case stores the negative-zero bit pattern. -/
theorem every_signed_boundary {i : Nat} (hi : i+1 < half.stop) (neg : Bool) :
    ∃ r : Record, r.blocks.length = 2 ∧
      r.ideal = (if neg then -(perturbed i : Int) else (perturbed i : Int)) ∧
      single.magnitude r.accumulator = center i ∧
      r.output = evenWord i + neg.toNat * 0x8000 ∧
      r.comparison = oddWord i + neg.toNat * 0x8000 ∧ r.DoubleError := by
  obtain ⟨rec, size, input, mid, out, ref, bad⟩ := every_boundary hi
  have failure := Record.double_error bad
  cases neg
  · exact ⟨rec, size, input, mid, out, ref, failure⟩
  · have pos : 0 < epsilon i := Nat.pow_pos (by decide)
    have gap := (separated i).1
    have nz : rec.ideal ≠ 0 := by rw [input]; unfold perturbed; split <;> omega
    have finite : i+1 < half.sign := Nat.lt_of_lt_of_le hi (by decide)
    have low : evenWord i < half.sign := by unfold evenWord; split <;> omega
    have high : oddWord i < half.sign := by unfold oddWord; split <;> omega
    have same := (failure.toStages.negated_iff nz).mpr bad
    refine ⟨rec.negated, ?_, ?_, ?_, ?_, ?_, Record.double_error same⟩
    · simp [Record.negated, size]
    · rw [rec.negated_ideal, input]
      rfl
    · rw [← mid]
      simp only [Record.negated, Grid.magnitude, failure.first.1.flip_index]
    · change half.negated rec.output = evenWord i + half.sign
      rw [out, Grid.negated, flip, ite_eq_left low]
    · change half.negated rec.comparison = oddWord i + half.sign
      rw [ref, Grid.negated, flip, ite_eq_left high]

end Construct
end MX.Narrow
