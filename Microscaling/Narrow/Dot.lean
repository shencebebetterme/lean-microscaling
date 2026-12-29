import Microscaling.Narrow.Midpoint
import Microscaling.MAC
import Microscaling.FP4

/-!
# Checking an observed MXFP4 dot and a binary32 to binary16 narrowing

Each operand carries a raw E8M0 byte and exactly 32 unpacked E2M1 codes.
A block observation must be the exact scaled dot, including its sign. Then
check the binary32 accumulator against the *whole* exact dot and the cast
against that accumulator. A separate binary16 observation from a wider
run is checked directly against the exact dot, never used as an oracle.
-/
namespace MX.Narrow

/-- Validate natural numerals before constructing bounded fields. -/
structure Operand where
  scale : Nat
  codes : List Nat
  valid : scale < 255 ∧ codes.length = 32 ∧ ∀ c ∈ codes, c < 16
  deriving DecidableEq

def Operand.shared (x : Operand) : Scale := ⟨x.scale, x.valid.1⟩

def Operand.lane (x : Operand) (i : Lane) : FP4.Nibble :=
  have bound : i.val < x.codes.length := x.valid.2.1.symm ▸ i.isLt
  ⟨x.codes[i.val], x.valid.2.2 _ (List.getElem_mem bound)⟩

def Operand.value (x : Operand) (i : Lane) := FP4.value x.shared (x.lane i)

def Operand.coeff (x : Operand) (i : Lane) := FP4.coeff (x.lane i)

structure Term where
  left : Operand
  right : Operand
  word : Nat
  deriving DecidableEq

def Term.ideal (b : Term) : Int := dot b.left.value b.right.value

/-- A separate implementation using signed 14-bit coefficient arithmetic. -/
def Term.mac (b : Term) (order : Order) : Int :=
  (MAC.mac 14 order.lanes b.left.coeff b.right.coeff).toInt *
    (FP4.step b.left.shared * FP4.step b.right.shared)

theorem Term.mac_eq (b : Term) (order : Order) : b.mac order = b.ideal := by
  have bound : ∀ c : FP4.Nibble, (FP4.coeff c).natAbs ≤ 12 := by decide
  have length : order.lanes.length ≤ 32 := by simp [order.valid.length_eq]
  unfold mac
  rw [MAC.mac_exact (a := 12) (b := 12) 14 (by decide) _ length b.left.coeff b.right.coeff
    (fun _ => bound _) (fun _ => bound _), MAC.sum_eq_dot, MAC.rescale]
  rfl

def Term.Exact (b : Term) : Prop :=
  single.Finite b.word ∧ single.negative b.word = decide (b.ideal < 0) ∧
    single.value b.word = b.ideal

instance (b : Term) : Decidable b.Exact := by unfold Term.Exact; infer_instance

structure Record where
  blocks : List Term
  accumulator : Nat
  output : Nat
  comparison : Nat
  deriving DecidableEq

inductive Verdict where
  | block | accumulator | cast | comparison | doubleRounding | accepted
  deriving DecidableEq, Repr

namespace Record

def ideal (r : Record) : Int := (r.blocks.map Term.ideal).sum

def verdict (r : Record) : Verdict :=
  if r.blocks ≠ [] ∧ ∀ b ∈ r.blocks, b.Exact then
    let sign := decide (r.ideal < 0)
    let x := r.ideal.natAbs
    if single.passes sign x r.accumulator then
      if half.passes (single.negative r.accumulator) (single.magnitude r.accumulator) r.output then
        if half.passes sign x r.comparison then
          if half.passes sign x r.output then .accepted else .doubleRounding
        else .comparison
      else .cast
    else .accumulator
  else .block

/-- The two observed narrow stages and the wider run's final word each
satisfy their own nearest-even specification. -/
structure Stages (r : Record) : Prop where
  nonempty : r.blocks ≠ []
  exact : ∀ b ∈ r.blocks, b.Exact
  first : single.Rounded (decide (r.ideal < 0)) r.ideal.natAbs r.accumulator
  second : half.Rounded (single.negative r.accumulator) (single.magnitude r.accumulator) r.output
  reference : half.Rounded (decide (r.ideal < 0)) r.ideal.natAbs r.comparison

/-- The final signed word also minimizes error directly against the exact
MX dot. This holds in any block order, with any per-block permutation
of the 14-bit integer MAC lanes, provided rescaling and block sums are exact. -/
structure Correct (r : Record) : Prop extends Stages r where
  direct : half.Rounded (decide (r.ideal < 0)) r.ideal.natAbs r.output
  agrees : r.output = r.comparison
  nearest : half.Nearest r.ideal r.output
  ordered : ∀ bs : List Term, bs.Perm r.blocks → ∀ choose : Term → Order,
    half.Nearest (bs.map fun b => b.mac (choose b)).sum r.output

/-- A genuine double rounding. The cast is farther from the dot than
the comparison word despite both narrow stages being correct. -/
structure DoubleError (r : Record) : Prop extends Stages r where
  wrong : ¬half.Rounded (decide (r.ideal < 0)) r.ideal.natAbs r.output
  boundary : AdjacentError r.ideal.natAbs (single.magnitude r.accumulator)
    (half.index r.output) (half.index r.comparison)
  farther : (r.ideal - half.value r.comparison).natAbs < (r.ideal - half.value r.output).natAbs

variable {r : Record}

private theorem stages (h : r.verdict = .accepted ∨ r.verdict = .doubleRounding) : r.Stages := by
  unfold verdict at h
  dsimp only at h
  split at h
  case isFalse => rcases h with he | he <;> cases he
  rename_i blocks
  split at h
  case isFalse => rcases h with he | he <;> cases he
  rename_i first
  split at h
  case isFalse => rcases h with he | he <;> cases he
  rename_i second
  split at h
  case isFalse => rcases h with he | he <;> cases he
  rename_i ref
  exact ⟨blocks.1, blocks.2, (Grid.passes_iff ..).mp first,
    (Grid.passes_iff ..).mp second, (Grid.passes_iff ..).mp ref⟩

private theorem Stages.verdict_eq (h : r.Stages) :
    r.verdict = if half.passes (decide (r.ideal < 0)) r.ideal.natAbs r.output
      then .accepted else .doubleRounding := by
  rw [verdict, ite_eq_left ⟨h.nonempty, h.exact⟩]
  simp only [ite_true,
    (Grid.passes_iff ..).mpr h.first, (Grid.passes_iff ..).mpr h.second,
    (Grid.passes_iff ..).mpr h.reference]

theorem sound (h : r.verdict = .accepted) : r.Correct := by
  have s := stages (Or.inl h)
  rw [s.verdict_eq] at h
  split at h <;> try contradiction
  rename_i passed
  have direct := (Grid.passes_iff ..).mp passed
  refine ⟨s, direct, direct.unique s.reference, direct.nearest, ?_⟩
  intro bs perm order
  simp only [Term.mac_eq, perm_sum (perm.map Term.ideal)]
  exact direct.nearest

theorem accepted_iff : r.verdict = .accepted ↔ r.Correct := by
  refine ⟨sound, fun h => ?_⟩
  rw [h.toStages.verdict_eq, (Grid.passes_iff ..).mpr h.direct]
  rfl

theorem Stages.mismatch (s : r.Stages) :
    r.output ≠ r.comparison ↔ AdjacentError r.ideal.natAbs (single.magnitude r.accumulator)
      (half.index r.output) (half.index r.comparison) := by
  have sign := (s.second.2.1.trans s.first.2.1).trans s.reference.2.1.symm
  unfold Grid.magnitude
  rw [← mismatch_iff s.first.2.2 s.second.2.2 s.reference.2.2 s.second.1.2 s.reference.1.2]
  refine not_congr ⟨fun h => congrArg half.index h, fun h => ?_⟩
  simp only [Grid.negative, decide_eq_decide] at sign
  unfold Grid.index at h
  split at h <;> split at h <;> omega

private theorem signed_distance {t : Int} {w : Nat} (h : half.negative w = decide (t < 0)) :
    (t - half.value w).natAbs = FP.Search.distance t.natAbs (half.point (half.index w)) := by
  simp only [Grid.value, h, decide_eq_true_eq, Grid.magnitude, FP.Search.distance]
  split <;> omega

theorem double_error (h : r.verdict = .doubleRounding) : r.DoubleError := by
  have s := stages (Or.inr h)
  rw [s.verdict_eq] at h
  split at h <;> try contradiction
  rename_i fail
  rw [Grid.passes_iff] at fail
  have ne : r.output ≠ r.comparison := fun eq => fail (eq.symm ▸ s.reference)
  have boundary := s.mismatch.mp ne
  refine ⟨s, fail, boundary, ?_⟩
  rw [signed_distance s.reference.2.1, signed_distance (s.second.2.1.trans s.first.2.1)]
  exact boundary.farther

theorem Stages.double_iff (s : r.Stages) :
    r.verdict = .doubleRounding ↔ r.output ≠ r.comparison := by
  rw [s.verdict_eq]
  split
  · rename_i passed
    have eq := ((Grid.passes_iff ..).mp passed).unique s.reference
    simp [eq]
  · rename_i failed
    rw [Grid.passes_iff] at failed
    exact ⟨fun _ eq => failed (eq.symm ▸ s.reference), fun _ => rfl⟩

/-- Under the stage checks the failure criterion needs just the exact
dot and the intermediate word. No output index appears on the right. -/
theorem Stages.trap_iff (s : r.Stages) :
    r.verdict = .doubleRounding ↔ ∃ i, i+1 < half.stop ∧
      Trap r.ideal.natAbs (single.magnitude r.accumulator) i := by
  have hr := s.second.1.2
  have hd := s.reference.1.2
  rw [s.double_iff, s.mismatch]
  constructor
  · rintro (⟨h, _, trap⟩ | ⟨h, _, trap⟩)
    · exact ⟨_, h ▸ hd, trap⟩
    · exact ⟨_, h ▸ hr, trap⟩
  · rintro ⟨i, hi, trap⟩
    have witness := (crossed s.first.2.2 s.second.2.2 s.reference.2.2
      (i := i) (by omega)).mpr trap
    exact (mismatch_iff s.first.2.2 s.second.2.2 s.reference.2.2 hr hd).mp (by omega)

/-- If no magnitude is lost at the first rounding, the second rounding
already has the single-round semantics. -/
theorem Stages.lossless (s : r.Stages) (h : single.magnitude r.accumulator = r.ideal.natAbs) :
    r.Correct := by
  have direct := s.second
  rw [s.first.2.1, h] at direct
  apply accepted_iff.mp
  rw [s.verdict_eq, (Grid.passes_iff ..).mpr direct]
  rfl

/-- Under our exact per-block contract, one block cannot exhibit the defect. -/
theorem Stages.one_block (s : r.Stages) {b : Term} (one : r.blocks = [b]) : r.Correct := by
  apply s.lossless
  have eq : r.ideal = b.ideal := by simp [ideal, one]
  have measured := (s.exact b (by simp [one])).2.2
  have competitor : single.point (single.index b.word) = r.ideal.natAbs := by
    rw [eq, ← measured]
    unfold Grid.value Grid.magnitude
    split <;> simp
  have best := (s.first.2.2 (single.index b.word)).1
  rw [competitor] at best
  unfold FP.Search.distance at best
  unfold Grid.magnitude
  omega

/-- The constructive two-block family is minimal in number of terms. -/
theorem DoubleError.min_blocks (h : r.DoubleError) : 2 ≤ r.blocks.length := by
  cases eq : r.blocks with
  | nil => exact False.elim (h.nonempty eq)
  | cons b bs =>
    cases bs with
    | nil => exact False.elim (h.wrong (h.toStages.one_block eq).direct)
    | cons => simp

end Record
end MX.Narrow
