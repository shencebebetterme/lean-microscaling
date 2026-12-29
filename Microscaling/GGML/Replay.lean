import Microscaling.GGML.Audit

/-! # From the two GGML byte arrays to evidence about every captured prefix

Use natural numbers at the boundary. Ill-sized arrays and out-of-range
numerals must not wrap through an `OfNat (Fin n)` instance. -/
namespace MX.GGML

structure Packet where
  mx : List Nat
  q8 : List Nat
  word : Nat
  deriving DecidableEq, Repr

def Observation.serialize (o : Observation) : Packet :=
  let bytes := List.ofFn fun i => (o.pair.record i).val
  ⟨bytes.take 17, bytes.drop 17, o.word.val⟩

private def readBytes (bs : List Nat) (size : bs.length = 51)
    (bound : ∀ b ∈ bs, b < 256) : Record := fun i =>
  have h : i.val < bs.length := size.symm ▸ i.isLt
  ⟨bs[i.val], bound _ (List.getElem_mem h)⟩

private theorem readBytes_values {bs : List Nat} (size : bs.length = 51)
    (bound : ∀ b ∈ bs, b < 256) :
    (List.ofFn fun i => (readBytes bs size bound i).val) = bs := by
  apply List.ext_getElem (by simp [size])
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  rfl

def Packet.decode (p : Packet) : Option Observation :=
  if shape : p.mx.length = 17 ∧ p.q8.length = 34 ∧ p.word < 2^32 then
    if bound : ∀ b ∈ p.mx ++ p.q8, b < 256 then
      let size : (p.mx ++ p.q8).length = 51 := by rw [List.length_append]; omega
      let bytes := readBytes _ size bound
      (parse? bytes).map fun pair => ⟨pair, ⟨p.word, shape.2.2⟩⟩
    else none
  else none

/-- Parsing preserves all 51 original bytes, the split point and all 32
observed bits. In particular no short input can be implicitly zero padded. -/
theorem Packet.decode_exact {p : Packet} {o : Observation}
    (h : p.decode = some o) : o.serialize = p := by
  unfold decode at h
  split at h <;> try contradiction
  rename_i shape
  split at h <;> try contradiction
  obtain ⟨pair, parsed, rfl⟩ := Option.map_eq_some_iff.mp h
  have take : (p.mx ++ p.q8).take 17 = p.mx := by
    rw [← shape.1, List.take_left]
  have drop : (p.mx ++ p.q8).drop 17 = p.q8 := by
    rw [← shape.1, List.drop_left]
  simp only [Observation.serialize, record_parse parsed, readBytes_values, take, drop]

theorem decoded_exact {ps : List Packet} {xs : List Observation}
    (h : ps.mapM Packet.decode = some xs) : xs.map Observation.serialize = ps := by
  induction ps generalizing xs with
  | nil => simp at h; simp [← h]
  | cons p ps ih =>
    rw [List.mapM_cons] at h
    cases hp : p.decode with
    | none => simp [hp] at h
    | some o =>
      cases ht : ps.mapM Packet.decode with
      | none => simp [hp, ht] at h
      | some os =>
        simp [hp, ht] at h
        rw [← h, List.map_cons, Packet.decode_exact hp, ih ht]

/-- Numeric fields shared with the JSON CLI. Errors and values use 2⁻¹⁵². -/
structure Summary where
  blocks : Nat
  word : FP.Binary32.Word
  ideal : Int
  rounded : Int
  absError : Nat
  bound : Nat
  deriving DecidableEq, Repr

def summary (ps : List Pair) (z : State) : Summary :=
  let target := ideal ps
  ⟨ps.length, z.total.word, target, z.total.value, (target - z.total.value).natAbs, z.bound⟩

inductive Verdict where
  | malformed
  | accepted (report : Summary)
  | rejected (diagnostic : Diagnostic)
  deriving DecidableEq, Repr

structure Capture where
  policy : Policy
  lanes : Nat
  blocks : List Packet
  deriving DecidableEq, Repr

def Capture.replay (c : Capture) : Verdict :=
  if 0 < c.lanes ∧ c.lanes = 32 * c.blocks.length then
    match c.blocks.mapM Packet.decode with
    | none => .malformed
    | some xs =>
      match check c.policy xs with
      | .ok z => .accepted (summary (xs.map Observation.pair) z)
      | .error d => .rejected d
  else .malformed

/-- Weaker comparison for demonstrating what a final-word-only test misses.
It still checks the shape and parses every byte, but ignores intermediate words. -/
def Capture.finalCheck (c : Capture) : Bool :=
  if 0 < c.lanes ∧ c.lanes = 32 * c.blocks.length then
    match c.blocks.mapM Packet.decode, c.blocks.getLast? with
    | some xs, some last =>
      match run c.policy (xs.map Observation.pair) with
      | .ok z => z.total.word.val == last.word
      | .error _ => false
    | _, _ => false
  else false

/-- All prefixes, including those before a cancellation, have the observed
word, are finite and have an explicit rounding error bound. -/
def Prefixes (policy : Policy) (xs : List Observation) : Prop :=
  ∀ pre o post, xs = pre ++ o :: post →
    ∃ z, run policy (pre.map Observation.pair ++ [o.pair]) = .ok z ∧
      z.total.word = o.word ∧ FP.Binary32.special o.word = false ∧
      (ideal (pre.map Observation.pair ++ [o.pair]) - FP.Binary32.ticks o.word * 8).natAbs ≤ z.bound

private theorem prefixes_of_check {policy : Policy} {xs : List Observation} {z : State}
    (h : check policy xs = .ok z) : Prefixes policy xs := by
  intro pre o post e
  obtain ⟨t, ht, hw⟩ := (check_iff.mp h).1 pre o post e
  refine ⟨t, ht, hw, ?_⟩
  rw [← hw]
  exact result_bits ht

def Capture.Verified (c : Capture) (r : Summary) : Prop :=
  0 < c.lanes ∧ ∃ xs : List Observation,
    c.lanes = 32 * xs.length ∧ xs.map Observation.serialize = c.blocks ∧
    Prefixes c.policy xs ∧
    ∃ z, run c.policy (xs.map Observation.pair) = .ok z ∧
      r = summary (xs.map Observation.pair) z ∧ r.absError ≤ r.bound

/-- A mismatch names a mathematically computed next word and a distinct
observed word. An overflow names the stage that failed on this block. -/
def Problem.At (problem : Problem) (policy : Policy) (prior : State) (o : Observation) : Prop :=
  match problem with
  | .overflow stage => step policy prior o.pair = .error stage
  | .mismatch expected observed =>
    ∃ next, step policy prior o.pair = .ok next ∧
      expected = next.total.word ∧ observed = o.word ∧ expected ≠ observed

private theorem problem_at {p : Problem} {policy : Policy} {z : State} {o : Observation}
    (h : checkOne policy z o = .error p) : p.At policy z o := by
  unfold checkOne at h
  cases hs : step policy z o.pair with
  | error stage =>
    simp only [hs, Except.error.injEq] at h
    subst p
    exact hs
  | ok next =>
    simp only [hs] at h
    split at h
    · contradiction
    · rename_i ne
      cases h
      exact ⟨next, hs, rfl, rfl, ne⟩

def Capture.FirstIssue (c : Capture) (d : Diagnostic) : Prop :=
  0 < c.lanes ∧ ∃ pre o post z,
    c.lanes = 32 * (pre ++ o :: post).length ∧
    (pre ++ o :: post).map Observation.serialize = c.blocks ∧
    d.index = pre.length ∧ Prefixes c.policy pre ∧
    run c.policy (pre.map Observation.pair) = .ok z ∧
    d.problem.At c.policy z o

theorem Capture.accepted {c : Capture} {r : Summary} (h : c.replay = .accepted r) :
    c.Verified r := by
  unfold replay at h
  split at h <;> try contradiction
  rename_i shape
  split at h <;> try contradiction
  rename_i xs raw
  split at h <;> try contradiction
  rename_i z ok
  cases h
  have exactBytes := decoded_exact raw
  have result := (check_iff.mp ok).2
  refine ⟨shape.1, xs, ?_, exactBytes, prefixes_of_check ok, z, result, rfl, run_sound result⟩
  rw [shape.2, ← exactBytes, List.length_map]

theorem Capture.rejected {c : Capture} {d : Diagnostic} (h : c.replay = .rejected d) :
    c.FirstIssue d := by
  unfold replay at h
  split at h <;> try contradiction
  rename_i shape
  split at h <;> try contradiction
  rename_i xs raw
  split at h <;> try contradiction
  rename_i diag bad
  cases h
  have exactBytes := decoded_exact raw
  obtain ⟨pre, o, post, t, eq, loc, ok, fail⟩ := first_problem bad
  subst xs
  refine ⟨shape.1, pre, o, post, t, ?_, exactBytes, ?_, prefixes_of_check ok,
    (check_iff.mp ok).2, problem_at fail⟩
  · rw [shape.2, ← exactBytes, List.length_map]
  · simpa using loc

/-- Instantiate with a rejected trace and two closed kernel computations.
The checked-in CPU/FMA case supplies a concrete witness. -/
theorem Capture.final_insufficient {c : Capture} {d : Diagnostic}
    (bad : c.replay = .rejected d) (same : c.finalCheck = true) :
    ¬ ∀ t : Capture, t.finalCheck = true → ∃ r, t.replay = .accepted r := by
  intro sufficient
  obtain ⟨r, hr⟩ := sufficient c same
  rw [bad] at hr
  contradiction

end MX.GGML
