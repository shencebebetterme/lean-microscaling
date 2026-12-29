import Microscaling.GGML.Reduce

/-!
# Checking observations

An observation pairs one decoded record and a captured accumulator word.
Compare the word at *every* block boundary, even when later cancellations
restore the expected final result.
-/
namespace MX.GGML

structure Observation where
  pair : Pair
  word : FP.Binary32.Word

inductive Problem where
  | overflow (stage : Stage)
  | mismatch (expected observed : FP.Binary32.Word)
  deriving DecidableEq, Repr

structure Diagnostic where
  index : Nat
  problem : Problem
  deriving DecidableEq, Repr

def checkOne (policy : Policy) (s : State) (o : Observation) : Except Problem State :=
  match step policy s o.pair with
  | .error stage => .error (.overflow stage)
  | .ok z =>
    if z.total.word = o.word then .ok z else .error (.mismatch z.total.word o.word)

def checkFrom (policy : Policy) (index : Nat) (s : State) :
    List Observation → Except Diagnostic State
  | [] => .ok s
  | o :: rest =>
    match checkOne policy s o with
    | .error why => .error ⟨index, why⟩
    | .ok z => checkFrom policy (index+1) z rest

def check (policy : Policy) := checkFrom policy 0 {}

/-- Every nonempty prefix, reduced independently, produces the supplied
observation for its last block. -/
def AllMatch (policy : Policy) (index : Nat) (s : State) (xs : List Observation) : Prop :=
  ∀ (pre : List Observation) (o : Observation) (post : List Observation),
    xs = pre ++ o :: post →
    ∃ z, runFrom policy index s (pre.map Observation.pair ++ [o.pair]) = .ok z ∧
      z.total.word = o.word

variable {policy : Policy} {index : Nat} {s z : State} {xs : List Observation}

theorem check_iff :
    checkFrom policy index s xs = .ok z ↔
      AllMatch policy index s xs ∧ runFrom policy index s (xs.map Observation.pair) = .ok z := by
  induction xs generalizing index s with
  | nil => simp [checkFrom, AllMatch, runFrom]
  | cons o xs ih =>
    have stepOK (h : AllMatch policy index s (o :: xs)) :
        ∃ t, step policy s o.pair = .ok t ∧ t.total.word = o.word := by
      obtain ⟨t, ht, hw⟩ := h [] o xs rfl
      simp only [List.map_nil, List.nil_append, runFrom] at ht
      split at ht <;> cases ht
      exact ⟨t, by assumption, hw⟩
    by_cases ok : ∃ t, step policy s o.pair = .ok t ∧ t.total.word = o.word
    · obtain ⟨t, ht, hw⟩ := ok
      have both : AllMatch policy index s (o :: xs) ↔ AllMatch policy (index+1) t xs := by
        constructor
        · intro h pre last post e
          have hs := h (o :: pre) last post (by simp [e])
          simpa only [List.map_cons, List.cons_append, runFrom, ht] using hs
        · intro h pre last post e
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at e
            rw [← e.1]
            exact ⟨t, by simp [runFrom, ht], hw⟩
          | cons b pre =>
            simp only [List.cons_append, List.cons.injEq] at e
            rw [← e.1]
            simpa only [List.map_cons, List.cons_append, runFrom, ht] using h pre last post e.2
      simp only [checkFrom, checkOne, ht, hw, ite_true, ih, both, List.map_cons, runFrom]
    · have fail : ¬ AllMatch policy index s (o :: xs) := fun hm => ok (stepOK hm)
      cases h : step policy s o.pair with
      | error stage => simp [checkFrom, checkOne, h, fail]
      | ok t =>
        have he : t.total.word ≠ o.word := fun hw => ok ⟨t, h, hw⟩
        simp [checkFrom, checkOne, h, he, fail]

/-- Every rejected log splits into a matching prefix, the failing record
and an unexamined suffix. Even an overflow carries its exact location. -/
theorem first_problem {d : Diagnostic} (h : checkFrom policy index s xs = .error d) :
    ∃ pre o post t,
      xs = pre ++ o :: post ∧ d.index = index + pre.length ∧
      checkFrom policy index s pre = .ok t ∧ checkOne policy t o = .error d.problem := by
  induction xs generalizing index s with
  | nil => contradiction
  | cons o xs ih =>
    rw [checkFrom] at h
    split at h
    · rename_i reason ho
      cases h
      exact ⟨[], o, xs, s, rfl, rfl, rfl, ho⟩
    · rename_i b ho
      obtain ⟨pre, last, post, t, e, loc, ok, bad⟩ := ih h
      exact ⟨o :: pre, last, post, t, by simp [e], by simp only [List.length_cons]; omega,
        by simpa only [checkFrom, ho] using ok, bad⟩

theorem observed_error (h : check policy xs = .ok z) (pre : List Observation)
    (o : Observation) (post : List Observation) (e : xs = pre ++ o :: post) :
    ∃ t, run policy (pre.map Observation.pair ++ [o.pair]) = .ok t ∧
      FP.Binary32.special o.word = false ∧
      (ideal (pre.map Observation.pair ++ [o.pair]) - FP.Binary32.ticks o.word * 8).natAbs ≤ t.bound := by
  obtain ⟨t, ht, hw⟩ := (check_iff.mp h).1 pre o post e
  rw [← hw]
  exact ⟨t, ht, result_bits ht⟩

end MX.GGML
