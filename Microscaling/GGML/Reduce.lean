import Microscaling.GGML.Cast

/-!
# From quantized blocks to binary32 accumulation

Round once for the combined scale. The split policy rounds the product
and addition separately. The fused policy rounds their sum once. The
bound grows only where the exact value changes. All magnitudes and
errors here use 2⁻¹⁵² units.
-/
namespace MX.GGML

inductive Policy where
  | split
  | fused
  deriving DecidableEq, Repr

inductive Stage where
  | scale
  | product
  | accumulation
  deriving DecidableEq, Repr

structure State where
  total : F32.Number := F32.zero
  bound : Nat := 0
  deriving DecidableEq, Repr

def charge (x : Int) (y : F32.Number) : Nat :=
  if x = y.value then 0 else F32.radius x

theorem charge_bound {x : Int} {y : F32.Number} (h : F32.round? x = some y) :
    (x - y.value).natAbs ≤ charge x y := by
  unfold charge
  split
  · omega
  · exact F32.error_le h

private def finish (bound : Nat) (x : Int) : Except Stage State :=
  match F32.round? x with
  | none => .error .accumulation
  | some z => .ok ⟨z, bound + charge x z⟩

private def mulAdd (policy : Policy) (bound : Nat) (acc x : Int) : Except Stage State :=
  match policy with
  | .fused => finish bound (acc + x)
  | .split =>
    match F32.round? x with
    | none => .error .product
    | some y => finish (bound + charge x y) (acc + y.value)

def step (policy : Policy) (s : State) (p : Pair) : Except Stage State :=
  match F32.round? p.factor with
  | none => .error .scale
  | some d =>
    let n := p.sum
    mulAdd policy (s.bound + n.natAbs * charge p.factor d) s.total.value (n * d.value)

/-- After k accepted blocks the current total differs from the exact
mathematical prefix by at most the reported error budget. -/
def Covers (s : State) (target : Int) := (target - s.total.value).natAbs ≤ s.bound

private theorem finish_sound {b : Nat} {x : Int} {z : State} {target : Int}
    (h : finish b x = .ok z) (pre : (target - x).natAbs ≤ b) : Covers z target := by
  unfold finish at h
  split at h
  · contradiction
  · rename_i y hy
    cases h
    have := charge_bound hy
    simp only [Covers]
    omega

private theorem mulAdd_sound {policy : Policy} {b : Nat} {acc x : Int} {z : State} {target : Int}
    (h : mulAdd policy b acc x = .ok z) (pre : (target - (acc+x)).natAbs ≤ b) :
    Covers z target := by
  unfold mulAdd at h
  split at h
  · exact finish_sound h pre
  · split at h
    · contradiction
    · rename_i y hy
      exact finish_sound h (by have := charge_bound hy; omega)

theorem step_sound {policy : Policy} {s z : State} {p : Pair} {target : Int}
    (h : step policy s p = .ok z) (pre : Covers s target) : Covers z (target + p.ideal) := by
  unfold step at h
  split at h
  · contradiction
  · rename_i d hd
    apply mulAdd_sound h
    have e := Nat.mul_le_mul_left p.sum.natAbs (charge_bound hd)
    rw [← Int.natAbs_mul, Int.mul_sub, ← ideal_dot] at e
    unfold Covers at pre
    omega

structure Failure where
  index : Nat
  stage : Stage
  deriving DecidableEq, Repr

/-- Errors report the zero-based block and first unrepresentable stage. -/
def runFrom (policy : Policy) (index : Nat) (s : State) : List Pair → Except Failure State
  | [] => .ok s
  | p :: rest =>
    match step policy s p with
    | .error stage => .error ⟨index, stage⟩
    | .ok next => runFrom policy (index+1) next rest

def run (policy : Policy) := runFrom policy 0 {}

def ideal (ps : List Pair) : Int := (ps.map Pair.ideal).sum

theorem runFrom_sound {policy : Policy} {ps : List Pair} {index : Nat} {s z : State} {target : Int}
    (h : runFrom policy index s ps = .ok z) (pre : Covers s target) :
    Covers z (target + ideal ps) := by
  induction ps generalizing index s target with
  | nil =>
    simp only [runFrom, Except.ok.injEq] at h
    subst z
    simpa [ideal] using pre
  | cons p ps ih =>
    rw [runFrom] at h
    split at h
    · contradiction
    · rename_i next ht
      exact (show target + p.ideal + ideal ps = target + ideal (p :: ps) by
        simp [ideal, Int.add_assoc]) ▸ ih h (step_sound ht pre)

theorem run_sound {policy : Policy} {ps : List Pair} {z : State}
    (h : run policy ps = .ok z) : Covers z (ideal ps) := by
  have init : Covers {} 0 := by unfold Covers; decide +kernel
  simpa only [Int.zero_add] using runFrom_sound h init

theorem result_bits {policy : Policy} {ps : List Pair} {z : State}
    (h : run policy ps = .ok z) :
    FP.Binary32.special z.total.word = false ∧
    (ideal ps - FP.Binary32.ticks z.total.word * 8).natAbs ≤ z.bound := by
  rw [(F32.fields z.total).2]
  exact ⟨(F32.fields z.total).1, run_sound h⟩

/-- Use the same 2⁻²⁹⁸ dot units as the exact MX kernels. -/
theorem result_ticks {policy : Policy} {ps : List Pair} {z : State}
    (h : run policy ps = .ok z) :
    ((ps.map Pair.tickDot).sum - FP.Binary32.ticks z.total.word * 2^149).natAbs ≤
      z.bound * 2^146 := by
  have eq (xs : List Pair) : (xs.map Pair.tickDot).sum = ideal xs * 2^146 := by
    unfold ideal
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, tick_dot, ih, Int.add_mul]
  have hi := Nat.mul_le_mul_right (2^146) (result_bits h).2
  rw [eq, show (2 : Int)^149 = 8 * 2^146 by decide, ← Int.mul_assoc, ← Int.sub_mul,
    Int.natAbs_mul]
  exact hi

theorem exact_of_zero {policy : Policy} {ps : List Pair} {z : State}
    (h : run policy ps = .ok z) (hz : z.bound = 0) : z.total.value = ideal ps := by
  have cov := run_sound h
  unfold Covers at cov
  omega

/-- Both policies approximate the same exact dot, even after a
permutation of whole blocks. -/
theorem drift {p q : Policy} {xs ys : List Pair} {x y : State}
    (perm : xs.Perm ys) (hx : run p xs = .ok x) (hy : run q ys = .ok y) :
    (x.total.value - y.total.value).natAbs ≤ x.bound + y.bound := by
  have e : ideal xs = ideal ys := perm_sum (perm.map _)
  have a := run_sound hx
  have b := run_sound hy
  unfold Covers at a b
  omega

theorem first_overflow {policy : Policy} {xs : List Pair} {index : Nat} {s : State}
    {d : Failure} (h : runFrom policy index s xs = .error d) :
    ∃ pre p post t,
      xs = pre ++ p :: post ∧ d.index = index + pre.length ∧
      runFrom policy index s pre = .ok t ∧ step policy t p = .error d.stage := by
  induction xs generalizing index s with
  | nil => contradiction
  | cons p xs ih =>
    rw [runFrom] at h
    split at h
    · rename_i stage hp
      cases h
      exact ⟨[], p, xs, s, rfl, rfl, rfl, hp⟩
    · rename_i b hp
      obtain ⟨pre, last, post, t, e, loc, ok, bad⟩ := ih h
      exact ⟨p :: pre, last, post, t, by simp [e], by simp only [List.length_cons]; omega,
        by simpa only [runFrom, hp] using ok, bad⟩

end MX.GGML
