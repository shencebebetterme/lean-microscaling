import Microscaling.Narrow.Dot

/-!
# Reaching every binary16 midpoint with a 32-lane MXFP4 dot

The odd part of a binary16 midpoint fits in twelve bits. Split it as
144a + 12b + c. The first a lanes contribute 12 × 12 in half-unit
coefficients. Each of b and c is a sum of two available coefficients.
This leaves enough space for all four tails even in the largest binade.
-/
namespace MX.Narrow.Construct
open FP4

private abbrev Pair := Nibble × Nibble

private def operand (s : Scale) (xs : List Pair) (h : xs.length = 32)
    (select : Pair → Nibble) : Operand :=
  ⟨s.val, xs.map (fun p => (select p).val), s.isLt, by simp [h], by
    intro c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact (select p).isLt⟩

private def product (p : Pair) := coeff p.1 * coeff p.2

private theorem dot_eq (s t : Scale) (xs : List Pair) (h : xs.length = 32) :
    dot (operand s xs h Prod.fst).value (operand t xs h Prod.snd).value =
      (xs.map product).sum * (step s * step t) := by
  let a := operand s xs h Prod.fst
  let b := operand t xs h Prod.snd
  have pairs : (List.finRange 32).map (fun i => (a.lane i, b.lane i)) = xs := by
    apply List.ext_getElem (by simp [h])
    intro i left right
    simp only [List.getElem_map, List.getElem_finRange]
    apply Prod.ext <;> apply Fin.ext <;>
      simp [a, b, Operand.lane, operand, List.getElem_map]
  have coeffs : dot a.coeff b.coeff = (xs.map product).sum := by
    have eq := congrArg (fun l => (l.map product).sum) pairs
    rw [List.map_map] at eq
    exact eq
  rw [← coeffs, MAC.rescale]
  rfl

/-- Indices into [0, 1, 2, 3, 4, 6, 8, 12], the nonnegative half-units. -/
private def splitSmall (q : Nat) : Pair :=
  match q with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (3, 0)
  | 4 => (4, 0) | 5 => (4, 1) | 6 => (5, 0) | 7 => (5, 1)
  | 8 => (6, 0) | 9 => (6, 1) | 10 => (6, 2) | _ => (6, 3)

private theorem split_sum (q : Nat) (hq : q < 12) :
    coeff (splitSmall q).1 + coeff (splitSmall q).2 = q := by
  have all : ∀ v : Fin 12,
      coeff (splitSmall v.val).1 + coeff (splitSmall v.val).2 = v.val := by decide
  exact all ⟨q, hq⟩

private def payload (n : Nat) : List Pair :=
  let b := splitSmall (n%144/12)
  let c := splitSmall (n%12)
  List.replicate (n/144) (7, 7) ++ List.replicate (28-n/144) (0, 0) ++
    [(7, b.1), (7, b.2), (1, c.1), (1, c.2)]

private theorem payload_length {n : Nat} (hn : n < 4096) : (payload n).length = 32 := by
  simp [payload]
  omega

private theorem payload_sum (n : Nat) : ((payload n).map product).sum = n := by
  have b := split_sum (n%144/12) (by omega)
  have c := split_sum (n%12) (by omega)
  simp only [payload, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.sum_append, List.sum_replicate_int, List.sum_cons, List.sum_nil, product,
    show coeff 7 = 12 from rfl, show coeff 1 = 1 from rfl, show coeff 0 = 0 from rfl]
  omega

def center (i : Nat) := odd i * 2^(bin i+273)
def epsilon (i : Nat) := 2^(bin i+247)

theorem center_eq (i : Nat) : half.point i + half.point (i+1) = 2 * center i := half_sum i

/-- The lower code may be zero or the largest finite magnitude. -/
theorem midpoint_dot {i : Nat} (hi : i < half.stop) :
    ∃ a b : Operand, dot a.value b.value = center i := by
  let t : Scale := ⟨104 + bin i, by have := bin_bound hi; omega⟩
  have h := payload_length (odd_bounds i).2
  refine ⟨operand 127 _ h Prod.fst, operand t _ h Prod.snd, ?_⟩
  rw [dot_eq _ _ _ h, payload_sum]
  simp only [center, step, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, ← Int.pow_add]
  congr 2
  change 127 + 21 + (104 + bin i + 21) = bin i + 273
  omega

private def tailBlock (neg : Bool) : List Pair :=
  (2, if neg then 10 else 2) :: List.replicate 31 (0, 0)

/-- A second block adds or subtracts 2^(bin i − 51), exactly. -/
theorem perturbation_dot {i : Nat} (hi : i < half.stop) (neg : Bool) :
    ∃ a b : Operand, dot a.value b.value =
      if neg then -(epsilon i : Int) else (epsilon i : Int) := by
  let t : Scale := ⟨76 + bin i, by have := bin_bound hi; omega⟩
  have h : (tailBlock neg).length = 32 := by simp [tailBlock]
  refine ⟨operand 127 _ h Prod.fst, operand t _ h Prod.snd, ?_⟩
  rw [dot_eq _ _ _ h]
  have total : ((tailBlock neg).map product).sum = if neg then (-4 : Int) else 4 := by
    cases neg <;> decide
  have exp : (127 : Scale).val + 21 + (t.val + 21) + 2 = bin i + 247 := by
    change 127 + 21 + (76 + bin i + 21) + 2 = bin i + 247
    omega
  rw [total]
  simp only [step, epsilon, Int.natCast_pow, Int.cast_ofNat_Int, ← exp, Int.pow_add]
  cases neg <;> simp <;> grind

end MX.Narrow.Construct
