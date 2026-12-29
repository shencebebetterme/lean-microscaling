import Microscaling.FP.Accumulator
import Microscaling.INT8.Format

/-!
# ggml MXFP4 × Q8_0, the integer part

The first nibble of each byte serves lane j, the second lane j+16.
A Q8_0 block uses a signed binary16 delta and 32 two's-complement bytes.
The two coefficient sums feed a binary32 product in the generic CPU loop.
-/
namespace MX.GGML

abbrev Half := Fin 65536
abbrev Payload := Fin 16 → Byte

/-- Binary16 in units of 2⁻²⁴. Reserve exponent 31 for nonfinite words. -/
def halfValue (d : Half) : Int :=
  let z : Int := FP.grid 1024 (d.val % 32768)
  if d.val < 32768 then z else -z

def allowed (d : Half) := d.val % 32768 < 31744

instance (d : Half) : Decidable (allowed d) := by unfold allowed; infer_instance

structure Pair where
  scale : Scale
  weights : Payload
  delta : Half
  finite : allowed delta
  activations : Block Byte

/-- The 51 bytes are paired for replay. GGML itself keeps the two
operand arrays separate. The binary16 word uses little-endian order. -/
abbrev Record := Fin 51 → Byte

def readDelta (r : Record) : Half :=
  ⟨(r 17).val + 256 * (r 18).val, by have := (r 17).isLt; have := (r 18).isLt; omega⟩

def parse? (r : Record) : Option Pair :=
  if hs : (r 0).val < 255 then
    if hd : allowed (readDelta r) then
      some ⟨⟨(r 0).val, hs⟩, fun j => r ⟨1 + j.val, by omega⟩, readDelta r,
        hd, fun i => r ⟨19 + i.val, by omega⟩⟩
    else none
  else none

theorem parse_iff (r : Record) :
    (parse? r).isSome ↔ (r 0).val < 255 ∧ allowed (readDelta r) := by
  unfold parse?
  by_cases hs : (r 0).val < 255 <;> by_cases hd : allowed (readDelta r) <;> simp [hs, hd]

/-- Serialize a decoded operand pair into the replay record. -/
def Pair.record (p : Pair) : Record := fun i =>
  if h0 : i.val = 0 then ⟨p.scale.val, by have := p.scale.isLt; omega⟩
  else if hw : i.val < 17 then p.weights ⟨i.val - 1, by omega⟩
  else if hl : i.val = 17 then ⟨p.delta.val % 256, by omega⟩
  else if hh : i.val = 18 then ⟨p.delta.val / 256, by have := p.delta.isLt; omega⟩
  else p.activations ⟨i.val - 19, by omega⟩

private theorem read_record (p : Pair) : readDelta p.record = p.delta := by
  apply Fin.ext
  change p.delta.val % 256 + 256 * (p.delta.val / 256) = p.delta.val
  omega

theorem parse_record (p : Pair) : parse? p.record = some p := by
  have hs : (p.record 0).val < 255 := p.scale.isLt
  have w (i : Fin 16) : p.record ⟨1+i.val, by omega⟩ = p.weights i := by
    simp only [Pair.record, dite_eq_right (show ¬ 1 + i.val = 0 by omega),
      dite_eq_left (show 1 + i.val < 17 by omega)]
    congr 1; ext; simp
  have a (i : Lane) : p.record ⟨19+i.val, by omega⟩ = p.activations i := by
    simp only [Pair.record, dite_eq_right (show ¬ 19 + i.val = 0 by omega),
      dite_eq_right (show ¬ 19 + i.val < 17 by omega),
      dite_eq_right (show ¬ 19 + i.val = 17 by omega),
      dite_eq_right (show ¬ 19 + i.val = 18 by omega)]
    congr 1; ext; simp
  simp only [parse?, dite_eq_left hs, dite_eq_left p.finite, w, a, read_record]
  rfl

theorem record_parse {r : Record} {p : Pair} (h : parse? r = some p) : p.record = r := by
  unfold parse? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  funext i
  simp only [Pair.record, readDelta]
  have := (r 17).isLt
  split
  · rename_i hi
    have : i = 0 := Fin.ext hi
    subst i
    rfl
  split
  · congr 1; ext; simp; omega
  split
  · rename_i hi
    have : i = 17 := Fin.ext hi
    subst i
    ext; simp
  split
  · rename_i hi
    have : i = 18 := Fin.ext hi
    subst i
    ext; simp; omega
  · congr 1; ext; simp; omega

def low (b : Byte) : Fin 16 := ⟨b.val % 16, by omega⟩
def high (b : Byte) : Fin 16 := ⟨b.val / 16, by omega⟩

def nibble (p : Pair) (i : Lane) : Fin 16 :=
  let b := p.weights ⟨i.val % 16, by omega⟩
  if i.val < 16 then low b else high b

/-- Doubled E2M1 values. The shared power of two will be halved once. -/
def coeff (c : Fin 16) : Int :=
  ([0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12] : List Int)[c.val]'(by
    simpa only [List.length_cons, List.length_nil] using c.isLt)

def asFP4 (c : Fin 16) : FP.Finite .e2m1 := ⟨decide (c.val ≥ 8), ⟨c.val % 8, by
  change c.val % 8 < 8
  omega⟩⟩

theorem table_correct : ∀ c : Fin 16,
    (asFP4 c).code.val = c.val ∧ (asFP4 c).integer = coeff c := by decide +kernel

def Pair.left (p : Pair) : Block Int := fun i => coeff (nibble p i)
def Pair.right (p : Pair) : Block Int := fun i => INT8.signed (p.activations i)

/-- Read the same logical values through the library's dense MXFP4 layout. -/
def Pair.repacked (p : Pair) := FP.pack p.scale fun i => asFP4 (nibble p i)

theorem repacked_lanes (p : Pair) : p.repacked.ints = p.left := by
  funext i
  simp only [Pair.repacked, Pair.left, FP.Packed.ints, FP.get_pack, (table_correct _).2]

theorem repacked_values (p : Pair) (i : Lane) :
    p.repacked.values i = p.left i * (2^p.scale.val * 2^21) := by
  have hs : FP.step .e2m1 p.scale = 2^p.scale.val * 2^21 := by
    simp only [FP.step, FP.factor, Int.natCast_pow]
    change (32768 : Int) * 2^(p.scale.val + 6) = _
    rw [Int.pow_add]
    grind
  change (p.repacked.get i).value p.scale = _
  rw [FP.value_integer, hs]
  exact congrArg (· * (2^p.scale.val * 2^21)) (congrFun (repacked_lanes p) i)

def lower (i : Fin 16) : Lane := ⟨i.val, by omega⟩
def upper (i : Fin 16) : Lane := ⟨i.val+16, by omega⟩

theorem halves (p : Pair) (i : Fin 16) :
    p.left (lower i) = coeff (low (p.weights i)) ∧
    p.left (upper i) = coeff (high (p.weights i)) := by
  simp only [Pair.left, nibble, lower, upper, Nat.mod_eq_of_lt i.isLt, Nat.add_mod_right,
    ite_eq_left i.isLt, ite_eq_right (by omega : ¬ i.val + 16 < 16), and_self]

/-- The backend's two reductions. -/
def sumLow (p : Pair) := ((List.finRange 16).map fun i =>
   p.right (lower i) * coeff (low (p.weights i))).sum

def sumHigh (p : Pair) := ((List.finRange 16).map fun i =>
   p.right (upper i) * coeff (high (p.weights i))).sum

def Pair.sum (p : Pair) := sumLow p + sumHigh p

private theorem split_lanes :
    (List.finRange 16).map lower ++ (List.finRange 16).map upper = List.finRange 32 := by
  decide +kernel

theorem sum_dot (p : Pair) : p.sum = dot p.left p.right := by
  rw [dot, ← split_lanes, List.map_append, List.sum_append]
  simp only [Pair.sum, sumLow, sumHigh, List.map_map, Function.comp_def, (halves p _).1,
    (halves p _).2, Int.mul_comm]

/-- Prefixes of length ≤16 fit signed 16 bits, even with repeated lanes.
The pair of sums needs 17 signed bits but remains exact in binary32. -/
theorem partial_bound (p : Pair) (l : List Lane) :
    (MAC.intSum l p.left p.right).natAbs ≤ l.length * 1536 := by
  apply MAC.partial_bound (a := 12) (b := 128)
  · intro i
    rw [← repacked_lanes]
    exact FP.integer_bound (p.repacked.get i)
  · intro i
    have := (p.activations i).isLt
    unfold Pair.right INT8.signed
    split <;> omega

theorem half_exact (p : Pair) (l : List Lane) (hl : l.length ≤ 16) :
    (MAC.mac 16 l p.left p.right).toInt = MAC.intSum l p.left p.right := by
  have h := partial_bound p l
  rw [MAC.mac_mod, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

theorem sum_bound (p : Pair) : p.sum.natAbs ≤ 49152 := by
  rw [sum_dot]
  exact Nat.le_trans (partial_bound p (List.finRange 32)) (by rw [List.length_finRange]; decide)

theorem sum_exact (p : Pair) :
    (MAC.mac 17 forward.lanes p.left p.right).toInt = p.sum := by
  rw [MAC.mac_mod, MAC.sum_eq_dot, ← sum_dot]
  have h := sum_bound p
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- The exact scale and dot are measured in 2⁻¹⁵² units. -/
def Pair.factor (p : Pair) := (2 : Int)^p.scale.val * halfValue p.delta

def Pair.ideal (p : Pair) : Int :=
  dot (fun i => p.left i * 2^p.scale.val) (fun i => p.right i * halfValue p.delta)

theorem ideal_dot (p : Pair) : p.ideal = p.sum * p.factor := by
  rw [Pair.ideal, Pair.factor, sum_dot, MAC.rescale]

/-- Express both operands in the library’s usual 2⁻¹⁴⁹ ticks. -/
def Pair.q8Values (p : Pair) : Block Int :=
  fun i => p.right i * halfValue p.delta * 2^125

def Pair.tickDot (p : Pair) : Int := dot p.repacked.values p.q8Values

theorem tick_dot (p : Pair) : p.tickDot = p.ideal * 2^146 := by
  change dot p.repacked.values p.q8Values = p.ideal * (2^21 * 2^125)
  rw [Pair.ideal, MAC.rescale]
  have eq : p.repacked.values = (fun i => p.left i * 2^p.scale.val * 2^21) := by
    funext i
    rw [repacked_values, Int.mul_assoc]
  rw [eq]
  rfl

end MX.GGML
