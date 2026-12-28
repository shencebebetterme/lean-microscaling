import Microscaling.FP.Format
import Microscaling.Packed

/-! A dense little-endian layout. §5.1 leaves placement in memory open.
Every payload bit survives a round trip, even for reserved FP8 patterns. -/
namespace MX.FP

namespace Six

abbrev Sextet := Fin 64

/-- Four consecutive 6-bit lanes fill three bytes, low bits first. -/
def write (v : Fin 4 → Sextet) (i : Fin 3) : Byte :=
  let a := (v 0).val
  let b := (v 1).val
  let c := (v 2).val
  let d := (v 3).val
  if i.val = 0 then ⟨a + 64 * (b % 4), by omega⟩
  else if i.val = 1 then ⟨b / 4 + 16 * (c % 16), by omega⟩
  else ⟨c / 16 + 4 * d, by omega⟩

def read (v : Fin 3 → Byte) (i : Fin 4) : Sextet :=
  let a := (v 0).val
  let b := (v 1).val
  let c := (v 2).val
  if i.val = 0 then ⟨a % 64, by omega⟩
  else if i.val = 1 then ⟨a / 64 + 4 * (b % 16), by omega⟩
  else if i.val = 2 then ⟨b / 16 + 16 * (c % 4), by omega⟩
  else ⟨c / 4, by omega⟩

theorem read_write (v : Fin 4 → Sextet) : read (write v) = v := by
  funext i
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases cases4 with h | h | h | h <;> subst i <;> apply Fin.ext <;>
    simp +decide only [read, write, ite_false, ite_true] <;> omega

theorem write_read (v : Fin 3 → Byte) : write (read v) = v := by
  funext i
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases cases3 with h | h | h <;> subst i <;> apply Fin.ext <;>
    simp +decide only [read, write, ite_false, ite_true] <;> omega

def quads (cs : Block Sextet) (g : Fin 8) (i : Fin 4) : Sextet :=
  cs ⟨4*g.val + i.val, by omega⟩

def lanes (gs : Fin 8 → Fin 4 → Sextet) (i : Lane) : Sextet :=
  gs ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩

def triples (bs : Fin 24 → Byte) (g : Fin 8) (i : Fin 3) : Byte :=
  bs ⟨3*g.val + i.val, by omega⟩

def bytes (gs : Fin 8 → Fin 3 → Byte) (i : Fin 24) : Byte :=
  gs ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩

theorem lanes_quads (cs : Block Sextet) : lanes (quads cs) = cs := by
  funext i
  apply congrArg cs
  apply Fin.ext
  dsimp
  omega

theorem quads_lanes (gs : Fin 8 → Fin 4 → Sextet) : quads (lanes gs) = gs := by
  funext g i
  unfold quads lanes
  congr 1 <;> apply Fin.ext <;> dsimp <;> omega

theorem bytes_triples (bs : Fin 24 → Byte) : bytes (triples bs) = bs := by
  funext i
  apply congrArg bs
  apply Fin.ext
  dsimp
  omega

theorem triples_bytes (gs : Fin 8 → Fin 3 → Byte) : triples (bytes gs) = gs := by
  funext g i
  unfold triples bytes
  congr 1 <;> apply Fin.ext <;> dsimp <;> omega

def pack (cs : Block Sextet) : Fin 24 → Byte := bytes fun g => write (quads cs g)
def unpack (bs : Fin 24 → Byte) : Block Sextet := lanes fun g => read (triples bs g)

theorem unpack_pack (cs : Block Sextet) : unpack (pack cs) = cs := by
  simp only [pack, unpack, triples_bytes, read_write, lanes_quads]

theorem pack_unpack (bs : Fin 24 → Byte) : pack (unpack bs) = bs := by
  simp only [pack, unpack, quads_lanes, write_read, bytes_triples]

end Six

/-- 16, 24 or 32 payload bytes. The shared scale is stored separately. -/
abbrev Bytes (k : Kind) := Fin (4 * k.format.width) → Byte

def packBits : (k : Kind) → Block (Code k.format) → Bytes k
  | .e2m1, cs => (FP4.pack 0 cs).data
  | .e2m3, cs => Six.pack cs
  | .e3m2, cs => Six.pack cs
  | .e4m3, cs => cs
  | .e5m2, cs => cs

def unpackBits : (k : Kind) → Bytes k → Block (Code k.format)
  | .e2m1, bs => FP4.Packed.get ⟨0, bs⟩
  | .e2m3, bs => Six.unpack bs
  | .e3m2, bs => Six.unpack bs
  | .e4m3, bs => bs
  | .e5m2, bs => bs

theorem unpack_pack (k : Kind) (cs : Block (Code k.format)) : unpackBits k (packBits k cs) = cs := by
  cases k with
  | e2m1 => exact funext (FP4.get_pack 0 cs)
  | e2m3 | e3m2 => exact Six.unpack_pack cs
  | e4m3 | e5m2 => rfl

private theorem fp4_pack_unpack (bs : Fin 16 → Byte) :
    (FP4.pack 0 (FP4.Packed.get ⟨0, bs⟩)).data = bs := by
  funext i
  apply Fin.ext
  simp only [FP4.pack, FP4.pair, FP4.Packed.get]
  have he : (⟨2 * i.val / 2, by omega⟩ : Fin 16) = i := by apply Fin.ext; dsimp; omega
  have ho : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 16) = i := by apply Fin.ext; dsimp; omega
  simp only [show 2 * i.val % 2 = 0 by omega, show (2 * i.val + 1) % 2 ≠ 0 by omega,
    ite_true, ite_false, he, ho]
  omega

theorem pack_unpack (k : Kind) (bs : Bytes k) : packBits k (unpackBits k bs) = bs := by
  cases k with
  | e2m1 => exact fp4_pack_unpack bs
  | e2m3 | e3m2 => exact Six.pack_unpack bs
  | e4m3 | e5m2 => rfl

end MX.FP
