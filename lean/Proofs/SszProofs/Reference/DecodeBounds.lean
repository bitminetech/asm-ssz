import SszProofs.Reference.DecodeEntry
import SszProofs.Reference.MerkleWalkBits

/-!
No-wrap facts of the decode walk in 64 bits.

The walk computes in `Nat`; the assembly in u64 registers. Each comparison the walk
makes as `e < a + n` the assembly makes as `(a + n) mod 2^64 > e` (`add`, `cmp`, `b.hi`).

Safe, under the contract entry:
- `cmp_nowrap`: the u64 comparison is the `Nat` one whenever `a + n < 2^64`.
- `pos_lt`: a call the walk accepts leaves `cursor.pos ≤ ctx.end < 2^64`.
- `bits_bytes_nowrap`: the bit list byte count `(bits + 7) / 8` (bits ≤ `length` by the
  LIMIT check, `length ≤ 2^64 − 8` by `BitLengthFits`).
- `offsets_nowrap`: a list's offset table `4 × (o / 4) ≤ o < 2^32`.
- `partref_nowrap`, `round8_nowrap`: `next − b` and `next + ROUND8(n)` when the parts
  lie in the value region and the value ends below 2^64 (write pass).
- `stores_in_image`: every store of an accepted call lands inside its images, so a value
  region that fits below 2^64 holds every store address.

Wrap places (`*_wrap_example`; see the report):
- W1, label 10 (and the fixed fields of label 41 that reach it): `pos + ssz_size`.
  `scope = ssz_size` there, and a fixed-size field's `ssz_size` is not bounded by the
  encoding, so the sum can pass 2^64. Then `b.hi` does not refuse: the assembly
  accepts or refuses with another code where the reference refuses `TRUNCATED`.
- W2, labels 45 and 62: `pos + 4` when `pos ≥ 2^64 − 4`.
- W3, label 60: `4 × length` for a vector of variable-size elements with
  `length ≥ 2^62`.
- W4, label 50: `mem_size × count` (and its ROUND8) in the measure pass, where no
  value region bounds the part.
`sub_form` is the check without a sum: `e − a < n` (no wrap, `a ≤ e`) is `e < a + n`.
-/
namespace Ssz.Proofs.Reference.DecodeBounds

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry

/-! ## Safe -/

/-- With no wrap, the u64 comparison is the walk's. -/
theorem cmp_nowrap (a n e : Nat) (h : a + n < 2 ^ 64) : (e < (a + n) % 2 ^ 64) ↔ (e < a + n) := by
  rw [Nat.mod_eq_of_lt h]

/-- The check as a difference: no sum, no wrap (`a ≤ e`). -/
theorem sub_form (a n e : Nat) (h : a ≤ e) : (e - a < n) ↔ (e < a + n) := by omega

/-- A call the walk accepts leaves `cursor.pos` at or below `ctx.end`, a u64. -/
theorem pos_lt (D : Descriptor) (m : Memory) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (e F i : Nat) (s : SlotRef) (scope : Nat) (st st' : DState) (h : WEntry D e i s st)
    (hF : needW D i s ≤ F) (hw : decWalk D m e F i s scope st = .ok st') (he : e < 2 ^ 64) : st'.pos < 2 ^ 64 := by
  have := pos_le_of_walk D m hN hE e F i s scope st st' h hF hw
  omega

/-- Label 33: the bytes of a bit list's bits. -/
theorem bits_bytes_nowrap (D : Descriptor) (hb : D.BitLengthFits) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitList) (bits : Nat) (hbits : bits ≤ n.length) :
    bits + 7 < 2 ^ 64 ∧ (bits + 7) / 8 < 2 ^ 61 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.bits_nowrap D hb i n hn (Or.inr hk) bits hbits

/-- Label 62: a list's offset table, `count = o / 4` with `o` a u32. -/
theorem offsets_nowrap (o : Nat) (ho : o < 2 ^ 32) : 4 * (o / 4) ≤ o ∧ 4 * (o / 4) < 2 ^ 64 := by omega

/-- `WRITE_PARTREF`: the offset `next − b` with `b ≤ next`, both u64. -/
theorem partref_nowrap (nx b : Nat) (h : b ≤ nx) (hn : nx < 2 ^ 64) : nx - b < 2 ^ 64 ∧ b + (nx - b) = nx := by omega

/-- `ROUND8` and the new `cursor.next`: a part of `n` bytes at `next` (a multiple of 8) in a
value that ends, padding included, at `vend ≤ 2^64 − 1`. -/
theorem round8_nowrap (nx n vend : Nat) (h8 : nx % 8 = 0) (hin : nx + roundUp8 n ≤ vend) (hv : vend < 2 ^ 64) :
    n + 7 < 2 ^ 64 ∧ nx + roundUp8 n < 2 ^ 64 := by
  unfold roundUp8 at *; omega

/-- Every store of a list that realizes an image lands inside the image. -/
theorem stores_in_image (ws : List (Nat × ByteArray)) (a : Nat) (img : Image)
    (hI : img.written.size = img.bytes.size) (hR : Realizes ws (imgT a img)) (p : Nat)
    (hp : lastStore ws p ≠ none) : a ≤ p ∧ p < a + img.size := by
  rw [hR p] at hp
  by_cases h1 : a ≤ p
  · refine ⟨h1, Classical.byContradiction fun h2 => hp (imgT_ge img hI a p (by omega))⟩
  · exact absurd (imgT_lt img a p (by omega)) hp

/-! ## Wrap places -/

/-- W1, label 10: `pos + ssz_size` wraps. A `Container { f : ByteVector[2^63] }` root (no
early count check for a container root), the encoding of 16 bytes at `2^63 + 16`: the
leaf's `TRUNCATED` check passes in u64 and fails in `Nat`. -/
theorem label10_wrap_example :
    let pos := 2 ^ 63 + 16
    let e := 2 ^ 63 + 32
    let n := 2 ^ 63
    pos ≤ e ∧ e < 2 ^ 64 ∧ n < 2 ^ 64 ∧ ¬(e < (pos + n) % 2 ^ 64) ∧ e < pos + n := by
  decide

/-- W2, labels 45 and 62: `pos + 4` wraps at the top of the address space. -/
theorem offset4_wrap_example :
    let pos := 2 ^ 64 - 2
    let e := 2 ^ 64 - 1
    pos ≤ e ∧ ¬(e < (pos + 4) % 2 ^ 64) ∧ e < pos + 4 := by
  decide

/-- W3, label 60: `4 × length` wraps for a vector of `2^62` variable-size elements, so
`scope < 4 × length` is not refused. -/
theorem table4_wrap_example :
    let len := 2 ^ 62
    let scope := 8
    ¬(scope < (4 * len) % 2 ^ 64) ∧ scope < 4 * len := by
  decide

/-- W4, label 50 (measure pass): `mem_size × count` wraps, so `cursor.next` and the measured
size come out small. `mem_size` 16, `ssz_size` 9 (a container of a `Uint8` and a
`Uint64`), `count` `2^60` (an encoding of `9 × 2^60 < 2^64` bytes). -/
theorem mul_wrap_example :
    let mem := 16
    let count := 2 ^ 60
    9 * count < 2 ^ 64 ∧ (mem * count) % 2 ^ 64 = 0 ∧ 0 < mem * count := by
  decide

end Ssz.Proofs.Reference.DecodeBounds
