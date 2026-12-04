import SszReference.Reference.ValueLevelWalk

/-!
Branch-level references of `ssz_level_leaf` and `ssz_level_root` (asm/core/arm64/ssz.s;
the x86-64 and RISC-V files run the same steps).

`ssz_level_leaf(ctx, level, index, work, out)`:
- `mode` = `SSZ_MODE_PACKED` (0): `out` := 32 zero bytes, then `n` bytes are copied one
  by one from `a + 32 × index`, `n` = `b − 32 × index` when that is below 32, else 32
  (`packedLeafWalk`). The walk fields of `level` are not touched.
- any other mode: `ssz_child_level(level, index)` writes the child `Level` at
  `work + 8` and moves the walk fields; the child work starts at `work + 8 + 96`, its
  size field := `work.size − (8 + 96)`; then `ssz_level_root(child, child work, out)`
  (`leafWalk`).
The status is `SSZ_OK`; the status of the callees is not tested.

`ssz_level_root(ctx, level, work, out)`:
- `ssz_subtree_root(level, (0, level.depth), work, out)`;
- when `mixin` ≠ 0: the 32 bytes `length` (u64, little-endian) then 24 zero bytes on
  the stack, and `out` := `ssz_hash_pair(out, those bytes)` (`levelRootWalk`).
The status is `SSZ_OK`.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- The byte count the copy loop of a packed leaf copies: `b − 32 × index`, capped at 32. -/
def packedCopyCount (L : Level) (index : Nat) : Nat :=
  if L.b - 32 * index < 32 then L.b - 32 * index else 32

/-- The packed leaf as the assembly writes it: byte `t` is the data byte
`a + 32 × index + t` for `t` below the copy count, else 0. -/
def packedLeafWalk (m : Memory) (L : Level) (index : Nat) : ByteArray :=
  ⟨((List.range 32).map fun t =>
    if t < packedCopyCount L index then byteAt m (L.a + 32 * index + t) else 0).toArray⟩

/-- Branch-level reference of `ssz_level_leaf` with nesting `fuel`. -/
def leafWalk (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index : Nat) : ByteArray :=
  if L.mode = modePacked then packedLeafWalk m L index
  else levelRoot D m fuel (childLevelWalk D m L index).1

/-- The walk fields of `level` after `ssz_level_leaf`. -/
def leafWalkFields (D : Descriptor) (m : Memory) (L : Level) (index : Nat) : Nat × Nat :=
  if L.mode = modePacked then (L.walkI, L.walkV) else (childLevelWalk D m L index).2

/-- The child `Level` of `ssz_level_leaf`: at `work + 8`. -/
def leafChildLevelAt (work : Nat) : Nat := work + 8

/-- The child work of `ssz_level_leaf`: after the child `Level`. -/
def leafChildWorkAt (work : Nat) : Nat := work + 8 + levelSize

/-- The child work's size field, as the assembly writes it. -/
def leafChildWorkSize (size : Nat) : Nat := size - (8 + levelSize)

/-- The 32 bytes `ssz_level_root` hashes in: the u64 `length`, little-endian, then 24 zero bytes. -/
def mixinBytes (length : Nat) : ByteArray :=
  ⟨((List.range 32).map fun t => if t < 8 then UInt8.ofNat (length / 256 ^ t) else 0).toArray⟩

/-- Branch-level reference of `ssz_level_root`, over the `ssz_subtree_root` results
`sub lo depth`. -/
def levelRootWalk (sub : Nat → Nat → ByteArray) (L : Level) : ByteArray :=
  let r := sub 0 L.depth
  if L.mixin ≠ 0 then hashPair r (mixinBytes L.length) else r

end Ssz.Reference
