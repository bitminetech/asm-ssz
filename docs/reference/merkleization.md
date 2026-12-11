# Merkleization

Hash tree roots of SSZ values.

## Contents

### Functions

- [`ssz_hash_tree_root`](#function-ssz_hash_tree_root): computes the hash tree root of a value.
- [`ssz_hash_pair`](#function-ssz_hash_pair): hashes two tree nodes into their parent.
- [`ssz_value_level`](#function-ssz_value_level): describes the leaves of one value.
- [`ssz_child_level`](#function-ssz_child_level): describes the leaves of the value under one leaf.
- [`ssz_level_leaf`](#function-ssz_level_leaf): gives one leaf.
- [`ssz_level_root`](#function-ssz_level_root): gives the hash tree root of one value.
- [`ssz_subtree_root`](#function-ssz_subtree_root): gives the root of one subtree.
- [`ssz_progressive_root`](#function-ssz_progressive_root): gives the root of a progressive spine.
- [`ssz_active_fields_word`](#function-ssz_active_fields_word): gives the field layout word of a progressive container.

### Types

- [`Root`](#type-root): a Merkle root or tree node.
- [`Level`](#type-level): the leaves of one value.
- [`Range`](#type-range): one subtree of a level.
- [`Work`](#type-work): work area for one level.

## Spec

- Document: [ssz-specs v0.1.0](https://github.com/ethereum/ssz-specs/tree/7bce07ff7d51b1a3c66ff4e2bd3233ac248ede70/src/ssz), the version that consensus-specs v1.7.0-beta.4 pins.
- Section: `hash_tree_root` in `roots.py`, with `layout.py`, `merkleize` and `merkleize_progressive` in `trees.py`, `mix_in`, `length_word` and `active_fields_word` in `mixins.py`, and `chunks.py`.
- Progressive types: [EIP-7916](https://github.com/ethereum/EIPs/blob/875fcf6d084c096195fec170310514444f537133/EIPS/eip-7916.md) (`ProgressiveList`, `ProgressiveBitList`) and [EIP-7495](https://github.com/ethereum/EIPs/blob/875fcf6d084c096195fec170310514444f537133/EIPS/eip-7495.md) (`ProgressiveContainer`), at the commit EthLib cites.
- Data: every byte the functions read or write is public. No function handles secret data.

## Function `ssz_hash_tree_root`

Computes the hash tree root of a value.

### Signature

```
ssz_hash_tree_root(type, value, scratch, root) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | `TypeDescriptor` |
| `value` | input | `Value` |
| `scratch` | scratch | `Scratch` |
| `root` | output | `Root` |

`TypeDescriptor`, `Value` and `Scratch` are in [serialization.md](serialization.md).

### Returns

- `SSZ_OK`: `root` holds the hash tree root.
- `SSZ_BUFFER_TOO_SMALL`: `scratch` is too small.

### Caller must

- Pass a valid `TypeDescriptor` in `type`. It is not checked.
- Pass a valid `Value` of that type in `value`. It is not checked.
- Set the `size` field of `scratch` to its buffer size.
- Keep `root` and `scratch` apart from each other and from the inputs.

### Function does

- Computes `hash_tree_root` as v0.1.0 computes it.
- Packs basic values, byte strings and bit strings into 32 byte chunks.
- Uses the roots of elements and fields for composite values.
- Pads each tree to the next power of two of the type's chunk count.
- Puts the leaves of a progressive list, progressive bit list and progressive container on a progressive spine, as v0.1.0 `merkleize_progressive` does.
- Mixes in the length of each list, byte list, bit list, progressive list and progressive bit list.
- Mixes in the active fields word of each progressive container.
- Hashes with `crypto_sha256` from asm-crypto.
- Ignores what `root` held before.

### Function never

- Writes outside `root`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- `scratch`: the `scratch` bytes of the root `TypeNode`.
- Stack: at most 5792 bytes on x86-64, 6688 on ARM64 and 6752 on RISC-V, `crypto_sha256` included.

### ABI

- Role: L2.
- Symbol: `ssz_hash_tree_root` (`_ssz_hash_tree_root` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `type`, `value`, `scratch`, `root`.

### Reference

- Adapter: [`Ssz.Reference.hashTreeRoot`](../../lean/Reference/SszReference/Reference/Codec.lean#L26).
- EthLib: [`EthLib.Serialization.Ssz.hashTreeRoot`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Codec/Root.lean#L104).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.HashTreeRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_hash_tree_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_hash_tree_root/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_hash_tree_root/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.HashTreeRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_hash_tree_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_hash_tree_root/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_hash_tree_root/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.HashTreeRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_hash_tree_root.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_hash_tree_root/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_hash_tree_root/Statement.lean).

## Function `ssz_hash_pair`

Hashes two tree nodes into their parent.

### Signature

```
ssz_hash_pair(ctx, left, right, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `left` | input | `Root` |
| `right` | input | `Root` |
| `out` | output | `Root` |

`Ctx` is in [serialization.md](serialization.md).

### Returns

- `SSZ_OK`: always.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Keep `out` apart from `ctx` and the `sha` `ByteList`.
- Keep `left` and `right` apart from the `sha` `ByteList`.

### Function does

- Writes SHA-256(`left` || `right`) to `out`.
- Copies `left` and `right` into the `sha` `ByteList` first, so `out` may be `left` or `right`.
- Hashes with `crypto_sha256` from asm-crypto.

### Function never

- Writes outside `out`, the `sha` `ByteList` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 576 bytes on x86-64, 512 on ARM64 and 576 on RISC-V, `crypto_sha256` included.

### ABI

- Role: L0.
- Symbol: `ssz_hash_pair`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `left`, `right`, `out`.

### Reference

- [`Ssz.Reference.hashPair`](../../lean/Reference/SszReference/Reference/HashPair.lean#L12).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.HashPair.spec`](../../lean/Reference/SszReference/Contract/ssz_hash_pair.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_hash_pair/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_hash_pair/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.HashPair.spec`](../../lean/Reference/SszReference/Contract/ssz_hash_pair.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_hash_pair/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_hash_pair/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.HashPair.spec`](../../lean/Reference/SszReference/Contract/ssz_hash_pair.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_hash_pair/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_hash_pair/Statement.lean).

## Function `ssz_value_level`

Describes the leaves of one value at its own tree level.

### Signature

```
ssz_value_level(ctx, node, slot, level) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `node` | input | `TypeNode` |
| `slot` | input | `Slot` |
| `level` | output | `Level` |

`TypeNode` and `Slot` are in [serialization.md](serialization.md).

### Returns

- `SSZ_OK`: always.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Pass a `TypeNode` of that descriptor in `node`.
- Pass a valid `Value` of that type in `slot`.

### Function does

- Writes every field of `level` for the value in `slot`.
- Sets `depth` to ceil(log2(`chunks`)) of `node`. That is `SSZ_DEPTH_SPINE` (64) exactly when `chunks` is `SSZ_CHUNKS_SPINE`.
- Sets `mixin` to `SSZ_MIXIN_LENGTH` for a list, byte list or bit list, with its count in `length`.
- For a progressive container: sets `mode` to `SSZ_MODE_POSITIONS`, `count` to the layout position of its last field plus 1, and `mixin` to `SSZ_MIXIN_ACTIVE_FIELDS`.

### Function never

- Writes outside `level` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 8 bytes on x86-64, the return address, and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `ssz_value_level`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `node`, `slot`, `level`.

### Reference

- [`Ssz.Reference.valueLevel`](../../lean/Reference/SszReference/Reference/Merkle.lean#L50).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.ValueLevel.spec`](../../lean/Reference/SszReference/Contract/ssz_value_level.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_value_level/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_value_level/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.ValueLevel.spec`](../../lean/Reference/SszReference/Contract/ssz_value_level.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_value_level/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_value_level/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.ValueLevel.spec`](../../lean/Reference/SszReference/Contract/ssz_value_level.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_value_level/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_value_level/Statement.lean).

## Function `ssz_child_level`

Describes the leaves of the value under one leaf of a level.

### Signature

```
ssz_child_level(ctx, level, index, child) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `level` | state | `Level` |
| `index` | input | u64 |
| `child` | output | `Level` |

### Returns

- `SSZ_OK`: `child` holds the `Level`.
- `SSZ_PATH_INTO_GAP`: `level` is in `SSZ_MODE_POSITIONS` and no field sits at position `index`. `child` is not written.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Pass a `level` whose mode is not `SSZ_MODE_PACKED`.
- Pass an `index` below `level.count`.
- Keep `child` apart from `level`.

### Function does

- Writes into `child` the `Level` of the element or field at `index`.
- For `SSZ_MODE_VARIABLE`, walks the nested values by their sizes. It starts at `walk_i` when `index` is not below it, else at the first value.
- For `SSZ_MODE_POSITIONS`, finds the field whose layout position is `index`, reading the container's field records in order.
- Updates `walk_i` and `walk_v` of `level` only in `SSZ_MODE_VARIABLE`.

### Function never

- Writes outside `child`, the walk fields of `level` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 104 bytes on x86-64, return address included, and 128 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `ssz_child_level`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `level`, `index`, `child`.

### Reference

- [`Ssz.Reference.childLevel`](../../lean/Reference/SszReference/Reference/Merkle.lean#L73).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.ChildLevel.spec`](../../lean/Reference/SszReference/Contract/ssz_child_level.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_child_level/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_child_level/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.ChildLevel.spec`](../../lean/Reference/SszReference/Contract/ssz_child_level.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_child_level/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_child_level/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.ChildLevel.spec`](../../lean/Reference/SszReference/Contract/ssz_child_level.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_child_level/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_child_level/Statement.lean).

## Function `ssz_level_leaf`

Gives one leaf of a level.

### Signature

```
ssz_level_leaf(ctx, level, index, work, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `level` | state | `Level` |
| `index` | input | u64 |
| `work` | scratch | `Work` |
| `out` | output | `Root` |

### Returns

- `SSZ_OK`: always.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Keep the value and the descriptor apart from the `sha` `ByteList`.
- Pass an `index` below `level.count`.
- When the leaves are child values, give `work` the bytes that a leaf of this level needs (`Work` rules).
- Keep `work` and `out` apart from each other and from `level`.

### Function does

- `SSZ_MODE_PACKED`: writes the 32 data bytes at 32 × `index`, padded with zeros past the data.
- `SSZ_MODE_POSITIONS`, at a position that holds no field: writes 32 zero bytes, as v0.1.0 does for a gap.
- Other modes and positions: writes the hash tree root of the value at `index`.
- Puts the child `Level` at byte 8 of `work`, then the child's `Work`.
- Keeps the `size` field of `work` when the leaves are child values.

### Function never

- Writes outside `out`, `work`, the walk fields of `level`, the `sha` `ByteList` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack of its own frame: 64 bytes on x86-64, return address included, and 96 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `ssz_level_leaf`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `level`, `index`, `work`, `out`.

### Reference

- [`Ssz.Reference.leafRoot`](../../lean/Reference/SszReference/Reference/Merkle.lean#L112).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.LevelLeaf.spec`](../../lean/Reference/SszReference/Contract/ssz_level_leaf.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_level_leaf/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_level_leaf/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.LevelLeaf.spec`](../../lean/Reference/SszReference/Contract/ssz_level_leaf.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_level_leaf/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_level_leaf/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.LevelLeaf.spec`](../../lean/Reference/SszReference/Contract/ssz_level_leaf.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_level_leaf/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_level_leaf/Statement.lean).

## Function `ssz_level_root`

Gives the hash tree root of the value that a level describes.

### Signature

```
ssz_level_root(ctx, level, work, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `level` | state | `Level` |
| `work` | scratch | `Work` |
| `out` | output | `Root` |

### Returns

- `SSZ_OK`: always.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Keep the value and the descriptor apart from the `sha` `ByteList`.
- Pass a `level` that `ssz_value_level` or `ssz_child_level` wrote.
- Give `work` the bytes that this level needs (`Work` rules).
- Keep `work` and `out` apart from each other and from `level`.

### Function does

- Merkleizes the leaves of `level` into a tree of depth `level.depth` when it is below `SSZ_DEPTH_SPINE`.
- Merkleizes the leaves of `level` on a progressive spine with `ssz_progressive_root` when `level.depth` is `SSZ_DEPTH_SPINE`.
- Mixes in `level.length`, as a 32 byte little endian number, when `level.mixin` is `SSZ_MIXIN_LENGTH`.
- Mixes in the active fields word from `ssz_active_fields_word` when `level.mixin` is `SSZ_MIXIN_ACTIVE_FIELDS`.

### Function never

- Writes outside `out`, `work`, the walk fields of `level`, the `sha` `ByteList` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack of its own frame: 112 bytes on x86-64, return address included, and 144 bytes on ARM64 and RISC-V.
- Recursion depth: at most one call for each level of nested types, through `ssz_subtree_root` or `ssz_progressive_root`, and `ssz_level_leaf`.

### ABI

- Role: L0.
- Symbol: `ssz_level_root`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `level`, `work`, `out`.

### Reference

- [`Ssz.Reference.levelRoot`](../../lean/Reference/SszReference/Reference/Merkle.lean#L103).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.LevelRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_level_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_level_root/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_level_root/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.LevelRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_level_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_level_root/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_level_root/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.LevelRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_level_root.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_level_root/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_level_root/Statement.lean).

## Function `ssz_subtree_root`

Gives the root of one subtree of a level.

### Signature

```
ssz_subtree_root(ctx, level, range, work, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `level` | state | `Level` |
| `range` | input | `Range` |
| `work` | scratch | `Work` |
| `out` | output | `Root` |

### Returns

- `SSZ_OK`: always.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Keep the value and the descriptor apart from the `sha` `ByteList`.
- Pass a `level` that `ssz_value_level` or `ssz_child_level` wrote.
- Pass a `range` within the tree of `level` (`Range` rules).
- Give `work` the bytes that this level needs (`Work` rules).
- Keep `work` and `out` apart from each other and from `level`.

### Function does

- Writes the root of the subtree of depth `range.depth` whose first leaf is `range.lo`.
- Treats leaves at and after `level.count` as zero.
- Uses the zero root of each depth for subtrees with no data.
- Keeps one node for each depth, so the work does not grow with the leaf count.
- Keeps the `size` field of `work`.

### Function never

- Writes outside `out`, `work`, the walk fields of `level`, the `sha` `ByteList` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack of its own frame: 128 bytes on every ISA. On x86-64 this includes the return address.

### ABI

- Role: L0.
- Symbol: `ssz_subtree_root`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `level`, `range`, `work`, `out`.

### Reference

- [`Ssz.Reference.subtreeRoot`](../../lean/Reference/SszReference/Reference/Merkle.lean#L116).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.SubtreeRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_subtree_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_subtree_root/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_subtree_root/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.SubtreeRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_subtree_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_subtree_root/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_subtree_root/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.SubtreeRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_subtree_root.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_subtree_root/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_subtree_root/Statement.lean).

## Function `ssz_progressive_root`

Gives the root of a progressive spine, from one level of the spine on.

### Signature

```
ssz_progressive_root(ctx, level, range, work, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `level` | state | `Level` |
| `range` | input | `Range` |
| `work` | scratch | `Work` |
| `out` | output | `Root` |

### Returns

- `SSZ_OK`: always.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Keep the value and the descriptor apart from the `sha` `ByteList`.
- Pass a `level` that `ssz_value_level` or `ssz_child_level` wrote, with `depth` `SSZ_DEPTH_SPINE`.
- Pass a `range` that names one level of the spine: `depth` is 2k for some k from 0 to 32, and `lo` is (4^k − 1) / 3.
- Give `work` the bytes that this level needs (`Work` rules).
- Keep `work` and `out` apart from each other and from `level`.

### Function does

- Writes v0.1.0 `merkleize_progressive` of the leaves from `range.lo` on, with 2^`range.depth` leaves in its first subtree.
- Writes 32 zero bytes when `range.lo` is at or after `level.count`.
- Otherwise hashes the root of each subtree, from `ssz_subtree_root`, on the left of the spine after it, on the right.
- Gives spine level k + 1 the 4^(k + 1) leaves after the 4^k leaves of level k.
- Ends the spine with 32 zero bytes after the last subtree that holds data.
- Keeps the `size` field of `work`.

### Function never

- Writes outside `out`, `work`, the walk fields of `level`, the `sha` `ByteList` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Subtrees: at most 33, since `level.count` is below 2^64.
- Stack of its own frame: 128 bytes on x86-64, return address included, and 144 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `ssz_progressive_root`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `level`, `range`, `work`, `out`.

### Reference

- EthLib: [`EthLib.Serialization.Ssz.progressiveRoot`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Merkle/Merkleize.lean#L154).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.ProgressiveRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_progressive_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_progressive_root/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_progressive_root/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.ProgressiveRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_progressive_root.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_progressive_root/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_progressive_root/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.ProgressiveRoot.spec`](../../lean/Reference/SszReference/Contract/ssz_progressive_root.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_progressive_root/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_progressive_root/Statement.lean).

## Function `ssz_active_fields_word`

Gives the active fields word that a progressive container mixes into its root.

### Signature

```
ssz_active_fields_word(ctx, node, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `node` | input | `TypeNode` |
| `out` | output | `Root` |

### Returns

- `SSZ_OK`: always.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Pass the `TypeNode` of a progressive container of that descriptor in `node`.
- Keep `out` apart from `ctx` and the descriptor.

### Function does

- Writes 32 bytes: bit p mod 8 of byte p / 8 is 1 when a field sits at layout position p, and 0 otherwise.
- Reads the layout position of each field from its `flags` (`TypeField` rules).
- Gives v0.1.0 `active_fields_word` of the container's `ACTIVE_FIELDS`.

### Function never

- Writes outside `out` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 8 bytes on x86-64, the return address, and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `ssz_active_fields_word`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `node`, `out`.

### Reference

- EthLib: [`EthLib.Serialization.Ssz.activeFieldsWord`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Merkle/Tree.lean#L238).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.ActiveFieldsWord.spec`](../../lean/Reference/SszReference/Contract/ssz_active_fields_word.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_active_fields_word/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_active_fields_word/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.ActiveFieldsWord.spec`](../../lean/Reference/SszReference/Contract/ssz_active_fields_word.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_active_fields_word/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_active_fields_word/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.ActiveFieldsWord.spec`](../../lean/Reference/SszReference/Contract/ssz_active_fields_word.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_active_fields_word/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_active_fields_word/Statement.lean).

## Type `Root`

A Merkle root or tree node.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `bytes` | 32 bytes | The root |

### Rules

- 32 bytes.
- The buffer starts at a multiple of 8.

## Type `Level`

The leaves of one value at its own tree level.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `mode` | u64 | One of the `SSZ_MODE_*` constants |
| 8 | `count` | u64 | Leaves that hold data |
| 16 | `a` | u64 | Packed: address of the data. Fixed or variable: element `TypeNode`. Fields: container `TypeNode`. |
| 24 | `b` | u64 | Packed: data length in bytes. Fixed or variable: address of the first element. Fields: address of the container value. |
| 32 | `c` | u64 | Fixed: element stride |
| 40 | `depth` | u64 | Tree depth: ceil(log2(`chunks`)). `SSZ_DEPTH_SPINE` (64) when the leaves go on a progressive spine. |
| 48 | `mixin` | u64 | One of the `SSZ_MIXIN_*` constants |
| 56 | `length` | u64 | The length that it mixes in |
| 64 | `walk_i` | u64 | Variable: index of the value at `walk_v` |
| 72 | `walk_v` | u64 | Variable: address of that value |

### Rules

- 96 bytes.
- `SSZ_MODE_PACKED`: the leaves are 32 byte chunks of the data.
- `SSZ_MODE_FIXED`: the leaves are the roots of fixed size elements.
- `SSZ_MODE_VARIABLE`: the leaves are the roots of nested values.
- `SSZ_MODE_FIELDS`: the leaves are the roots of the container fields.
- `SSZ_MODE_POSITIONS`: the leaves are the layout positions of a progressive container. `a` and `b` are as in `SSZ_MODE_FIELDS`. A position that holds no field is a zero leaf.
- `SSZ_MIXIN_NONE` (0): the root mixes in nothing.
- `SSZ_MIXIN_LENGTH` (1): the root mixes in `length`.
- `SSZ_MIXIN_ACTIVE_FIELDS` (2): the root mixes in the active fields word of the container `a`.
- Spine level k holds the 4^k leaves from (4^k − 1) / 3 on, in a subtree of depth 2k.

## Type `Range`

One subtree of a level.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `lo` | u64 | Index of the first leaf |
| 8 | `depth` | u64 | Depth of the subtree |

### Rules

- 16 bytes.
- `depth` is at most 64.
- In a level whose depth is below `SSZ_DEPTH_SPINE`: `lo` is a multiple of 2 to the power `depth`, and `depth` is at most the depth of the level.
- In a level whose depth is `SSZ_DEPTH_SPINE`: the range lies inside one spine level k. `depth` is at most 2k, and `lo` − (4^k − 1) / 3 is a multiple of 2 to the power `depth`.

## Type `Work`

Work area for one level.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the work area, this field included |

### Rules

- Starts at a multiple of 8.
- Ends below address 2^64.
- `ssz_subtree_root` puts one node for each depth from 0 to `depth` at byte 8, then one more node.
- When the leaves are child values, the `Work` of a leaf follows.
- Needs 8 + 32 × (`depth` + 2) bytes. A spine level has `depth` 64, the deepest spine subtree.
- Needs 8 + 96 more bytes, plus the most that a child needs, when the leaves are child values.
- The descriptor builder adds this up into the `scratch` field of each `TypeNode`.

## Test vectors

- The roots of the `ssz_static` cases, the ssz-specs valid cases and the generated accepted cases in [serialization.md](serialization.md#test-vectors), progressive types included.

## Results

<!-- CI generates the tick table for each function here. -->

### `ssz_hash_tree_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_hash_pair`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_value_level`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_child_level`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_level_leaf`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_level_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_subtree_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_progressive_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_active_fields_word`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
