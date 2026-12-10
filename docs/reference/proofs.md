# Generalized indices and proofs

Merkle proofs of tree nodes.

## Contents

### Functions

- [`ssz_get_generalized_index`](#function-ssz_get_generalized_index): finds the tree node that a path names.
- [`ssz_build_proof`](#function-ssz_build_proof): builds the Merkle branch for one tree node.
- [`ssz_verify_merkle_proof`](#function-ssz_verify_merkle_proof): checks that a leaf and its branch rebuild a root.

### Types

- [`Path`](#type-path): a list of steps from the root of a type.
- [`GeneralizedIndex`](#type-generalizedindex): the position of one tree node.
- [`Branch`](#type-branch): a list of tree nodes.

## Spec

- Document: [ssz-specs v0.1.0](https://github.com/ethereum/ssz-specs/tree/7bce07ff7d51b1a3c66ff4e2bd3233ac248ede70/src/ssz), the version that consensus-specs v1.7.0-beta.4 pins.
- Section: `get_generalized_index` in `paths.py`, `gindex.py` (with `progressive_chunk_gindex`), `build_proof` and `node_root` in `proofs.py`, and `verify_merkle_proof` and `calculate_merkle_root` in `verification.py`.
- consensus-specs calls them `get_generalized_index`, `compute_merkle_proof` and `is_valid_merkle_branch`.
- `is_valid_merkle_branch` takes a depth and an index in place of a generalized index. The generalized index is 2 to the power `depth`, plus `index`.
- Data: every byte the functions read or write is public. No function handles secret data.

## Function `ssz_get_generalized_index`

Finds the generalized index of the tree node that a path names.

### Signature

```
ssz_get_generalized_index(type, path, gindex) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | `TypeDescriptor` |
| `path` | input | `Path` |
| `gindex` | output | `GeneralizedIndex` |

`TypeDescriptor` is in [serialization.md](serialization.md).

### Returns

- `SSZ_OK`: `gindex` holds the index.
- A path refusal constant from [include/ssz.inc](../../include/ssz.inc): a step breaks a v0.1.0 rule. It names the first fault that v0.1.0 raises.
- `SSZ_GINDEX_TOO_LARGE`: every step is valid, but the index needs more than 64 bits.

### Caller must

- Pass a valid `TypeDescriptor` in `type`. It is not checked.
- Pass a valid `Path` header in `path`. The steps in it can be anything.
- Keep `gindex` apart from the inputs.

### Function does

- Walks `path` from the root of the type, as v0.1.0 `get_generalized_index` walks it.
- Places chunk c of a progressive type as v0.1.0 `progressive_chunk_gindex` does: one level down for the mixed in word, then k right turns, a left turn, and the 2k low bits of c − (4^k − 1) / 3, for the spine level k that holds c.
- Takes the chunk of a step into a progressive container from the layout position of that field.
- Accepts any position in a progressive list or progressive bit list, since they have no limit.
- Takes `SSZ_STEP_ACTIVE_FIELDS` only as the last step, and only in a progressive container.
- Writes the index of the node it reaches.

### Function never

- Reads outside the `Path` header and its `count` steps.
- Writes outside `gindex` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack: 96 bytes on x86-64, return address included, 0 bytes on ARM64 and 96 bytes on RISC-V.

### ABI

- Role: L2.
- Symbol: `ssz_get_generalized_index` (`_ssz_get_generalized_index` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `type`, `path`, `gindex`.

### Reference

- Adapter: [`Ssz.Reference.getGeneralizedIndex`](../../lean/Reference/SszReference/Reference/GetGeneralizedIndex.lean#L23).
- EthLib: [`EthLib.Serialization.Ssz.getGeneralizedIndex`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Type/Paths.lean#L247).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.GetGeneralizedIndex.spec`](../../lean/Reference/SszReference/Contract/ssz_get_generalized_index.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_get_generalized_index/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_get_generalized_index/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.GetGeneralizedIndex.spec`](../../lean/Reference/SszReference/Contract/ssz_get_generalized_index.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_get_generalized_index/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_get_generalized_index/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.GetGeneralizedIndex.spec`](../../lean/Reference/SszReference/Contract/ssz_get_generalized_index.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_get_generalized_index/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_get_generalized_index/Statement.lean).

## Function `ssz_build_proof`

Builds the Merkle branch for one tree node of a value.

### Signature

```
ssz_build_proof(type, value, gindex, scratch, branch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | `TypeDescriptor` |
| `value` | input | `Value` |
| `gindex` | input | `GeneralizedIndex` |
| `scratch` | scratch | `Scratch` |
| `branch` | output | `Branch` |

`TypeDescriptor`, `Value` and `Scratch` are in [serialization.md](serialization.md).

### Returns

- `SSZ_OK`: `branch` holds the branch.
- `SSZ_NOT_A_GINDEX`: the index is 0.
- `SSZ_ROOT_HAS_NO_BRANCH`: the index is 1.
- A proof refusal constant from [include/ssz.inc](../../include/ssz.inc): the value's tree does not reach `gindex`. It names the first fault that v0.1.0 raises.
- `SSZ_BUFFER_TOO_SMALL`: `branch` or `scratch` is too small. `branch` is then invalid.

### Caller must

- Pass a valid `TypeDescriptor` in `type`. It is not checked.
- Pass a valid `Value` of that type in `value`. It is not checked.
- Pass a `GeneralizedIndex` in `gindex`. Its index can be anything.
- Set the `size` field of `branch` and of `scratch` to their buffer sizes.
- Keep `branch` and `scratch` apart from each other and from the inputs.

### Function does

- Checks the index for 0 and 1, then `scratch`, then the path, then `branch`.
- Builds the branch as v0.1.0 `build_proof` builds it.
- Writes the sibling of each node on the path, from the node up to the root.
- Reads each sibling with v0.1.0 `node_root`.
- On a progressive spine, turns left into the subtree of the current spine level and right to the next spine level.
- Gives a sibling range whose first leaf is past 2^64 − 1 the zero root of its depth, without a call.
- Treats the rest of the spine after a level of depth 64 as 32 zero bytes, since that level has no next level.
- Refuses with `SSZ_PATH_PAST_SPINE` a path that turns again at a spine level whose first leaf is at or after the leaf count.
- Refuses with `SSZ_PATH_INTO_GAP` a path into a layout position of a progressive container that holds no field.
- Uses `ssz_progressive_root` for a sibling that is the rest of a spine, and `ssz_active_fields_word` for the word a progressive container mixes in.
- Sets `offset` of `branch` to 24 and `count` to the number of nodes.
- Keeps the `size` field of `branch`.
- Hashes with `crypto_sha256` from asm-crypto.

### Function never

- Writes outside `branch`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- `branch`: 24 + 32 × floor(log2(index)) bytes.
- `scratch`: the `scratch` bytes of the root `TypeNode`.
- Stack: at most 5792 bytes on x86-64, 6624 on ARM64 and 6688 on RISC-V, `crypto_sha256` included.

### ABI

- Role: L2.
- Symbol: `ssz_build_proof` (`_ssz_build_proof` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `type`, `value`, `gindex`, `scratch`, `branch`.

### Reference

- Adapter: [`Ssz.Reference.buildProof`](../../lean/Reference/SszReference/Reference/Codec.lean#L32).
- EthLib: [`EthLib.Serialization.Ssz.buildProof`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Codec/Proof.lean#L158).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.BuildProof.spec`](../../lean/Reference/SszReference/Contract/ssz_build_proof.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_build_proof/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_build_proof/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.BuildProof.spec`](../../lean/Reference/SszReference/Contract/ssz_build_proof.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_build_proof/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_build_proof/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.BuildProof.spec`](../../lean/Reference/SszReference/Contract/ssz_build_proof.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_build_proof/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_build_proof/Statement.lean).

## Function `ssz_verify_merkle_proof`

Checks that a leaf and its branch rebuild a root.

### Signature

```
ssz_verify_merkle_proof(leaf, branch, gindex, root, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `leaf` | input | `Root` |
| `branch` | input | `Branch` |
| `gindex` | input | `GeneralizedIndex` |
| `root` | input | `Root` |
| `valid` | output | u64 |

`Root` is in [merkleization.md](merkleization.md).

### Returns

- `SSZ_OK`: `valid` holds the result.
- `SSZ_NOT_A_GINDEX`: the index is 0.
- `SSZ_ROOT_HAS_NO_BRANCH`: the index is 1.
- `SSZ_BRANCH_LENGTH`: `branch` does not hold floor(log2(index)) nodes.
- After any status other than `SSZ_OK`, `valid` is not written.

### Caller must

- Pass a valid `Branch` header in `branch`. The nodes in it can be anything.
- Keep `valid` apart from the inputs.

### Function does

- Checks the index, then the branch length, in the order v0.1.0 `calculate_merkle_root` checks them.
- Rebuilds the root from `leaf` and `branch`, as v0.1.0 `calculate_merkle_root` does.
- Puts each branch node on the left when the matching bit of the index is 1, counting bits from the leaf.
- Writes 1 to `valid` when the rebuilt root equals `root`, and 0 when it does not.
- Hashes with `crypto_sha256` from asm-crypto.

### Function never

- Reads outside `leaf`, `gindex`, `root`, the `Branch` header and its `count` nodes.
- Writes outside `valid` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Hashes: floor(log2(index)) calls of `crypto_sha256`, on 64 bytes each.
- Stack: 704 bytes on x86-64, 640 on ARM64 and 704 on RISC-V, `crypto_sha256` included.

### ABI

- Role: L2.
- Symbol: `ssz_verify_merkle_proof` (`_ssz_verify_merkle_proof` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `leaf`, `branch`, `gindex`, `root`, `valid`.

### Reference

- Adapter: [`Ssz.Reference.verifyMerkleProof`](../../lean/Reference/SszReference/Reference/VerifyMerkleProof.lean#L11).
- EthLib: [`EthLib.Serialization.Ssz.verifyMerkleProof`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Merkle/Verify.lean#L74).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.VerifyMerkleProof.spec`](../../lean/Reference/SszReference/Contract/ssz_verify_merkle_proof.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_verify_merkle_proof/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_verify_merkle_proof/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.VerifyMerkleProof.spec`](../../lean/Reference/SszReference/Contract/ssz_verify_merkle_proof.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_verify_merkle_proof/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_verify_merkle_proof/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.VerifyMerkleProof.spec`](../../lean/Reference/SszReference/Contract/ssz_verify_merkle_proof.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_verify_merkle_proof/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_verify_merkle_proof/Statement.lean).

## Type `Path`

A list of steps from the root of a type.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the steps start, from the buffer start |
| 16 | `count` | u64 | Number of steps |

### Rules

- Each step is a u64.
- A step is a field index in a container, a position in a vector or list, `SSZ_STEP_LENGTH` for the length that a list mixes in (`"__len__"` in the spec), or `SSZ_STEP_ACTIVE_FIELDS` for the field layout that a progressive container mixes in (`"__active_fields__"` in the spec).
- A field index in a progressive container counts its fields in order, not its layout positions.
- No position step is 2^64 − 2 or 2^64 − 1: those values are the two named steps.
- The caller turns field names into field indices.
- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- `offset + 8 × count` is at most `size`.

## Type `GeneralizedIndex`

The position of one tree node.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `index` | u64 | The generalized index |

### Rules

- Index 1 is the root.
- The buffer starts at a multiple of 8.

## Type `Branch`

A list of tree nodes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the nodes start, from the buffer start |
| 16 | `count` | u64 | Number of nodes |

### Rules

- Each node is a `Root` from [merkleization.md](merkleization.md).
- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- `offset + 32 × count` is at most `size`.

## Test vectors

- Proofs: consensus-specs v1.7.0-beta.4, `merkle_proof/single_merkle_proof` and `light_client/single_merkle_proof` tests, phase0 to gloas, mainnet and minimal presets, from the archives in [serialization.md](serialization.md#test-vectors).
  - Check: the Python spec's `compute_merkle_proof` gives the same branch.
- Generalized indices: the constant tables at [consensus-specs@aa16bb4](https://github.com/ethereum/consensus-specs/tree/aa16bb4c156184e9548a997d53efaf2a228a6304). Each row states a path and its index.
  - Files: `specs/altair/light-client/sync-protocol.md`, `specs/capella/light-client/sync-protocol.md`, `specs/electra/light-client/sync-protocol.md`, `specs/gloas/light-client/sync-protocol.md`.
  - Check: the Python spec's `get_generalized_index` gives the stated index.
- Verification: each proof case above with the root of its object, and 9 changed copies of it.
  - Changes: the leaf, the root, the first node or the last node changed; the sibling index; one node missing or extra; index 1; index 0.
  - Expected results: ssz-specs v0.1.0 `verify_merkle_proof`.
- Generated paths: random walks from every type in the `ssz_static` tests and the small types in [tests/generator/refusals.py](../../tests/generator/refusals.py), valid and not.
  - Expected results: ssz-specs v0.1.0 `get_generalized_index`. An index of 64 bits or more expects `SSZ_GINDEX_TOO_LARGE`.
  - Every path refusal constant has cases.
  - Progressive paths: every one step path and many two step paths from each small progressive type, with `SSZ_STEP_LENGTH`, `SSZ_STEP_ACTIVE_FIELDS`, steps past the field count and positions up to 2^64 − 3.
- Generated proofs: index 0, index 1 and random generalized indices into each proof object and into values of the small types.
  - Expected results: ssz-specs v0.1.0 `build_proof`.
  - Every proof refusal constant has cases, `SSZ_PATH_PAST_SPINE` included.
  - Progressive proofs: indices into the spine nodes, the level subtrees, the gaps, past the spine, the mixed in word and the packed data, for lists with 0 to 86 leaves, bit lists and progressive containers, and for the gloas proof objects.

## Results

<!-- CI generates the tick table for each function here. -->

### `ssz_get_generalized_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_build_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_verify_merkle_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
