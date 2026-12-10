# Serialization

SSZ types, encode and decode.

## Contents

### Functions

- [`ssz_serialize`](#function-ssz_serialize): writes the SSZ encoding of a value.
- [`ssz_serialize_size`](#function-ssz_serialize_size): gives the buffer size that `ssz_serialize` needs.
- [`ssz_deserialize`](#function-ssz_deserialize): reads an SSZ encoding into a value.
- [`ssz_deserialize_size`](#function-ssz_deserialize_size): gives the buffer size that `ssz_deserialize` needs.
- [`ssz_encode_value`](#function-ssz_encode_value): appends the encoding of one value.
- [`ssz_decode_value`](#function-ssz_decode_value): decodes one value.

### Types

- [`Value`](#type-value): an SSZ value in memory.
- [`PartRef`](#type-partref): where the entries of a variable size field are.
- [`TypeDescriptor`](#type-typedescriptor): describes one SSZ type.
- [`TypeNode`](#type-typenode): one type inside a descriptor.
- [`TypeField`](#type-typefield): one container field inside a descriptor.
- [`ByteList`](#type-bytelist): a byte string with a header.
- [`Scratch`](#type-scratch): workspace for one call.
- [`Ctx`](#type-ctx): shared values for one call.
- [`Slot`](#type-slot): where one value is.
- [`Cursor`](#type-cursor): where the next byte goes or comes from.

## Spec

- Document: [ssz-specs v0.1.0](https://github.com/ethereum/ssz-specs/tree/7bce07ff7d51b1a3c66ff4e2bd3233ac248ede70/src/ssz), the version that consensus-specs v1.7.0-beta.4 pins.
- Section: the `serialize` and `deserialize` methods in `uint.py`, `boolean.py`, `byte_arrays.py`, `bitfields.py`, `collections.py` and `container.py`, with `offsets.py`.
- Progressive types: a `ProgressiveList` encodes as a `List`, a `ProgressiveBitList` as a `BitList` and a `ProgressiveContainer` as a `Container` of its fields ([EIP-7916](https://github.com/ethereum/EIPs/blob/875fcf6d084c096195fec170310514444f537133/EIPS/eip-7916.md), [EIP-7495](https://github.com/ethereum/EIPs/blob/875fcf6d084c096195fec170310514444f537133/EIPS/eip-7495.md)). A progressive list or bit list has no limit.
- Reference for progressive types: ssz-specs v0.1.0 has none, so the Lean reference extends it locally. `ProgressiveList` follows the `List` rule and `ProgressiveBitList` the `BitList` rule, both without a limit, and `ProgressiveContainer` the `Container` rule, as the two EIPs serialize them. Encoder: [V010Encode.lean](../../lean/Reference/SszReference/Reference/V010Encode.lean#L66). Decoder: [V010.lean](../../lean/Reference/SszReference/Reference/V010.lean#L87).
- Data: every byte the functions read or write is public. No function handles secret data.

## Function `ssz_serialize`

Writes the SSZ encoding of a value.

### Signature

```
ssz_serialize(type, value, scratch, serialized) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | `TypeDescriptor` |
| `value` | input | `Value` |
| `scratch` | scratch | `Scratch` |
| `serialized` | output | `ByteList` |

### Returns

- `SSZ_OK`: `serialized` holds the encoding.
- `SSZ_BUFFER_TOO_SMALL`: `serialized` or `scratch` is too small. `serialized` is then invalid.
- `SSZ_RANGE`: `scratch` is large enough and an offset in the encoding is 2^32 or more. v0.1.0 raises `RANGE` for this value.
- `SSZ_RANGE` comes before the size check of `serialized`.

### Caller must

- Pass a valid `TypeDescriptor` in `type`. It is not checked.
- Pass a valid `Value` of that type in `value`. It is not checked.
- Set the `size` field of `serialized` and of `scratch` to their buffer sizes.
- Keep `serialized` and `scratch` apart from each other and from the inputs.

### Function does

- Writes the encoding that v0.1.0 `encode_bytes` gives.
- Sets `offset` of `serialized` to 24 and `count` to the encoding length.
- Keeps the `size` field of `serialized`.

### Function never

- Writes outside `serialized`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- `serialized`: the size that `ssz_serialize_size` gives.
- `scratch`: the `scratch` bytes of the root `TypeNode`.
- Stack: at most 1840 bytes on x86-64, 1872 on ARM64 and 1872 on RISC-V.

### ABI

- Role: L2.
- Symbol: `ssz_serialize` (`_ssz_serialize` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `type`, `value`, `scratch`, `serialized`.

### Reference

- [`Ssz.Reference.serialize`](../../lean/Reference/SszReference/Reference/Codec.lean#L22), on the v0.1.0 encoder [`Ssz.Reference.V010Encode.serialize`](../../lean/Reference/SszReference/Reference/V010Encode.lean#L66).
- EthLib: [`EthLib.Serialization.Ssz.serialize`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Codec/Serialize.lean#L148), which gives the same bytes for every encoding shorter than 2^32 bytes: [`serialize_agrees`](../../lean/Proofs/SszProofs/Reference/V010EncodeAgree.lean#L45).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.Serialize.spec`](../../lean/Reference/SszReference/Contract/ssz_serialize.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_serialize/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_serialize/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.Serialize.spec`](../../lean/Reference/SszReference/Contract/ssz_serialize.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_serialize/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_serialize/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.Serialize.spec`](../../lean/Reference/SszReference/Contract/ssz_serialize.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_serialize/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_serialize/Statement.lean).

## Function `ssz_serialize_size`

Gives the buffer size that `ssz_serialize` needs for a value.

### Signature

```
ssz_serialize_size(type, value, scratch, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | `TypeDescriptor` |
| `value` | input | `Value` |
| `scratch` | scratch | `Scratch` |
| `size` | output | u64 |

### Returns

- `SSZ_OK`: `size` holds the buffer size.
- `SSZ_BUFFER_TOO_SMALL`: `scratch` is too small.
- `SSZ_RANGE`: `scratch` is large enough and an offset in the encoding is 2^32 or more. v0.1.0 raises `RANGE` for this value.

### Caller must

- Pass a valid `TypeDescriptor` in `type`. It is not checked.
- Pass a valid `Value` of that type in `value`. It is not checked.
- Set the `size` field of `scratch` to its buffer size.
- Keep `size` and `scratch` apart from each other and from the inputs.

### Function does

- Writes 24 plus the length of the SSZ encoding of `value` to `size`.

### Function never

- Writes outside `size`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- `scratch`: the `scratch` bytes of the root `TypeNode`.
- Stack: at most 1840 bytes on x86-64, 1872 on ARM64 and 1872 on RISC-V.

### ABI

- Role: L2.
- Symbol: `ssz_serialize_size` (`_ssz_serialize_size` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `type`, `value`, `scratch`, `size`.

### Reference

- [`Ssz.Reference.serializeSize`](../../lean/Reference/SszReference/Reference/Codec.lean#L26), on the v0.1.0 encoder [`Ssz.Reference.V010Encode.serialize`](../../lean/Reference/SszReference/Reference/V010Encode.lean#L66).
- EthLib: [`EthLib.Serialization.Ssz.serialize`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Codec/Serialize.lean#L148), which gives the same size for every encoding shorter than 2^32 bytes: [`serializeSize_agrees`](../../lean/Proofs/SszProofs/Reference/V010EncodeAgree.lean#L170).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.SerializeSize.spec`](../../lean/Reference/SszReference/Contract/ssz_serialize_size.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_serialize_size/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_serialize_size/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.SerializeSize.spec`](../../lean/Reference/SszReference/Contract/ssz_serialize_size.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_serialize_size/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_serialize_size/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.SerializeSize.spec`](../../lean/Reference/SszReference/Contract/ssz_serialize_size.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_serialize_size/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_serialize_size/Statement.lean).

## Function `ssz_deserialize`

Reads an SSZ encoding into a value.

### Signature

```
ssz_deserialize(type, serialized, scratch, value) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | `TypeDescriptor` |
| `serialized` | input | `ByteList` |
| `scratch` | scratch | `Scratch` |
| `value` | output | `Value` |

### Returns

- `SSZ_OK`: the encoding is valid and `value` holds it.
- A decode refusal constant from [include/ssz.inc](../../include/ssz.inc): the encoding breaks a v0.1.0 rule. It names the first fault that v0.1.0 raises.
- `SSZ_BUFFER_TOO_SMALL`: `scratch` is too small, or the encoding is valid but `value` is too small.
- After any status other than `SSZ_OK`, `value` is invalid.

### Caller must

- Pass a valid `TypeDescriptor` in `type`. It is not checked.
- Pass a valid `ByteList` header in `serialized`. The bytes in it can be anything.
- For a variable size type, set the `size` field of `value` to its buffer size.
- For a fixed size type, give `value` the `mem_size` bytes of the root `TypeNode`.
- Set the `size` field of `scratch` to its buffer size.
- Keep `value` and `scratch` apart from each other and from the inputs.

### Function does

- Checks `scratch`, then the encoding, then `value`.
- Accepts exactly the encodings that v0.1.0 `decode_bytes` accepts.
- Checks each byte of the encoding before it uses it.
- Puts the parts after the fixed fields, in field order.
- Fills each part with its entries.
- Leaves room only after the last part, when `value` is larger than the size that `ssz_deserialize_size` gives.
- Leaves the bytes of that room as they were.
- Starts each nested value at a multiple of 8.
- Fills every padding byte with 0.
- Keeps the `size` field of `value`.

### Function never

- Reads outside the `ByteList` header and its `count` bytes.
- Writes outside `value`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- `value`: the size that `ssz_deserialize_size` gives.
- `scratch`: the `scratch` bytes of the root `TypeNode`.
- Stack: at most 4000 bytes on x86-64, 4384 on ARM64 and 4384 on RISC-V.

### ABI

- Role: L2.
- Symbol: `ssz_deserialize` (`_ssz_deserialize` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `type`, `serialized`, `scratch`, `value`.

### Reference

- [`Ssz.Reference.decode`](../../lean/Reference/SszReference/Reference/Decode.lean#L64), on the v0.1.0 decoder [`Ssz.Reference.V010.decodeBytes`](../../lean/Reference/SszReference/Reference/V010.lean#L222).
- EthLib: [`EthLib.Serialization.Ssz.deserialize`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Codec/Deserialize.lean#L285), which accepts the same encodings with the same values when the encoding is shorter than 2^32 bytes: [`deserialize_agrees_ethlib`](../../lean/Proofs/SszProofs/Reference/DecodeEntry2Top.lean#L250).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.Deserialize.spec`](../../lean/Reference/SszReference/Contract/ssz_deserialize.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_deserialize/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_deserialize/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.Deserialize.spec`](../../lean/Reference/SszReference/Contract/ssz_deserialize.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_deserialize/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_deserialize/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.Deserialize.spec`](../../lean/Reference/SszReference/Contract/ssz_deserialize.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_deserialize/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_deserialize/Statement.lean).

## Function `ssz_deserialize_size`

Gives the buffer size that `ssz_deserialize` needs for an encoding.

### Signature

```
ssz_deserialize_size(type, serialized, scratch, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `type` | input | `TypeDescriptor` |
| `serialized` | input | `ByteList` |
| `scratch` | scratch | `Scratch` |
| `size` | output | u64 |

### Returns

- `SSZ_OK`: `size` holds the buffer size.
- The same decode refusal constant that `ssz_deserialize` returns for this encoding.
- `SSZ_BUFFER_TOO_SMALL`: `scratch` is too small.

### Caller must

- Pass a valid `TypeDescriptor` in `type`. It is not checked.
- Pass a valid `ByteList` header in `serialized`. The bytes in it can be anything.
- Set the `size` field of `scratch` to its buffer size.
- Keep `size` and `scratch` apart from each other and from the inputs.

### Function does

- Checks `scratch`, then the encoding.
- Writes the exact size of the value that `ssz_deserialize` builds to `size`.

### Function never

- Reads outside the `ByteList` header and its `count` bytes.
- Writes outside `size`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- `scratch`: the `scratch` bytes of the root `TypeNode`.
- Stack: at most 4000 bytes on x86-64, 4384 on ARM64 and 4384 on RISC-V.

### ABI

- Role: L2.
- Symbol: `ssz_deserialize_size` (`_ssz_deserialize_size` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `type`, `serialized`, `scratch`, `size`.

### Reference

- [`Ssz.Reference.decode`](../../lean/Reference/SszReference/Reference/Decode.lean#L64), on the v0.1.0 decoder [`Ssz.Reference.V010.decodeBytes`](../../lean/Reference/SszReference/Reference/V010.lean#L222).
- EthLib: [`EthLib.Serialization.Ssz.deserialize`](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Ssz/Codec/Deserialize.lean#L285), which accepts the same encodings with the same values when the encoding is shorter than 2^32 bytes: [`deserializeSize_agrees_ethlib`](../../lean/Proofs/SszProofs/Reference/DecodeEntry2Top.lean#L262).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.DeserializeSize.spec`](../../lean/Reference/SszReference/Contract/ssz_deserialize_size.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_deserialize_size/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_deserialize_size/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.DeserializeSize.spec`](../../lean/Reference/SszReference/Contract/ssz_deserialize_size.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_deserialize_size/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_deserialize_size/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.DeserializeSize.spec`](../../lean/Reference/SszReference/Contract/ssz_deserialize_size.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_deserialize_size/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_deserialize_size/Statement.lean).

## Function `ssz_encode_value`

Appends the SSZ encoding of one value at a cursor.

### Signature

```
ssz_encode_value(ctx, node, slot, cursor) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `node` | input | `TypeNode` |
| `slot` | input | `Slot` |
| `cursor` | state | `Cursor` |

### Returns

- `SSZ_OK`: `cursor.out` is past the encoding.
- `SSZ_RANGE`: an offset in the encoding is 2^32 or more. `cursor` is then as it was.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Pass a `TypeNode` of that descriptor in `node`.
- Pass a valid `Value` of that type in `slot`.
- When `ctx.write` is 1, pass a value that a call with `ctx.write` 0 accepted. `ssz_serialize` measures first and writes only after `SSZ_OK`.
- When `ctx.write` is 1, give `cursor.out` room for the whole encoding.

### Function does

- Adds the length of the encoding to `cursor.out`.
- Writes the encoding at `cursor.out` only when `ctx.write` is 1.

### Function never

- Writes outside the encoding, `cursor` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack of its own frame: 144 bytes on every ISA. On x86-64 this includes the return address.
- Recursion depth: at most one call for each level of nested types.

### ABI

- Role: L0.
- Symbol: `ssz_encode_value`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `node`, `slot`, `cursor`.

### Reference

- [`Ssz.Reference.encodeValue`](../../lean/Reference/SszReference/Reference/Encode.lean#L15).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.EncodeValue.spec`](../../lean/Reference/SszReference/Contract/ssz_encode_value.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_encode_value/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_encode_value/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.EncodeValue.spec`](../../lean/Reference/SszReference/Contract/ssz_encode_value.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_encode_value/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_encode_value/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.EncodeValue.spec`](../../lean/Reference/SszReference/Contract/ssz_encode_value.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_encode_value/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_encode_value/Statement.lean).

## Function `ssz_decode_value`

Decodes one value from the encoding at a cursor.

### Signature

```
ssz_decode_value(ctx, node, slot, cursor) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `ctx` | input | `Ctx` |
| `node` | input | `TypeNode` |
| `slot` | input | `Slot` |
| `cursor` | state | `Cursor` |

### Returns

- `SSZ_OK`: the `slot.scope` bytes at `cursor.pos` are a valid encoding of the type.
- A decode refusal constant from [include/ssz.inc](../../include/ssz.inc): the first fault that v0.1.0 `deserialize` raises for those bytes. `cursor` is then as it was.

### Caller must

- Pass a `Ctx` that an L2 function filled from a valid `TypeDescriptor`.
- Pass a `TypeNode` of that descriptor in `node`.
- Pass a `TypeNode` whose type holds no `ByteVector` or `BitVector` of length 0.
- Set `ctx.end` to the end of the whole encoding.
- When `ctx.write` is 0, for a variable size type keep the value start plus 24 + 32 × (`ctx.end` − `cursor.pos`) below 2^62. The value start is `cursor.next` for a value in place, else `slot.p`.
- When `ctx.write` is 1, pass an encoding that a call with `ctx.write` 0 accepted.
- When `ctx.write` is 1, give the value room at `cursor.next` for every part it adds.
- For a value in place of a variable size type, keep its `PartRef` apart from the room at `cursor.next`.
- For a value in place of a variable size type, keep `slot.b` at or below `slot.p`.
- When `ctx.write` is 1, start a variable size value, its `PartRef` and the room at `cursor.next` at multiples of 8.

### Function does

- Checks the bytes as v0.1.0 `deserialize` checks a stream with a scope of `slot.scope` bytes.
- Checks every read against `ctx.end`.
- Moves `cursor.pos` past the bytes it reads.
- Moves `cursor.next` past each part it adds, rounded up to a multiple of 8.
- Writes the value only when `ctx.write` is 1.
- Writes the size of a nested value at its start.

### Function never

- Reads encoding bytes at or after `ctx.end`.
- Writes outside the value, `cursor` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Limits

- Stack of its own frame: 176 bytes on x86-64, return address included, and 192 bytes on ARM64 and RISC-V.
- Frames of one call, its own included: max(2 × `levels` − 2, 1), plus 1 for a variable size container in place. `levels` is the number of levels of nested types of `node`.

### ABI

- Role: L0.
- Symbol: `ssz_decode_value`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `ctx`, `node`, `slot`, `cursor`.

### Reference

- [`Ssz.Reference.decodeValue`](../../lean/Reference/SszReference/Reference/DecodeValue.lean#L33), on the v0.1.0 stream method [`Ssz.Reference.V010.deser`](../../lean/Reference/SszReference/Reference/V010.lean#L222).

### Proofs

- `equal` on x86-64: the x86-64 code meets [`Ssz.Contract.DecodeValue.spec`](../../lean/Reference/SszReference/Contract/ssz_decode_value.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/X86_64/ssz_decode_value/Statement.lean](../../tests/runner/lean/Registered/X86_64/ssz_decode_value/Statement.lean).
- `equal` on ARM64: the ARM64 code meets [`Ssz.Contract.DecodeValue.spec`](../../lean/Reference/SszReference/Contract/ssz_decode_value.lean) and keeps its trace public, on Linux, Windows and macOS. Statement: [Registered/ARM64/ssz_decode_value/Statement.lean](../../tests/runner/lean/Registered/ARM64/ssz_decode_value/Statement.lean).
- `equal` on RISC-V: the RISC-V code meets [`Ssz.Contract.DecodeValue.spec`](../../lean/Reference/SszReference/Contract/ssz_decode_value.lean) and keeps its trace public, on Linux. Statement: [Registered/RISCV64/ssz_decode_value/Statement.lean](../../tests/runner/lean/Registered/RISCV64/ssz_decode_value/Statement.lean).

## Type `Value`

An SSZ value in memory, laid out as ARCHITECTURE.md section 6 requires.

### Layout

| SSZ type | Stored as | Alignment |
|---|---|---|
| `Uint8`, `Byte` | 1 byte | 1 |
| `Uint32` | 4 bytes | 4 |
| `Uint64` | 8 bytes | 8 |
| `Uint256` | 32 bytes | 8 |
| `Boolean` | 1 byte, 0 or 1 | 1 |
| `ByteVector[N]` | N bytes | 1 |
| `BitVector[N]` | ceil(N / 8) bytes, in SSZ bit order | 1 |
| `Vector[T, N]`, T of fixed size | N entries of T | That of T |
| `Container`, every field of fixed size | The fields, in spec order | That of its largest field |
| `ByteList[N]` | A `PartRef`. The part holds the bytes. | 8 |
| `BitList[N]` | A `PartRef`. `count` is the number of bits. The part holds ceil(count / 8) bytes, in SSZ bit order, without the delimiter bit. | 8 |
| `List[T, N]`, T of fixed size | A `PartRef`. The part holds the entries. | 8 |
| `List[T, N]` or `Vector[T, N]`, T of variable size | A `PartRef`. The part holds one nested value of T for each entry. | 8 |
| `Container` with a field of variable size | A `PartRef` with `count` 1. The part holds one nested value. | 8 |

### Rules

- The SSZ types above are the ones that consensus-specs uses on phase0 to fulu.
- Numbers are little endian. u64 is an 8 byte number.
- Each field starts at a multiple of its alignment.
- The stride of an entry is the `mem_size` of its type.
- A container of fixed size fields is padded to a multiple of its alignment.
- A fixed size value is only the bytes above.
- A variable size value starts with its total size, as u64.
- A container value holds each field at its `mem_offset`.
- A list value, or a vector value of variable size, holds its `PartRef` at byte 8.
- The parts start at `value_fixed`, in field order.
- Each part ends where the next part starts, or at the end of the value.
- Each nested value in a part starts at a multiple of 8.
- The size of a nested value is a multiple of 8. It gives the start of the next one.
- Valid when these rules hold, each count is within the limit of its type, each `Boolean` is 0 or 1, and each padding bit is 0.
- A value, each of its parts and each nested value end below address 2^64, even when empty.

## Type `PartRef`

Where the entries of a variable size field are.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `offset` | u64 | Where the part starts, from the start of the value that holds it |
| 8 | `count` | u64 | Number of entries |

### Rules

- 16 bytes.
- Starts at a multiple of 8.

## Type `TypeDescriptor`

Describes one SSZ type and every type inside it.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `nodes.offset` | u64 | Where the `TypeNode` records start |
| 16 | `nodes.count` | u64 | Number of `TypeNode` records |
| 24 | `fields.offset` | u64 | Where the `TypeField` records start |
| 32 | `fields.count` | u64 | Number of `TypeField` records |
| 40 | `root` | u64 | Index of the `TypeNode` for the described type |

### Rules

- The descriptor builder, [tests/generator/descriptor.py](../../tests/generator/descriptor.py), writes it.
- The `TypeNode` records come first, then the `TypeField` records.
- Both start at multiples of 8.
- Ends below address 2^64.
- Every index is in range.
- A type has a lower node index than every type inside it.
- A type has at most 12 levels of nested types, itself included. A basic type has 1.

## Type `TypeNode`

One SSZ type inside a `TypeDescriptor`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `kind` | u64 | One of the `SSZ_KIND_*` constants |
| 8 | `length` | u64 | Width of a uint in bytes, N of a vector, limit of a list, or field count of a container |
| 16 | `element` | u64 | Element `TypeNode` of a vector or list, or first `TypeField` of a container |
| 24 | `ssz_size` | u64 | SSZ encoding size of a fixed size type, else 0 |
| 32 | `mem_size` | u64 | Bytes the type takes inside another value (16 for a variable size type) |
| 40 | `mem_align` | u64 | Alignment of the type inside another value |
| 48 | `value_fixed` | u64 | Where the parts start in a value of this type |
| 56 | `chunks` | u64 | Merkle leaf count at this type's own level (`chunk_count` in the spec), or `SSZ_CHUNKS_SPINE` for a progressive type |
| 64 | `scratch` | u64 | Scratch bytes that each function needs for this type |

### Rules

- 72 bytes.
- A `Vector` node has `length` at least 1.
- A `ByteVector` or `BitVector` node has `length` at least 1.
- A `BitVector` or `BitList` node has `length` at most 2^64 - 8.
- A `ProgressiveList` is a `SSZ_KIND_LIST` node with `length` 2^64 − 1 and `chunks` `SSZ_CHUNKS_SPINE`.
- A `ProgressiveBitList` is a `SSZ_KIND_BIT_LIST` node with `length` 2^64 − 8 and `chunks` `SSZ_CHUNKS_SPINE`.
- A `ProgressiveContainer` is a `SSZ_KIND_CONTAINER` node of its fields with `chunks` `SSZ_CHUNKS_SPINE`.
- A node of any other type has `chunks` at most 2^63, so its tree depth is at most 63. The descriptor builder refuses a type with more chunks.
- The encode and decode functions read no `chunks`, so they treat a progressive type as the type it encodes as.
- The `length` of a progressive list or bit list is above any count an encoding below address 2^56 can hold, so the decode functions never refuse it with `SSZ_LIMIT`.

## Type `TypeField`

One container field inside a `TypeDescriptor`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `node` | u64 | `TypeNode` of the field type |
| 8 | `mem_offset` | u64 | Where the field starts, from the start of the container value |
| 16 | `ssz_offset` | u64 | Where the field, or its 4 byte offset, starts in the SSZ fixed part |
| 24 | `flags` | u64 | Bit 0: `SSZ_FIELD_VARIABLE` when the field type is of variable size. Bits 8 and up: the layout position of a field of a progressive container. |

### Rules

- 32 bytes.
- In a `Container`, bits 8 and up of `flags` are 0.
- In a `ProgressiveContainer`, `flags` >> `SSZ_FIELD_POSITION_SHIFT` is the field's layout position: the index of its bit in `ACTIVE_FIELDS`.
- The layout positions of a progressive container's fields rise strictly, in field order, and are below 256.
- The last field of a progressive container sits at the last layout position, since `ACTIVE_FIELDS` ends with a 1.

## Type `ByteList`

A byte string with a 24 byte header.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the bytes start, from the buffer start |
| 16 | `count` | u64 | Number of bytes in use |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- `offset + count` is at most `size`.
- Bytes after `count` are unused. Functions do not read them.

## Type `Scratch`

Workspace for one call.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes, this field included |
| 8 | `sha` | `ByteList`, 88 bytes | The 64 byte input of one SHA-256 |
| 96 | `ctx` | `Ctx` | Filled by each L2 function |
| 160 | `level` | `Level` | The leaves of the root type |
| 256 | `work` | `Work` | The work area of the root level |

### Rules

- The buffer starts at a multiple of 8.
- The caller sets only `size`. The rest is workspace.
- The old contents of the workspace do not change any result.
- `Level` and `Work` are in [merkleization.md](merkleization.md).

## Type `Ctx`

Shared values for one call.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `nodes` | u64 | Address of the first `TypeNode` |
| 8 | `fields` | u64 | Address of the first `TypeField` |
| 16 | `write` | u64 | 1: write the output. 0: only measure it. |
| 24 | `end` | u64 | Deserialize: the address after the last encoded byte |
| 32 | `sha` | u64 | Address of the `sha` `ByteList` in `Scratch` |
| 40 | `zero` | u64 | Address of the 65 zero roots in [include/ssz_zero_hashes.inc](../../include/ssz_zero_hashes.inc) |

### Rules

- 64 bytes.
- Each L2 function fills it in its `Scratch`.
- It is apart from the `sha` `ByteList`.
- The zero roots start at a multiple of 8, apart from the `sha` `ByteList`.
- The functions it calls do not change it.

## Type `Slot`

Where one value is.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `p` | u64 | Address of the in-place storage, or of the start of a value |
| 8 | `b` | u64 | Address of the value that holds the in-place storage |
| 16 | `form` | u64 | `SSZ_FORM_PLACE`, `SSZ_FORM_NESTED` or `SSZ_FORM_TOP` |
| 24 | `scope` | u64 | Deserialize: the bytes that the encoding gives this value |

### Rules

- 32 bytes.
- `SSZ_FORM_PLACE`: `p` is in-place storage inside the value at `b`.
- `SSZ_FORM_NESTED`: `p` starts a nested value in a part.
- `SSZ_FORM_TOP`: `p` starts the caller's value.
- When a deserialize function only measures, the caller's value starts at address 0.
- A value of a fixed size type uses `SSZ_FORM_PLACE`. `SSZ_FORM_NESTED` and `SSZ_FORM_TOP` name a value of a variable size type.

## Type `Cursor`

Where the next byte goes or comes from.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `out` | u64 | Serialize: address of the next output byte |
| 0 | `pos` | u64 | Deserialize: address of the next encoded byte |
| 8 | `next` | u64 | Deserialize: address of the next free byte of the value |

### Rules

- 16 bytes.
- When a function only measures, `out` starts at 0.

## Test vectors

- consensus-specs v1.7.0-beta.4, `ssz_static` tests, phase0 to gloas, mainnet and minimal presets. Gloas types use `ProgressiveList`, `ProgressiveBitList` and `ProgressiveContainer`.
  - Release: [v1.7.0-beta.4](https://github.com/ethereum/consensus-specs/releases/tag/v1.7.0-beta.4)
  - `mainnet.tar.gz`, SHA-256: `67762986572372a08d3b182535aa760433c86e174e14e0bbd756f350dd19398c`
  - `minimal.tar.gz`, SHA-256: `26d09aea70c62ed235a120a95082d544ab1c2e6fe36bd35ea1bd5da62f3b7b68`
- Type of each case: the Python spec at [consensus-specs@aa16bb4](https://github.com/ethereum/consensus-specs/tree/aa16bb4c156184e9548a997d53efaf2a228a6304), with the packages in [tests/generator/requirements.txt](../../tests/generator/requirements.txt).
- Check: for the first case of each type, the Python spec decodes the encoding and gives the case root.
- ssz-specs v0.1.0 vectors, groups `test_basic_types`, `test_decode_failure_smoke`, `test_merkleization_boundaries`, `test_progressive_types` and `test_progressive_containers`.
  - Release: [v0.1.0](https://github.com/ethereum/ssz-specs/releases/tag/v0.1.0)
  - `ssz-test-vectors-v0.1.0.tar.gz`, SHA-256: `e2a65f032b59835c26127295293ea1bc07d7ca0ea1fe0e4f1128dffed333f878`
  - Types: the filler files in `tests/fillers/ssz/` at [ssz-specs@7bce07f](https://github.com/ethereum/ssz-specs/tree/7bce07ff7d51b1a3c66ff4e2bd3233ac248ede70/tests/fillers/ssz).
  - Valid cases: the encoding and its root, run like the `ssz_static` cases.
  - Decode failure cases: the rejected bytes and the `ValueFault` name. Both deserialize functions must return the refusal constant of that name.
  - Check: the Python spec decodes each valid case to its root, and rejects each decode failure case with its fault.
  - Left out: the `Uint16` and `Uint128` cases, and the compatible union group. No fork up to gloas uses these types. The progressive cases that use `Uint16` are left out with them.
- Generated refusal vectors: [tests/generator/refusals.py](../../tests/generator/refusals.py).
  - Inputs: the two smallest minimal encodings of each `ssz_static` type, and values of small types made to reach each refusal.
  - Progressive inputs: lists with 0, 1, 2, 3, 4, 5, 6, 20, 21, 22, 23, 84, 85, 86 and 87 leaves, bit lists from 0 to 21761 bits, and progressive containers with gaps, fixed and variable fields, nested in and around ordinary types.
  - Changes: cut, extended, and one byte changed.
  - Expected results: ssz-specs v0.1.0 `decode_bytes`. A rejected input expects the refusal constant of its fault. An accepted one runs like an `ssz_static` case.
  - Every decode refusal constant has cases, except `SSZ_TRAILING_BYTES`.
  - `SSZ_TRAILING_BYTES` cannot occur for these types: `decode_bytes` gives `deserialize` the whole input as its scope, and every type in scope reads its whole scope or refuses first.
- Hand vector: `hand-size-reject.bin`, written by [tests/generator/refusals.py](../../tests/generator/refusals.py).
  - Input: type `Container{ByteVector[2^64 − 64]}` and 16 bytes, run through `ssz_deserialize_size` only.
  - Expected result: `SSZ_TRUNCATED`, from the Lean reference `V010.decodeBytes`. The Python spec cannot run it: `io.BytesIO.read` refuses a size above 2^63 − 1.
- Large checks in [tests/runner/runner.c](../../tests/runner/runner.c), built with `SSZ_LARGE`: on Linux and on macOS ARM64.
  - Inputs: values and encodings with an offset or a length of 2^32 bytes or more, in untouched virtual memory.
  - Expected results: ssz-specs v0.1.0 `serialize` (`SSZ_RANGE` when an offset needs more than 4 bytes) and `decode_bytes`, worked out by hand from the spec; each check states its source in [tests/runner/README.md](../../tests/runner/README.md).

## Results

<!-- CI generates the tick table for each function here. -->

### `ssz_serialize`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_serialize_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_deserialize`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_deserialize_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_encode_value`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `ssz_decode_value`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
