# Test runner

`runner.c` reads the case files from [tests/generator/](../generator/), calls the library for every case and compares the results. It is test code in C. The library is assembly.

## Run

```bash
tests/runner/docker.sh ~/.cache/asm-ssz/vectors
```

```bash
tests/runner/macos.sh ~/.cache/asm-ssz/vectors
```

- Make the vectors first with [tests/generator/run.sh](../generator/run.sh).
- Add file names after the folder to run only those files.

## Files

| File | What it does |
|---|---|
| `runner.c` | Runs the cases: `runner VECTOR_DIR FILE ...` |
| `abi_x86_64.s`, `abi_arm64.s`, `abi_riscv64.s` | `abi_call`, through which the runner makes every library call. Test code in assembly. |
| `docker.sh` | Builds all 7 targets in Docker, then runs every file on Linux x86-64, ARM64 and RISC-V |
| `macos.sh` | Links the runner on a Mac against the library that `docker.sh` built, then runs every file |
| `tick_tables.py` | Writes the tick table of each function into its document, from the results of every target |
| `heatmap.py` | Writes the verification heatmap into the README, from the tick tables |
| `check_proofs.sh`, `check_proofs.py` | Fetch the Lean dependencies at their pins and check the registered `equal` proofs of each ISA ([docs/verification.md](../../docs/verification.md)) |
| `proof_registration.py` | Reads and checks the `equal` registration in `lean/verification-scope.json` |
| `generate_proof_files.py` | Writes the statement checks, axiom audits, library roots and `### Proofs` bullets from the registration; `--check` compares |
| `check_lean_sources.py` | Rejects `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom` and `debug.skipKernelTC` in the Lean sources |
| `test_tick_tables.py`, `test_proof_checks.py` | Show that the `equal` cell and the proof checks reject what they must |

- Linux ISAs other than the host's run under QEMU user mode.
- [.github/workflows/ci.yml](../../.github/workflows/ci.yml) runs every file on all 7 targets.

## Checks

| Check | Fails when |
|---|---|
| Results | A status, encoding, size, root, branch or `valid` result differs from the case |
| Buffers | A function writes into the 64 guard bytes after any buffer |
| Old bytes | `ssz_deserialize` leaves a byte of the value as it was before the call |
| Stack | A call uses more than 8192 bytes of stack (`STACK_CAP` in `runner.c`, the limit in ARCHITECTURE.md section 6) |
| ABI | A call changes state that the ABI says it must keep |

- Output and scratch buffers start filled with `0xA5`.
- `abi_call` paints the stack below each call. After the call, the lowest word that changed gives the stack used, the return address included on x86-64.
- The runner prints the most stack each function used.

## ABI check

- The runner makes every library call through `abi_call`.
- Before the call, `abi_call` sets each register that the callee must keep to a known value, and paints the stack below the call.
- After the call, it records the status, the kept state that changed, and the bytes of stack the call used.
- It then puts the stack pointer, the flags and the floating point control state back, so a fault fails only its function.

| ISA | Kept state it checks |
|---|---|
| x86-64 | `rbx`, `rbp`, `r12` to `r15`, `rsp`, the direction flag, `mxcsr`, the x87 control word |
| ARM64 | `x19` to `x29`, `sp`, `d8` to `d15`, `fpcr` |
| RISC-V | `s0` to `s11`, `sp`, `fs0` to `fs11`, `gp`, `tp` |

A failure prints a mask with one bit for each changed item:

- x86-64: bits 0 to 5 are `rbx`, `rbp`, `r12`, `r13`, `r14` and `r15`. Bit 60 is the x87 control word, bit 61 `mxcsr`, bit 62 the direction flag and bit 63 `rsp`.
- ARM64: bits 0 to 9 are `x19` to `x28`, and bit 10 `x29`. Bits 11 to 18 are `d8` to `d15`. Bit 61 is `fpcr` and bit 63 `sp`.
- RISC-V: bits 0 to 11 are `s0` to `s11`, and bits 12 to 23 `fs0` to `fs11`. Bit 24 is `gp`, bit 25 `tp` and bit 63 `sp`.

The record that `abi_call` reads and writes:

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `fn` | u64 | Address of the function to call |
| 8 | `arg` | 5 u64 | The arguments |
| 48 | `paint` | u64 | Bytes of stack to paint below the call, a multiple of 8 |
| 56 | `status` | u64 | The status the call returned |
| 64 | `fault` | u64 | The mask of kept state that changed |
| 72 | `stack` | u64 | Bytes of stack the call used |
| 80 | `scratch` | 32 bytes | Workspace for `abi_call` |

## Results

- The runner prints one line for each function: `FUNCTION <name> PASS` or `FUNCTION <name> FAIL`.
- `PASS`: every file with cases for the function passed, and the function stayed within the stack cap and kept what the ABI says it must.

| File kind | Functions it tests |
|---|---|
| 1, static | `ssz_deserialize_size`, `ssz_deserialize`, `ssz_serialize_size`, `ssz_serialize`, `ssz_hash_tree_root` |
| 2, proof | `ssz_deserialize_size`, `ssz_deserialize`, `ssz_build_proof` |
| 3, generalized index | `ssz_get_generalized_index` |
| 4, verify | `ssz_verify_merkle_proof` |
| 5, reject | `ssz_deserialize_size`, `ssz_deserialize` |
| 6, proof outcome | `ssz_deserialize_size`, `ssz_deserialize`, `ssz_build_proof` |
| 7, size reject | `ssz_deserialize_size` |
| Large checks | `ssz_serialize_size`, `ssz_serialize`, `ssz_deserialize_size` |

## Large checks

- The large checks use values and encodings of 4 GiB or more. No vector file holds them.
- They run after the files, as one more file named `large`.
- Each check takes its memory with `calloc` and writes only the `PartRef` records and offsets. The library reads nothing else there.
- They are on by default on Linux and on macOS ARM64. Build the runner with `-DSSZ_LARGE=0` to leave them out, or `-DSSZ_LARGE=1` to make them.

| Check | Expected | Source |
|---|---|---|
| `Container{a: ByteList[2^33], b: ByteList[1]}`, `a` of 2^32 bytes | `SSZ_RANGE` from both serialize functions | ssz-specs v0.1.0 `serialize`: `Uint32` of the offset raises `RANGE` |
| `List[ByteList[2^33], 2]`, first element of 2^32 bytes | `SSZ_RANGE` from both serialize functions | Same |
| `List[Pair, 1]` and `Container{c: Pair}`, `Pair` the first check's value | `SSZ_RANGE` from both serialize functions | Same |
| `Container{a: ByteList[2^33]}`, `a` of 2^32 bytes | `ssz_serialize_size` gives 24 + 4 + 2^32 | ssz-specs v0.1.0 `serialize`: the offset is 4 |
| `ByteList[2^40]`, encoding of 2^32 + 1 bytes | `ssz_deserialize_size` gives 24 + 2^32 + 8 | ssz-specs v0.1.0 `decode_bytes` accepts; the size follows the `Value` layout |
| `List[ByteList[2^40], 2]`, offsets 8 and 16 in 2^32 + 24 bytes | `ssz_deserialize_size` gives 24 + 32 + 24 + 2^32 + 8 | Same |

## Tick tables

- CI runs `tick_tables.py` after the tests of all 7 targets.
- An OS cell gets ✅ when the runner of that target printed `PASS` for the function.
- An L0 function has no cases of its own. It gets ✅ when every L2 function that calls it, directly or through others, got ✅ on that target.
- The calls come from `build/linux-<ISA>/calls.txt`, which [platform/check.py](../../platform/check.py) writes.
- The `equal` cells stay empty: CI checks no proofs.
- On a push to `main`, CI commits the tables when they change.

## Heatmap

- CI runs `heatmap.py` after `tick_tables.py`.
- Each function is one cell, linked to its entry in `docs/reference/`.
- A cell's colour is the number of ISAs whose proof cells are all ✅.
- The images go in `docs/heatmap/`. The README block sits between the two heatmap markers.
- On a push to `main`, CI commits the heatmap with the tables.
