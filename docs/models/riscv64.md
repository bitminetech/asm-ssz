# RISC-V Sail scalar model

How the pinned Sail model executes the linked Linux RV64GC asm-ssz image.

## Source

- Model ([LeanRV64D at `4eacee5`](https://github.com/bitminetech/sail-riscv-lean/tree/4eacee5d3dc791a4bf4a20696ee5a147db922409)). The pinned files were regenerated from the Sail source with Sail 0.20.3. The model uses asm-crypto’s `stepScalar` and local platform module.
- Extension: [`Sail.lean`](../../lean/Models/SszModels/RISCV64/Sail.lean) adds the Sail `DIV` and `REM` cases that `ssz_decode_value` uses for `divu` and `remu`.
- Image: [`Image.lean`](../../lean/Models/SszModels/RISCV64/Image.lean) holds the linked bytes, the object symbols and relocations, and the call sites.
- Listing: [`Program.lean`](../../lean/Models/SszModels/RISCV64/Program.lean) holds every instruction of every function.
- Contract machine: `Ssz.RISCV64.MachineL.machine` in [MachineL.lean](../../lean/Proofs/SszProofs/RISCV64/MachineL.lean), with the shared pieces in [Machine.lean](../../lean/Proofs/SszProofs/RISCV64/Machine.lean): the entry state, the admissible entry, the finished call and its projection, and the ABI at return.
- Local calls: [LocalCallL.lean](../../lean/Proofs/SszProofs/RISCV64/LocalCallL.lean) `call` turns the callee's `equal` at one entry into a caller segment from the `jal` to its return.
- Used by: the RISC-V `equal` claims in [lean/verification-scope.json](../../lean/verification-scope.json), listed in [verification.md](../verification.md).

## Assumptions

- ISA semantics and hardware correspondence: trusted at the pinned Sail revision for the used scalar instructions.
- Added dispatcher cases: each is the pinned `execute` case, checked by an `example` in `Sail.lean`. Every successful asm-crypto retirement is the same retirement under the extended dispatcher (`retireSsz_of_retireScalar`).
- Board profile: machine mode, compressed instructions, bare translation and disabled PMP, as asm-crypto's `ScalarBoard`. Correspondence to a Linux process is trusted.
- Load mapping: `ssz_hash_pair` at `base` and `crypto_sha256` at `base + 0x24c0`, after the zero table and 8 padding bytes. The loader placing these bytes is a caller premise (`Ssz.RISCV64.Loaded`).
- Linked bytes: the [artifact check](../../tests/runner/check_riscv64_ssz_artifacts.py) compares the Lean image with the runner, the bench and a fresh `ld.lld` link, checks the object tables, resolves every relocation and checks the zero table.
- Listing: the generated [Sail decode certificates](../../lean/Models/SszModels/RISCV64/Decode) prove that Sail decodes every listed offset to its listed instruction and that the listed offsets are all instruction starts.
- Extraction tools: the Python ELF reader, listing and relocation walk in the [generator](../../tests/runner/generate_riscv64_ssz_image.py) are trusted. The decode certificates recheck the listing.
- Instruction semantics: `ssz_retires` proves that Sail retirement of every certified instruction agrees with the symbolic `Op.step`, given its placement and permission facts.
- Whole runs: `sail_of_runCall` proves that a finished `runCall` is a finished Sail hart loop `sailCall` over `stepSsz`, with agreeing final registers and memory, given `Placed` (image loaded, executable, in the RAM window) and a scalar board.
- The return address: `raEven` only. A call ends at its first return at call depth 0, so a local `jal ra` caller and recursion are admitted.
- `crypto_sha256` meets asm-crypto's checked theorems: CI replays and audits `Crypto.RISCV64.modeled_baseline`, `Crypto.RISCV64.caller_result` and `Crypto.RISCV64.SailPort.sha256_sail_call`.
- Stack use is the deepest stack byte that any instruction of the run accesses. Accesses outside the stack region count as data and must meet `reads` and `writes`.
- Admissible `board`, `placed`, `imageRead`: the Sail machine on the scalar board, the image loaded, readable and executable in the RAM window: trusted loader and Linux process correspondence. The artifact check binds the bytes to the build.
- Admissible `pc`, `argRegs`, `argFit`, `spAligned`, `raEven`: pc at the function, arguments in a0 onward, sp 16-byte aligned, an even return address: the LP64D caller.
- Admissible `stackRAM`, `stackApart`, `dataApart`: the stack bound below sp in RAM and apart from the image and the arguments, the writable bytes apart from the image: the caller's memory preparation.
- Admissible `stackPerm`, `readPerm`, `writePerm`: authority on the stack, readable and writable bytes: the caller and the OS mapping.
- No byte of an argument, of the stack or of the image has an address of 2^56 or more: the OS, trusted. Linux places user memory below 2^56 (Sv57).
- Each contract entry states the part of the user address limit that it uses as an end bound of an argument, below 2^64 or at most 2^56: it follows from the limit.
- Argument pointers carry no tag bits: the caller, trusted.
