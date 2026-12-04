# ARM64 model

How each instruction of the asm-ssz ARM64 image changes the machine state.

## Source

- Model: [code-verification@b0f729a](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA), the same pinned model that [asm-crypto@c277755](https://github.com/bitminetech/asm-crypto/tree/c277755ea9445bffc28aa2494736050e716c651a) imports unchanged as `ImportedARM64`.
- Image: [Image.lean](../../lean/Models/SszModels/ARM64/Image.lean), the `.text` of `build/linux-arm64/ssz.o`, made by [check_arm64_ssz_artifacts.py](../../tests/runner/check_arm64_ssz_artifacts.py) `--render`.
- Linking: [Program.lean](../../lean/Models/SszModels/ARM64/Program.lean), the text at `base` with its two `crypto_sha256` relocations resolved to the asm-crypto image at `sha`.
- Decode coverage and layout: [Layout.lean](../../lean/Models/SszModels/ARM64/Layout.lean) and [Decode.lean](../../lean/Models/SszModels/ARM64/Decode.lean).
- Frame discipline: [Frame.lean](../../lean/Models/SszModels/ARM64/Frame.lean).
- Execution facts: [Machine.lean](../../lean/Proofs/SszProofs/ARM64/Machine.lean).
- Contract machine: `Ssz.ARM64.Contract.machine` in [Contract.lean](../../lean/Proofs/SszProofs/ARM64/Contract.lean). `Env` is the imported state at entry, the text address `base`, the `crypto_sha256` address `sha` and the stack bytes the caller grants below SP.
- Execution: `Exec` is a `DWalk` at call depth 0 ([Trace.lean](../../lean/Proofs/SszProofs/ARM64/Trace.lean)) of imported steps, projected to `Run`. Each BL or BLR adds one call level and each RET removes one; the call ends at the RET that takes the depth below the entry level.
- Local calls: `Ssz.ARM64.Contract.local_call` ([LocalCall.lean](../../lean/Proofs/SszProofs/ARM64/LocalCall.lean)) turns the callee's `equal` at the entry after a BL into a segment of the caller with the callee's `Guarantees` and `Returned`.
- Projection: `reads` and `writes` keep bytes outside the stack grant and both images; `stack` is the deepest distance from the entry SP; `steps` counts every instruction, the callee's included.
- `Returned`: PC at the entry X30, SP restored, X19 to X29 kept, X18 kept.
- Used by: the ARM64 `equal` claims in [lean/verification-scope.json](../../lean/verification-scope.json), listed in [verification.md](../verification.md).

## Assumptions

- Instruction meanings and the decoder match Armv8.0-A: trusted. Upstream checks them against Unicorn, Sail and the Arm ASL specification.
- Physical CPUs match the model: trusted.
- Every function word decodes, is an Armv8.0-A integer instruction and names no X18: `all_functions_checked`, a kernel computation.
- Branches stay inside their function and calls reach a function start or a relocated `crypto_sha256`: `all_functions_checked`.
- Every call is an allowed call of `include/ssz.inc`: `calls_allowed`.
- Every frame function keeps the ENTER and LEAVE frame and every leaf keeps SP and X19 to X30: `all_disciplined`.
- No instruction is replaced by a hook: `program_hookless`; the program has no supervisor-call handler.
- The built objects match the Lean image on Linux, Windows and macOS: `check_arm64_ssz_artifacts.py`, a Python parser in the trust inventory.
- `crypto_sha256` in each build is the asm-crypto image of its proof: `check_arm64_ssz_artifacts.py` compares `sha256.o` with `Crypto.ARM64.imageWords`.
- The model runs one thread at EL0: trusted.
- Lean 4.29.1 checks the imported files, though upstream uses Lean 4.34.0: kernel replay.
- `crypto_sha256` meets asm-crypto's checked theorem: CI replays and audits `Crypto.ARM64.sha256.equal` and `Crypto.ARM64.Imported.sha256_callable`.
- Data accesses are asm-crypto's `dataAccesses` of LDR, STR, LDP and STP, the only asm-ssz memory classes (`permitted`): trusted to match the model.
- A BL to `crypto_sha256` records the footprint of asm-crypto's checked theorem: input header, used payload, image, 416 stack bytes and digest. The projection drops the callee's own accesses.
- Admissible `linked`, `placed`: both images below 2^64, apart, and loaded read and execute at `base` and `sha`; every relocated BL reaches `crypto_sha256`: loader and linker. The artifact check confirms `CallReach` in each linked runner.
- Admissible `pc`, `argRegs`, `argFit`, `spAligned`: PC at the function, arguments in X0 to X7, SP 16-byte aligned: the AAPCS64 caller.
- The loader places the text at a multiple of 8, so `base % 8 = 0`: the artifact check requires a text section alignment of at least 8 in each object, and the loader honours section alignment (trusted). Stated as the extra admissible conjunct of the machines of the functions that read the zero root table, for example `Ssz.ARM64.ssz_hash_tree_root.machineA`.
- Admissible `stackBytes`, `stackRoom`: the caller grants the stack bound below SP without wrap: the caller and the platform stack.
- Admissible `stackApart`, `dataApart`: the stack apart from the images and the arguments, the writable bytes apart from the images: the caller.
- Admissible `stackPerm`, `readPerm`, `writePerm`: read and write permission on the stack grant and the arguments: the caller and the platform mapping.
- The return address and the X29 chain: no condition. A local or recursive caller is admitted; ENTER saves X29 and LEAVE restores it.
- No byte of an argument, of the stack grant or of an image has an address of 2^56 or more: the OS, trusted. Linux places user memory below 2^52, Windows and macOS below 2^47.
- Each contract entry states the part of the user address limit that it uses as an end bound of an argument, below 2^64 or at most 2^56: it follows from the limit.
- Argument pointers carry no tag bits: the caller, trusted.
