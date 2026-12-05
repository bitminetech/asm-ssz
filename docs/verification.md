# Verification

How CI checks the Lean proofs of asm-ssz, and which claims they cover (ARCHITECTURE.md sections 8 and 10).

## Registration

- File: [lean/verification-scope.json](../lean/verification-scope.json), key `equal`.
- Each function has its contract, `Ssz.Contract.<Name>`, from [lean/Reference/SszReference/Contract/](../lean/Reference/SszReference/Contract/).
- Each function and ISA with an entry has a claim. The entry names the theorem `Ssz.<ISA>.<function>.equal`, the instruction bound, the expected machine, the public trace theorem, the non-vacuity theorem and the modules that hold them.
- A function and ISA without an entry has no claim. Its `equal` cell stays empty.
- Each ISA lists its targets, its machine, its external callees and its assumptions, with who establishes each.
- The per-ISA files `lean/Proofs/SszProofs/<ISA>/scope.json` are the proof notes. The checks do not read them.
- [sync_registration.py](../tests/runner/sync_registration.py) registers each function and ISA whose `equal` and public trace theorems are declared in the Lean sources and printed by `#print axioms` in `tests/runner/lean/Check<ISA>.lean`. It then runs the generator.
- The sync keeps the reviewed statement of an entry already registered. For a new entry it takes the bound and the machine from the type of the `equal` theorem, with every name in full.
- `python3 -I tests/runner/sync_registration.py --check` fails when the registration is out of sync.
- [generate_proof_files.py](../tests/runner/generate_proof_files.py) writes the statement checks, the axiom audits, the library roots and the `### Proofs` bullets from the registration. Its `--check` mode fails when a generated file differs.

## Expected statements

- The expected statement of an entry is `<contract>.spec.Equal .<isa> <bound> <machine>`.
- The machine is the one the `equal` theorem names, written with full names. Machines differ per function, and the statement check accepts only the registered one.
- For the first five functions proved, the machine is written out: the shared contract machine of the ISA, the routine or offset of the function in the Lean image, the argument registers in ABI order, and the contract's `readable`, `writable` and stack bound.
- For the recursive Merkle helpers `ssz_level_leaf`, `ssz_subtree_root` and `ssz_level_root`, the machine is the machine of their joint induction at the contract's stack bound, for example `Ssz.X86_64.MerkleRec.Leaf.machineAt (Ssz.Contract.LevelLeaf.spec.stackBound .x86_64)`. It is the shared machine with the helper's routine and argument registers.
- The x86-64 `ssz_hash_tree_root` theorem uses the aligned machine `Ssz.X86_64.Aligned.alignedMachine`: the shared machine with one more admissible assumption, a load address that is a multiple of 8.
- The aligned machine is needed because the zero root table sits in the code and the callees read it at a multiple of 8. The assembly puts `.p2align 3` before the table, and the artifact checks require a text section alignment of at least 8 and a table offset that is a multiple of 8.
- On ARM64 a fact also ties the offset to the function table of the Lean image.
- Each statement check is one file, `tests/runner/lean/Registered/<ISA>/<function>/Statement.lean`. It holds one `example` per statement, so a theorem with another type or one more assumption does not elaborate.
- The public trace statement is `<contract>.spec.PublicTrace <machine>`.
- The non-vacuity statement is `∃ e m a, <contract>.spec.entry m a ∧ <machine>.admissible e m a`.
- The repository variable `SSZ_EXPECTED_COMMIT` selects the independently reviewed checkout. CI checks the statements and their semantic dependencies in that checkout, compares its proof inputs and requirements with the candidate revision, and checks the artifacts built by the candidate run.

## Checks

[check_proofs.sh](../tests/runner/check_proofs.sh) runs them. [check_proofs.py](../tests/runner/check_proofs.py) writes `build/verification/proofs-<isa>.json`.

| Check | Passes when |
|---|---|
| Registration | The entry is well formed, the function's document has Caller must, Function does and Function never, and the generated statement files and `### Proofs` bullets match the registration |
| Statement | `Registered/<ISA>/<function>/Statement.lean` elaborates from the independently pinned checkout |
| Callees | Every call of the function in `build/linux-<isa>/calls.txt` reaches a registered function that passes every check, or `crypto_sha256`, whose asm-crypto theorems pass the axiom audit and whose object passes the built code check |
| Axioms | `Registered/<ISA>/<function>/Axioms.lean` finds only `propext`, `Classical.choice` and `Quot.sound` for each theorem of the entry, and no Lean source in its import closure fails the source scan |
| Kernel replay | `leanchecker --fresh Registered.<ISA>` replays every theorem and its dependencies with Lean 4.36.0 |
| Built code | The artifact check and the image generators of the ISA agree with `build/` of the same commit, on each target, and each text section that holds the image has alignment at least 8 |

- The `equal` cell of a function and ISA is ticked when all six checks pass, the built code check on every supported OS of the ISA.
- The public trace and non-vacuity theorems are part of the statement and axiom checks of their entry.
- A call cycle passes the callee check when every function on it is registered and passes its own checks. The joint induction of the Merkle helpers over their cycle is part of their Lean proofs.
- The source scan, [check_lean_sources.py](../tests/runner/check_lean_sources.py), rejects `sorry`, `admit`, `native_decide`, `decide +native`, `bv_decide`, an `axiom` declaration and `debug.skipKernelTC` in every Lean file of the repo.
- [check_lean_dependencies.py](../tests/runner/check_lean_dependencies.py) checks the Lake pins, the vendored EthLib files, asm-crypto's model submodules and that `platform/deps.sh` builds the asm-crypto commit of the Lean pin.
- CI also builds every Lean module of each ISA (`Modules.<ISA>`) and the audit file `tests/runner/lean/Check<ISA>.lean`. A failure fails the run but does not clear a cell whose own checks passed.
- The ARM64 built code check also reads the macOS runner. The `macos` job links it and uploads it as `runner-macos-arm64`, and the ARM64 group downloads it.
- The `reference` group builds the shared modules, runs the reference axiom audits and runs the function vectors against the Lean references.
- [test_proof_checks.py](../tests/runner/test_proof_checks.py) shows that the checks reject an added assumption, another machine, an extra axiom and a text section alignment of 4.

## Run

```bash
export PATH=$HOME/.cache/asm-lean/lean-4.36.0/bin:$PATH
docker run --rm -v "$PWD:/src" asm-ssz-build platform/build-all.sh
tests/runner/check_proofs.sh fetch
tests/runner/check_proofs.sh check x86_64 arm64 riscv64
tests/runner/check_proofs.sh check --vectors ~/.cache/asm-ssz/vectors reference
```

- `--skip STEP,...` leaves out steps for a quick local run. A skipped step never counts as passed.
- The steps are `statement`, `axioms`, `callee_audit`, `kernel_replay`, `built_code`, `audit_files`, `modules` and `reference_vectors`.

## Trust

- Lean 4.36.0, its kernel and `leanchecker`.
- The ISA models and their assumptions: [x86-64](models/x86-64.md), [ARM64](models/arm64.md), [RISC-V](models/riscv64.md).
- The operating system: no user address reaches 2^56. The contract entries take their address end bounds from it (the Assumptions of each model).
- The asm-crypto theorems of `crypto_sha256` at the pinned commit. CI replays and audits them, but their statements are asm-crypto's.
- The Python checks: the source scan, the artifact checks and the image generators.
- The vendored SSZ modules and the EthLib modules they import through asm-crypto match the pinned upstream bytes. [check_lean_dependencies.py](../tests/runner/check_lean_dependencies.py) checks their recorded SHA-256 digests.
- The CI cache of Lean build folders. Lake rebuilds a module when its source or imports change, so each cached file is trusted to match its source.

## Coverage

<!-- CI generates the coverage table here. -->

<!-- End of the coverage table. -->
