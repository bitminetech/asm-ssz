# Verification

How CI checks the Lean proofs of asm-ssz, and which claims they cover (ARCHITECTURE.md sections 8 and 10).

## Registration

- File: [lean/verification-scope.json](../lean/verification-scope.json), key `equal`.
- Each function has its contract, `Ssz.Contract.<Name>`, from [lean/Reference/SszReference/Contract/](../lean/Reference/SszReference/Contract/).
- Each function and ISA with an entry has a claim. The entry names the theorem `Ssz.<ISA>.<function>.equal`, the instruction bound, the expected machine, the public trace theorem, the non-vacuity theorem and the modules that hold them.
- A function and ISA without an entry has no claim. Its `equal` cell stays empty.
- Each ISA lists its targets, its machine, its external callees and its assumptions, with who establishes each.
- The per-ISA files `lean/Proofs/SszProofs/<ISA>/scope.json` are the proof notes. The checks do not read them.
- [generate_proof_files.py](../tests/runner/generate_proof_files.py) writes the statement checks, the axiom audits, the library roots and the `### Proofs` bullets from the registration. Its `--check` mode fails when a generated file differs.

## Expected statements

- The expected statement of an entry is `<contract>.spec.Equal .<isa> <bound> <machine>`.
- The machine is written out: the shared contract machine of the ISA, the routine or offset of the function in the Lean image, the argument registers in ABI order, and the contract's `readable`, `writable` and stack bound.
- On ARM64 a fact also ties the offset to the function table of the Lean image.
- Each statement check is one file, `tests/runner/lean/Registered/<ISA>/<function>/Statement.lean`. It holds one `example` per statement, so a theorem with another type or one more assumption does not elaborate.
- The public trace statement is `<contract>.spec.PublicTrace <machine>`.
- The non-vacuity statement is `∃ e m a, <contract>.spec.entry m a ∧ <machine>.admissible e m a`.
- The user reviewed the expected statements, the contracts and the machines they name. This review is assumed. CI does not check the statements against definitions pinned outside the repo.

## Checks

[check_proofs.sh](../tests/runner/check_proofs.sh) runs them. [check_proofs.py](../tests/runner/check_proofs.py) writes `build/verification/proofs-<isa>.json`.

| Check | Passes when |
|---|---|
| Registration | The entry is well formed, the function's document has Caller must, Function does and Function never, and the generated statement files and `### Proofs` bullets match the registration |
| Statement | `Registered/<ISA>/<function>/Statement.lean` elaborates |
| Callees | Every call of the function in `build/linux-<isa>/calls.txt` reaches a registered function that passes every check, or `crypto_sha256`, whose asm-crypto theorems pass the axiom audit and whose object passes the built code check |
| Axioms | `Registered/<ISA>/<function>/Axioms.lean` finds only `propext`, `Classical.choice` and `Quot.sound` for each theorem of the entry, and no Lean source in its import closure fails the source scan |
| Kernel replay | `leanchecker --fresh Registered.<ISA>` replays every theorem and its dependencies with Lean 4.29.1 |
| Built code | The artifact check and the image generators of the ISA agree with `build/` of the same commit, on each target |

- The `equal` cell of a function and ISA is ticked when all six checks pass, the built code check on every supported OS of the ISA.
- The public trace and non-vacuity theorems are part of the statement and axiom checks of their entry.
- The source scan, [check_lean_sources.py](../tests/runner/check_lean_sources.py), rejects `sorry`, `admit`, `native_decide`, `decide +native`, `bv_decide`, an `axiom` declaration and `debug.skipKernelTC` in every Lean file of the repo.
- [check_lean_dependencies.py](../tests/runner/check_lean_dependencies.py) checks the Lake pins, the vendored EthLib files, asm-crypto's model submodules and that `platform/deps.sh` builds the asm-crypto commit of the Lean pin.
- CI also builds every Lean module of each ISA (`Modules.<ISA>`) and the audit file `tests/runner/lean/Check<ISA>.lean`. A failure fails the run but does not clear a cell whose own checks passed.
- The `reference` group builds the shared modules, runs the reference axiom audits and runs the function vectors against the Lean references.
- [test_proof_checks.py](../tests/runner/test_proof_checks.py) shows that the checks reject an added assumption, another machine and an extra axiom.

## Run

```bash
export PATH=$HOME/.cache/asm-lean/lean-4.29.1/bin:$PATH
docker run --rm -v "$PWD:/src" asm-ssz-build platform/build-all.sh
tests/runner/check_proofs.sh fetch
tests/runner/check_proofs.sh check x86_64 arm64 riscv64
tests/runner/check_proofs.sh check --vectors ~/.cache/asm-ssz/vectors reference
```

- `--skip STEP,...` leaves out steps for a quick local run. A skipped step never counts as passed.
- The steps are `statement`, `axioms`, `callee_audit`, `kernel_replay`, `built_code`, `audit_files`, `modules` and `reference_vectors`.

## Trust

- Lean 4.29.1, its kernel and `leanchecker`.
- The ISA models and their assumptions: [x86-64](models/x86-64.md), [ARM64](models/arm64.md), [RISC-V](models/riscv64.md).
- The asm-crypto theorems of `crypto_sha256` at the pinned commit. CI replays and audits them, but their statements are asm-crypto's.
- The Python checks: the source scan, the artifact checks and the image generators.
- The CI cache of Lean build folders. Lake rebuilds a module when its source or imports change, so each cached file is trusted to match its source.

## Coverage

<!-- CI generates the coverage table here. -->

<!-- End of the coverage table. -->
