# asm-ssz proof CI wiring: handoff

Status: built and dry run (2026-12-04). Nothing committed or pushed.

## Files

- lean/verification-scope.json: new key `equal` (the registration). make_registration.py here wrote it once.
- tests/runner/proof_registration.py, generate_proof_files.py (--check), check_lean_sources.py,
  check_proofs.py, check_proofs.sh, test_tick_tables.py, test_proof_checks.py (new).
- tests/runner/check_lean_dependencies.py: asm-crypto submodule check, deps.sh pin = manifest pin.
- tests/runner/tick_tables.py: --proofs DIR, `equal` cells, docs/verification.md coverage table.
- tests/runner/panels.py: label for the `proofs` job. tests/runner/README.md: rows.
- tests/runner/lean/Registered/**, Registered.lean, Modules/*.lean, Modules.lean (generated).
- lean/{Reference/SszReference,Models/SszModels,Proofs/SszProofs}.lean (generated roots).
- lakefile.toml: lean_lib SszRegistered.
- .github/workflows/ci.yml: `proofs` matrix job (x86_64, arm64, riscv64, reference); results needs it.
- docs/verification.md (new), docs/models/*.md (template), docs/reference/*.md (generated Proofs bullets).
- platform/deps.sh: asm-crypto pin 6df4597 -> c277755.

## Decisions

- Expected statement written out with the shared machine constructor, image routine, ABI arg list, contract readable/writable/stackBound; step bound by name.
- leanchecker needs a merged EthLib root first in LEAN_PATH (check_proofs.merged_lean_path).
- Lake replays `#print axioms` info lines from cached builds.
- Non-vacuity is checked when registered; RISC-V ssz_verify_merkle_proof has none.
- A WIP sorry file blocks only entries whose import closure contains it; it fails the run.

## Regenerate after proof agents change files

python3 -I tests/runner/generate_proof_files.py   (Modules/* and the roots follow the file list)

## Dry run (local Mac, --skip modules; RISC-V also audit_files)

- x86-64 5/5, ARM64 5/5, RISC-V 5/5 pass all six checks; 11 functions not registered.
- Kernel replay: x86-64 419 s, ARM64 635 s, RISC-V 1535 s.
- Run 1 of RISC-V showed registration false: another agent rewrote docs/reference at 01:40 during the run. Rerun passed.
- Run exits 1: WIP sorry files (ARM64 ssz_level_root/Call2, RISCV64 MerkleRecT, encode_value files) and generated roots drift.
- Preview of tick tables and heatmap: scratchpad preview/ (preview.sh).

## CI fixes run (2026-12-04)

Causes of the cold run failures and the changes:

- x86_64: real cause. generate_x86_64_ssz_image.py took instruction starts from `objdump -d` with a regex that matched every `addr:` line. GNU objdump (Ubuntu runner) puts the bytes of an instruction longer than 7 bytes on extra lines with no mnemonic, so it gave false starts (for example 0x191) and different Coverage/*.lean files than LLVM objdump (macOS). Fix: only lines with a tab between the bytes and the mnemonic count. Checked: `--check` passes on macOS (LLVM objdump 21) and in ubuntu:24.04 amd64 (GNU objdump 2.42); the two give the same starts below the zero table.
- arm64: check_arm64_ssz_artifacts.py reads build/macos-arm64/runner, which only the macos job links (tests/runner/macos.sh). Fix: the macos job uploads `runner-macos-<isa>`; `proofs` needs [build, macos] (runs when build succeeded, not cancelled), and the arm64 group downloads runner-macos-arm64 into build/macos-arm64. The check now says which runner is missing. The same cold run also failed `lake build Modules.ARM64` on WIP files (ssz_subtree_root.Zero2, ssz_encode_value.PBits): proof agent work, not CI.
- reference: the vectors artifact held only *.bin. Fix: the build job uploads vectors/manifest.txt too (linux, windows and macos jobs list *.bin only, so they are unchanged).
- x86_64 run also showed `0 of 5`: the built_code failure above clears every function.

Other changes:

- tests/runner/text_alignment.py (new): text section alignment of ELF, COFF, Mach-O objects; check_{x86_64,arm64,riscv64}_ssz_artifacts.py require alignment >= 8 for ssz.o of every target and a zero table offset that is a multiple of 8 (RISC-V also: image starts at .text offset 0). Local: all 7 targets 16, offsets x86 0x20f8, ARM64 8336, RISC-V 7264. test_proof_checks.py rejects alignment 4 copies (ELF, COFF, Mach-O) and offset 0x44.
- check_proofs.py callees: a call cycle passes when every function on it passes its own checks (needed for the x86 joint Merkle recursion; before, any cycle failed).
- tests/runner/sync_registration.py (new): one command for the registration.
- docs/verification.md: sync, machines per function, aligned machine, cycle rule, macOS runner.

Rerun the sync as theorems land:

    python3 -I tests/runner/sync_registration.py          # writes lean/verification-scope.json, runs generate_proof_files.py
    python3 -I tests/runner/sync_registration.py --check  # exit 1 when out of sync

- Registers function+ISA when Ssz.<ISA>.<f>.equal and .publicTrace/.public_trace are declared in the sources and both have `#print axioms` in tests/runner/lean/Check<ISA>.lean; adds Witness/Example.nonvacuous when declared and audited.
- Keeps reviewed step_bound/machine/facts of existing entries; new entries take them from the `equal` type with full names (resolver over this repo's declarations); ARM64 `Contract.machine spec N ...` gets the findFunction? offset fact. Lists entries it cannot derive.
- Removes entries whose theorems are gone.
- Today it would register, when their public traces are audited: x86 ssz_hash_tree_root with step bound Ssz.X86_64.ssz_hash_tree_root.stepBound and machine Ssz.X86_64.ssz_hash_tree_root.alignedMachine; ARM64 helpers with Ssz.ARM64.Contract.machine <spec> <offset> Ssz.ARM64.MerkleRec.<leaf|root|sub>Args; RISC-V helpers with Ssz.RISCV64.MerkleRec.<Leaf|Root|Sub>.machine (Ssz.Contract.L0.recursiveStack .riscv64).

Registration now: x86-64 8 (hash_pair, value_level, child_level, level_leaf, level_root, subtree_root, get_generalized_index, verify_merkle_proof); ARM64 5 and RISC-V 5 (hash_pair, value_level, child_level, get_generalized_index, verify_merkle_proof).

Cold run risks:

- Generated roots (Modules/*.lean, lean/*/Ssz*.lean) drift whenever a proof agent adds a file; rerun the sync (or the generator) right before the debug commit.
- check_lean_sources.py fails the run on WIP sorry files (today: lean/Proofs/SszProofs/X86_64/ssz_encode_value/FK.lean line 40), and Modules.<ISA> fails on WIP files that do not build.
- proofs now waits for both macos jobs (macos-15-intel queue time adds to the wall time).
- Not run here: the full check_proofs.sh per ISA, kernel replay of the 3 new x86 entries, the reference vectors from the artifact.
