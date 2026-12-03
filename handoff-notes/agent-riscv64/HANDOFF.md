# RISC-V asm-ssz proofs handoff

Build: export PATH=$HOME/.cache/asm-lean/lean-4.29.1/bin:$PATH; lake build <Module> (one at a time).

## Built by agent 2 (all build)
- RISCV64/Seg.lean: Seg (segment: run prefix + accesses + count + calls + Auth), Done, trans/done/cast/refl,
  Seg.plain/call/sha, Done.ret, sha_path (CallerEntry -> ImageExecution + PermittedPath + CallResult + FrameResult).
- RISCV64/Ops.lean: per-op ∃t lemmas: sd, ld, addi, add, jal, ret (fetch permission from Placed).
- RISCV64/Mem.lean: writes (list of write64), read8/read64 lemmas, range'_split, canWrite_below/canRead_below.
- RISCV64/FrameMacros.lean: enter (F ≥ 96) / leave, slot sp k = sp - (96-8k), enter_read8/enter_read64.
- Machine.lean: accesses, dataBytes over accesses, stackUse = deepest accessed stack byte (+ stackUse_le).
- Scratch.lean in RISCV64 is a scratch file: delete before finishing.

- RISCV64/Copy32.lean: copy32 segment, copy_read8_in/out.
- ssz_hash_pair/Facts.lean (entry facts, StackOut), Pre.lean (entry -> jal, 34 instrs), Result.lean
  (msgBytes, msg_get, root_of_digest), CallEntry.lean (CallerEntry at the call): all build.

- DONE: ssz_hash_pair/{Run,Equal,Main}.lean. `Ssz.RISCV64.ssz_hash_pair.equal` and `public_trace` build;
  axioms [propext, Classical.choice, Quot.sound] (lake build CheckRISCV64). Footprint.lean (shared reads/writes
  from per-access Ok; dataBytes_congr). Axioms.lean, CheckRISCV64.lean, scope.json, docs updated.

## Next
- Non-vacuity of Admissible for hash_pair (not done).
- ssz_get_generalized_index (leaf, F=96 frame? check Listed/Static), then verify_merkle_proof.
  Listed.lean only exists for hash_pair: generate others with tests/runner/generate_riscv64_ssz_image.py.

## Traps
- Kernel "deep recursion" on long symbolic blocks: keep states existential (∃ t, Seg … ∧ facts).
- `simp` will not rewrite `s.reg 0#5`; use `simp [CPU.reg]` or explicit `if_neg`.
- bv_omega picks up all hypotheses; state small helper lemmas (fun a b => by bv_omega) when context is large.
- `exact h` against a goal over `accessTrace (callCode 64) c` can loop in unification: order goals explicitly.
- Never `rfl`/`decide` on terms with `imageSpan` (evaluates the crypto image): keep it abstract, use `span`.
- bv_omega in a big context is slow: state small standalone lemmas (in_buf, in_sha1, ...).

## Notes for ssz_get_generalized_index (not started)
- Listed.lean exists. ENTER 0 (F=96 frame), loop over path steps with an inner bit-length loop; reference is
  @[irreducible] `reference` in Contract/ssz_get_generalized_index.lean (unfold it explicitly).
- Needs a loop invariant segment lemma: state at loop head `1:` as ∃-state + facts, prove one iteration as a Seg,
  then induction on remaining steps. New op lemmas needed: branch forms (bgeu, bne, beq, bnez), slli, srli, or, mul.
- Scratch.lean removed. Other agents' lake builds may be running; check `ps` before building.
