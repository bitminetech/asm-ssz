# x86-64 asm-ssz proofs handoff

## State (2026-12-03, end of run 2)
- PROVED: `Ssz.X86_64.ssz_hash_pair.equal : Ssz.Contract.HashPair.spec.Equal .x86_64 stepBound machine`,
  `Ssz.X86_64.ssz_hash_pair.publicTrace`, `Ssz.X86_64.ssz_hash_pair.Witness.nonvacuous`.
  Axioms: propext, Classical.choice, Quot.sound. Files: lean/Proofs/SszProofs/X86_64/ssz_hash_pair/.
- Coverage DONE: lean/Models/SszModels/X86_64/Coverage.lean builds (largest part DecodeValue 122 s).
  Coverage/Check.lean (defs, Cert, cert_decodes) + 16 generated modules (instruction starts from objdump,
  chunks of 48 checked by decide +kernel). Generator: tests/runner/generate_x86_64_ssz_image.py (also --check).
  Original whole-scan `Routine.check` is too slow for decode_value (>15 min, 4 GB); kept in Check.lean, unused.
- All modules build: `lake build SszProofs.X86_64.ssz_hash_pair.Witness SszModels.X86_64.Coverage SszProofs.X86_64.Branch`.
- Other 15 functions: missing.

## Shared modules (lean/Proofs/SszProofs/X86_64/)
- Machine.lean: Env (link, cpu, authority, bound), Admissible, stack, code, accessOf/extraAccesses, observe,
  accessList, dataBytes, calls, stackUse, project, closes, Exec, Returned, SamePublic, `machine`.
- Exec.lean: Run.final, Run.prefix, finished_unique, closes_* lemmas, observe_append, dataBytes_append/congr,
  stackUse_le, mem_dataBytes.
- ShaRun.lean: `sha_part` (CallerEntry at link.sha -> ShaPart: run, CallResult, count, closes, accesses = callEvents,
  depth, noCalls).
- Straight.lean: `listed` (static decode check), `Straight` (per-state facts), blockOk_of_straight, routineAt_eq.
- Frame.lean: run_block_instrs, enterCode/leaveCode final states, accesses, RSP lists.
- Access.lean: accessOf for push/pop/ret/call/load/store/movReg/lea/bin reg-imm/reg-reg.
- Bridge.lean: u64_read(_local) (contract u64 = x86 load), store_nat_outside/copy, copy4_inside/outside, ofNat_add_lit.
- Witness.lean: writeSeg, linkedMem, linked_loaded (memory with code loaded, for non-vacuity).
- Branch.lean: jcc_taken, jcc_not, jmp_step, cmpRegReg_step, cmpRegImm_step (not yet used).

## Method that works (fast)
- Straight-line blocks: `simp only [step lemmas, live]` then `simp (config := {decide := true}) [Regs.get_set_ne, ..., BitVec.add_assoc]`.
- TextLoaded after stores: `repeat (first | with_reducible refine (textLoaded_store ?_).mpr ?_ | with_reducible exact text | exact apart _ (by decide) (by decide))`.
- Address arithmetic: convert to Nat (`toNat_ofNat_lt`, `rsp_sub`, `stack_iff`) then omega; `bv_omega` for x - 56 + 8 = x - 48.
- Scratch single-file check without lake: scratch lean.sh (LEAN_PATH with merged EthLib symlink tree scratch/merged;
  rerun mkpath.py after new EthLib oleans appear).

## Plan for ssz_verify_merkle_proof (next)
1. Code listing with `listed` per straight segment; label offsets 1:, 2:, 3:, 5:, 81:, 82:, 83:, 90:.
2. Missing step lemmas: test reg reg, bsr, bt reg reg, inc, add reg imm, movq imm -> mem, xor reg mem, or reg reg,
   setz, movzbl; branch lemmas exist in Branch.lean. A run with branches: compose `Run.local` steps by hand.
3. Main path: COPY32 leaf -> rsp+88, header words at rsp (88, 24, 64), loop D = bsr(gindex) times:
   COPY32 node/branch into rsp+24/rsp+56 by bit, call crypto_sha256 with input = own stack ByteList [rsp, rsp+88),
   output rsp+88. CallerEntry: the callee stack region [rsp-8-504, rsp) is apart from input [rsp, rsp+88).
4. Loop invariant over k: node bytes at rsp+88 = Reference fold over the first k branch nodes; rbx, r15, rsp;
   closes: each ShaPart closes (d+1) -> d; accessList = concatenation; stack use 704 = 8 + 48 + 136 + 512.
5. Reference: Ssz.Proofs.Reference.Adapters.verifyMerkleProof_ok/_error relate the adapter to EthLib.
- get_generalized_index needs a descriptor-walk = EthLib getGeneralizedIndex theory; none exists yet.

## Traps
- Other agents build in same workspace; never bare lake build; never pipe lake into `head` (SIGPIPE kills it).
- `exact text` against a non-matching TextLoaded goal times out in whnf; use with_reducible.
- `rfl` on routineAt or textByte matches hits max recursion (array literal sizes); use routineAt_eq / routineAt_member.
- `++` is left associative: write `a ++ (b ++ c)` when splitting membership.
- abbrevs inside a `section` with `include h` (T0, T1, T2) do not take h; theorems do.
- rep movs in x86lean is one byte per step (rip stays).
- Python str.replace edits once dropped a file tail; check `tail` after edits.
- tests/runner/lean/CheckX86_64.lean cannot run with `lake env lean` (EthLib split; lakefile roots list only
  CheckRISCV64). Use the scratch lean.sh or add it to the lakefile (not ours to change).
