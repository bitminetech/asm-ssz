# ssz_verify_merkle_proof RISC-V proof handoff

Folder: lean/Proofs/SszProofs/RISCV64/ssz_verify_merkle_proof/. Build one module with
scratchpad/agent-riscv64/b.sh <Module> (prints errors; log in /tmp/claude-501/vmp_build.log).

## Built (no sorry)
- Ops2.lean: plainOp, branch/br_t/br_f, jump, setReg, srli, andi, xor, or, srl, sltiu.
- Facts.lean: args, bound 704, Adm, StackOut (704), Facts (regs a0..a4, buffers, header, StackOut incl. stN per node), u64At_lt.
- Ref.lean: hashStep, climbFrom, climb_eq, nodeVal (+_zero, _succ), beq_iff, checkChunk(s)_of,
  ref_zero (24), ref_one (29), ref_len (30), ref_ok (.ok (if nodeVal m a cnt = rootAt m root then 1 else 0)).
- Pre.lean: span, fr S k := ofNat (S-224+k) (canonical frame address), sp_fr, stack_fr, Out, Slots, pre0 (ENTER + ld s3).
- Exit.lean: Fin, leave90 (LEAVE at 0x1ac6), AtExit, exitAcc, exitAt (li a0 + optional j + LEAVE).
- Depth.lean: depthIter/depthAcc, depthLoop (bit-length loop, Nat/BitVec shift lemmas).

- Ref.lean now routes outcomes through Ssz.Reference.verifyWalk (coordinator 2026-12-03):
  hashStep_eq (= verifyStep), climbFrom_eq (= verifyClimb), ref_walk. Walk matches asm in all branches.
- Setup.lean: notStack_of_out, read64_out, acc1/stage1, run81, run82, acc2/stage2.
- Head.lean: Head invariant (pc 0x19ce, s1..s6, r8, r27, slots, hdr at fr 0/8/16, node rootAt at S-224+88, Out),
  rootAt_of, copy_* / write_root_out frame lemmas, fr_lit*, frW/frR/frA, run83, setupAcc/acc3/steps3, toHead.
- CallEntry.lean: msgOf, shaMsg, call_entry (CallerEntry for the loop call).
- Copies.lean: Mid, copyFrame. BodyPre.lean: bitOf, bit_test, callTail, bodyPre (head -> sha entry, both bit cases).
- Body.lean (building): ShaCond, shaT (canonical sha trace), shaT_eq, root_of_digest, body (one level).

## Plan
Setup (0x196c..loop head 0x19ce), CallEntry (loop call), Body (one level), Loop (induction),
Compare (0x1a7c..), Run (4 outcomes), Foot (Ok of accesses), Main (equal, public_trace).
SHA trace: per-level trace is the same (public regs 1,2,10,11 and payload address same) -> use
canonical T(base, sp) := if h : ∃ c msg, conds then accessTrace (callCode 64) (choose) else [].

## Traps
- listing literal `0x0` is not `0#64` for rw: use `add0 : x + 0x0 = x`.
- `simp` on `u.reg 0` needs `[CPU.reg]`.
- Except do-notation: simp only [ok_bind, pure_ok, throw_err, err_bind, beq/bne facts] (Ref.lean).

## DONE (2026-12-03)
- Compare.lean (compare: loop end, word compare, valid store, exit), Loop.lean (loopAcc, loopSteps, loop induction),
  Run.lean (runAcc/runSteps/runCalls, run: 4 outcomes, contract result), Foot.lean (footprint Ok of every access,
  incl. ok_sha for the canonical shaT), Main.lean (stepBound = 400 + count*(30 + callSteps 64), machine, equal,
  public_trace). All build; axioms of run/equal/public_trace: [propext, Classical.choice, Quot.sound].
- Body.lean takes ~240 s to elaborate; others < 40 s.
- Not done: registration in Axioms.lean, CheckRISCV64.lean, scope.json (read-only for this agent; lines in report).
