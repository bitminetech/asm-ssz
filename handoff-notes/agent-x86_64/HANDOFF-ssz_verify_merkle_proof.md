# Handoff: Ssz.X86_64.ssz_verify_merkle_proof.equal

Folder: lean/Proofs/SszProofs/X86_64/ssz_verify_merkle_proof/
Built (lake): Walk, Steps, Code, Copy, Entry. Piece checks with scratch lean.sh.

## Files
- Walk.lean removed: use Ssz.Reference.verifyWalk/verifyClimb and VerifyWalk.result_iff_walk (lean/Proofs/SszProofs/Reference/VerifyWalk.lean).
- Steps.lean: new step lemmas (testRR, bsr, bt (btFlags), inc, addRR, addRI, stImm, xorRM, orRR, zeroD, sete,
  movzbl, movImmD), accessOf lemmas, bsr_index (bitScanReverse = log2).
- Code.lean: segments with offsets (enter 0, chk1 17, jz1 23, chk2 29, jz2 36, chk3 42, jne3 49, init 55,
  cmpL 132, jae5 135, sel 141, jnc 160, copyL 162, jmpL 222, copyR 224, prep 284, call 292, next 297,
  jmpB 304, cmpB 309, jmpOk 365, e81 367 j81 372, e82 374 j82 379, e83 381, leave 386, ret 403);
  listed theorems; pcAt, block_run, one_run, pc_jump, pc_next, pc_canonical.
- Copy.lean: COPY32 facts/access/rsp/straight (copyMem, copyAcc), copyMem_nat.
- Entry.lean: machine, Setup, R facts, Keep (bytes outside [R-696,R-48) = pushMem), keep_* lemmas.
- Piece.lean: Piece (run, acc, len, closes, depth<=704, calls), append, block_piece, one_piece, Safe.

## Plan
- Blocks.lean: facts lemmas per block. Pre.lean: ENTER..init -> Head 0. Loop: Head k -> Head (k+1).
- Head invariant: rip pcAt 132, rsp = ofNat(R-184), r15=k, rbp=D, r12=g, r13=root, r14=valid,
  rbx=ofNat(B+32k), Keep mem, header words 88/24/64 at R-184.., rootAt mem.read (R-96) = cur,
  verifyClimb g k cur (nodes.drop k) = verifyClimb g 0 leaf nodes, D = log2 g.
- sha accesses made public by same_call_events against a reference Cpu (refCpu link R).
- stepBound m a = 59 + branchCount * (30 + callSteps 64).

## Progress (milestone 2)
- Built: Steps, Code, Copy, Entry, Piece, Blocks, Tail (cmpB facts, setz_val, movImmD_facts), Pre (T0..T6 with
  pieces, t2_eq/t4_eq/t6_eq give the three branch rips), Head (Head structure, init_gen/init_piece -> Head 0 leaf).
- Next: Loop1 (Head k -> Mid at 284, copy order by bit), Loop2 (call, sha_part, next, jmpB -> Head k+1),
  Loop3 (induction), Exit (cmp, cmpB, LEAVE, ret; errors), Equal, Witness.
- Traps: GPR list membership: use `by simp [scratch]` not decide. Avoid `congr 1` on BitVec.ofNat goals (recursion);
  use congrArg (BitVec.ofNat 64) (by omega). Work on generic states (init_gen) to avoid whnf timeouts.

## Progress (milestone 3)
- Built: Loop1 (head_sel, copies -> Mid), Call (prep_piece, call_facts, caller_entry, sha_public with refCpu/shaAcc),
  Turn (turn: Head k -> Head (k+1) as Piece with iterAcc/iterLen + Safe).
- Next: Loop.lean (induction over k to Head D), Exit.lean (final cmp/jae taken, cmpB, LEAVE, ret; three error
  paths), Equal.lean (guarantees via VerifyWalk.result_iff_walk), Witness.lean.
- Trap: lit_eq rewrites a numeral to BitVec.ofNat 64 (raw literal) which omega mis-reads; use
  `show (0x20 : Val) = BitVec.ofNat 64 32 from rfl` instead.
- Built (milestone 4): Loop (loop induction, walk_done, loopAcc/loopLen, loopLen_le), Leave (leave_tail, ret_tail,
  Saved), Exit (exit_ok with cmp_zero, err_move, err_jump).
- Next: Final.lean (finish lemma + four paths), Equal.lean, Witness.lean.
- Milestone 5: Piece now has call count parameter c (field ncalls); Final (finish + path_zero/root/length/ok,
  path_ok needs maxHeartbeats 2000000), Equal.lean (stepBound = 59 + branchCount * (30 + callSteps 64), equal,
  publicTrace), Witness.lean (gindex 2, one branch node). Final/Equal/Witness written; first full build
  running after image rebuild (subtree_root immediate change by coordinator).

## DONE (end of run)
- `lake build SszProofs.X86_64.ssz_verify_merkle_proof.Axioms` builds: equal, publicTrace, Witness.nonvacuous all
  depend on [propext, Classical.choice, Quot.sound]. No sorry/admit/native_decide/bv_decide/axiom in the folder.
- Not done by me (read-only for me): CheckX86_64.lean and scope.json entries.
