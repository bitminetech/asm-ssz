# ssz_verify_merkle_proof ARM64 handoff

Goal: Ssz.ARM64.ssz_verify_merkle_proof.equal, public_trace, Example.nonvacuous in
lean/Proofs/SszProofs/ARM64/ssz_verify_merkle_proof/.

## Facts found
- Function at text offset 7968, 364 bytes, ENTER/LEAVE 224 (96 + 128). LEAVE at 8304, RET 8328.
- Dump of decoded words: scratchpad agent-arm64/vmp/dump.out (one line per instruction).
- Exits: 8284 mov x0,#24 (g = 0); 8292 mov x0,#29 (depth 0); 8300 mov x0,#30 (count != depth).
- Loop head 8100 (cmp x24,x20; b.hs 8220). Bit set path 8128 (copies 8128 rs19 rd9, 8144 rs11 rd10, b 8196);
  clear path 8164 (rs11 rd9), 8180 (rs19 rd10). Call at 8204 (relocation). 8208 add x19,#32; 8212 add x24,#1; 8216 b 8100.
- Compare 8220..8268, str [x23] 8272, mov x0,#0 8276, b 8304.
- Stack: fp = S - 224; ByteList at fp+96 (data fp+120), node fp+184; sha stack fp-416 = S-640; bound 640 exact.
- Callee result cells only; perms of sha stack/output after call are NOT in ShaReturn: prove via runWords (PermittedWords).

## Plan
Shared (instr lemmas, perm keep, sha_seg_keep, clz), Code, Entry, Prologue, Loop, Final, Result, Call, Equal, Public, Example.

## Status
- (start) nothing built yet.

## Milestone 1 (built, each with b.sh <Module> in scratch vmp/)
- Exec (exec lemmas new forms), Keep (Keep, permitted_keep, runWords_keep, sha_seg_keep),
  Code (all instrAt facts, EnterCode 7968 224, LeaveCode 8304 224, 5 CopyCodes, plain_at, call_site),
  Step (Ctx, step_* for reg/flag/branch: RegOut, PairOut, FlagOut, JumpOut; events plainEv/oneEv/pairEv),
  StepMem (memBytes, step_str, step_copy), StepCall (Frame, inStack_iff, step_call, callEv/callFoot/callMsg),
  Climb (stepNode, climbN, climb_all, reference_eq by cases), Bits (clz/depth, flags_z/c, shift_bit),
  Ends (enter_start, leave_end).
- Trap: Scratch module approach: put a temporary Scratch.lean in my folder and lake-build it (chk.sh fails on EthLib).
- Trap: omega on n / 2^k: generalize the quotient first.
## Next: Body (MEntry, prologue to loop or exits), Loop (iteration + induction), Final, Call, Equal, Public, Example.
## Milestone 2 (built, no sorry): Defs (MEntry, LoopInv, traces), LoopHead, LoopCopy, LoopStep (iteration),
  Loop (loop_run induction, ownS filter), Final (final_run: compare, str valid, LEAVE walk).
- Coordinator: walk reference Ssz.Reference.verifyWalk landed; Climb.walk_eq ties climbN to it (matches the
  assembly exactly). Use Ssz.Proofs.Reference.VerifyWalk.result_iff_walk in Equal.
- Trap: goals show `x n`; `simp only [x]` before rewriting with RegOut.other (gpr form).
## Next: Paths (pre + exits A/B/C + ok whole walk), Entry (contract -> MEntry), Equal, Public, Example.
## Milestone 3 (built): Setup (setup_run -> LoopInv 0), Main (Done, ownTraceOf/ownTrace, callsOfV, Outcome, PathRun,
  pre_run, exit_b, exit_fall, path_zero), Paths (pre_depth, path_root, pre_count, path_len, path_ok, run_all).
- Trap: failing simp/rfl on big terms took 270-380 s before reporting; keep steps small, use rw with explicit eqs.
- Trap: `x n` vs `.gpr n#5` forms; RegOut.val may reintroduce `x n`.
## Next: Entry (contract -> MEntry entry_of, value bridges), Footprint (ownTrace accesses Ok), Equal, Public, Example.
## Milestone 4: Entry, EntryOf built. Written, not yet built (image rebuild in progress after coordinator's
  ssz_subtree_root change): Footprint (EvGood structure, explicit fa_cons lists; trial-unification `ev_auto`
  hit max recursion, do not use), Bound (own_len), Result (result_of via result_iff_walk + walk_eq),
  Equal (equal, stepBound = 58 + 6286*count), Public (public_trace), Example (nonvacuous).
## DONE: all 26 files build; equal, public_trace, Example.nonvacuous axioms = [propext, Classical.choice, Quot.sound].
