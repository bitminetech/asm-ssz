# ARM64 ssz_build_proof handoff

Folder: lean/Proofs/SszProofs/ARM64/ssz_build_proof/. Scratch: agent-arm64/bp/ (b.sh Mod1 [Mod2 ..] builds
SszProofs.ARM64.ssz_build_proof.<Mod>, retries on exit 143, log bp/build.log; dump.out = decoded words 7200..7960;
gen.py regenerates Code1..Code4 from dump.out (overwrites them, the enter_code/leave_code blocks were appended by hand)).
x86-64 loop invariant design: agent-x86_64/HANDOFF-build-proof.md (At31, Cr, passes, Ok768).

## Code facts (no relocations in 7200..7964; HPlain covers it)
- ENTER 96 = 192-byte frame (enter_code 7200 192), LEAVE at label 90 = 7936 (leave_code 7936 192), RET 7960.
- Locals: slot SP+96, range SP+128, index SP+144, pass SP+152, q SP+160, step SP+168, bits left SP+176,
  tree depth SP+184. x19 ctx, x20 level, x21 value, x22 branch, x23 scratch, x24 gindex word, x25 root node,
  x26 D, x27 used, x28 work.
- Head 7228..7264, checks: 7268 cbz x24 -> 82 (7908, 0x18 NOT_A_GINDEX); 7272 cmp x24,#1; 7276 b.eq -> 81
  (7900, 0x1d ROOT_HAS_NO_BRANCH); 7280 ldr x9,[x23]; 7284 ldr x10,[x25,#64]; 7288 cmp; 7292 b.lo -> 80
  (7892, 1 BUFFER_TOO_SMALL); 7296..7368 SETUP_CTX (adr at 7364 -> text 8336, same zero table as htr);
  7372 clz, 7376 movz 63, 7380 sub x26; 7384 str xzr [sp,#152]; label 30 = 7388.
- Labels: 70 = 7832, 79 = 7884 (OK), 80 = 7892, 81 = 7900, 82 = 7908, 83 = 7916, 84 = 7924, 85 = 7932, 90 = 7936.
  value_level BL and child_level / subtree_root BLs: see dump.out (bl offsets).

## Built (Run 1 of build_proof, 2026-12-04; no sorry; not yet in CheckARM64)
- Code1 (7200..7396 + enter_code), Code2 (7400..7620), Code3 (7624..7832), Code4 (7836..7960 + leave_code).
- Facts: argList [type, value, gindex, scratch, branch], machineA (shared machine at 7200 + base % 8 = 0),
  Adm (4880), s0/S0 (frame 192), F18, rT rV rG rS rB, reg0..reg4, fit, room, stack_iff, frame_within, notStack,
  m0_byte, rd0, rdok0, S0_dist.
- Head: m0, gW (index word), nOff, rootI, nodeA, headTr, HeadOut (pc 7268, x0, x20, x21..x25, pstate),
  head_steps (needs RdOk for rG+0, rT+8, rT+40).
- Check: szW, needW, tail_end (LEAVE 96), tail_status (MOVZ x0 + B 90f + LEAVE, any status label),
  ChkEv, ChkEnd, `checks`: HeadOut -> one of 7908 (gW = 0) / 7900 (gW = 1) / 7892 (CC true) / 7296 (CC false),
  events ≤ 7, memory m0, registers but x9/x10 kept.

## NEXT
1. Vals (copy htr Vals/Close1 pattern): gW_val = ofNat (gindexAt m a.gindex) (gindex bytes readable: Within a.gindex 8),
   desc values, nodeA_val, needW_val, szW_val, cc_iff (scratchNeed). Note readable includes Within a.branch 8.
2. Run: head_all (ENTER + head_steps, W0 = Wr with no caller bytes; frame_byte for k < 192).
3. Refusals: for the three ends, result via BuildProofWalk.result_iff_walk + unfold buildProofWalk
   (index = 0 -> NOT_A_GINDEX, = 1 -> ROOT_HAS_NO_BRANCH, ¬scratchOk -> BUFFER_TOO_SMALL); index m a = gindexAt m a.gindex.
   Good: ChkEv events are pev / readable loads (ok_rd); good_enter/good_leave with frame 192.
4. SETUP_CTX at 7296 (same words as htr 6492..6564 but x23 base, x25 node): reuse htr setup ideas (memB, CallSetup*,
   CtxFor needs fields_nowrap: DescriptorEnd.BuildProof.fields_nowrap exists).
5. Pass loop: x86 design (At31 invariant, two passes, proofLevels/check_eq/write_pass_ok); subtree calls at
   tight bound subT = 368l+272 (TDefs subSpecT/subMT; 192 + subT 12 = 4880 exactly? check: 368*12+272 = 4688,
   4688 + 192 = 4880, exact fit).
