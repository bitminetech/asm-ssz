# RISC-V ssz_hash_tree_root / ssz_build_proof handoff

Build: scratchpad/agent-riscv64/htr.sh <Module after SszProofs.RISCV64.> (log htr.log). One build at a time.

## Findings
- STACK: MerkleRec.Joint needs rootStack l = 368 l + 576 at level_root; htr gives level_root 5024 - 128 = 4896 < 4992
  (l = 12). Tight bounds hold: rootT l = 368 l + 480, subT = rootT - 144, leafT = subT - 128.
  build_proof (frame 192?) gives subtree 4944 - 192 = 4752 = subT 12. DONE: ssz_hash_tree_root/Tight.lean
  (subStepT = copy of MerkleRec.subStep proof at subT; JointT; rootT_equal; subT_equal). Builds.
- ZERO TABLE: image offset 0x1c60 (same as serialize_size zv). Placed.aligned gives base % 16 = 0, so ctxZero % 8 = 0
  follows; no Admissible gap.
- READ FOOTPRINT GAP in MerkleRec.callStep: its `rd` needs every callee readable byte in R ∨ W ∨ Frame. The callees of htr
  read the zero table (image bytes), which are not in HashTreeRoot.readable. Plan: own variant callStepI with
  rd : ... → R ∨ W ∨ Frame ∨ Machine.image e p (image reads are dropped by dataBytes; canRead from adm.imageRead).

## Code (htr, image offsets)
- 0x15e0 ENTER 32 (F = 128, saved at sp+0x20..0x70), 0x15f8 mv s3,a1; mv s4,a3; mv s5,a2; ROOT_NODE 0x15fe..0x1610;
  0x1612 ld t0,0(s5); 0x1616 ld t1,0x40(s2); 0x161a bltu -> 0x16a8 (li a0,1) -> 0x16aa LEAVE (ret 0x16c2).
- 0x161e SETUP_CTX .. 0x1668 TOP_SLOT .. 0x1678 addi s6; moves; 0x1684 jal value_level.
- 0x1688 addi s7,s5,0x100; ld t0,0(s5); addi -256; sd 0(s7); moves; 0x16a0 jal level_root; 0x16a4 li a0,0; j 0x16aa.

## Files (ssz_hash_tree_root/)
- Tight.lean BUILT.
- BUILT: CallI (callStepI), Base, Pre (pre 0x15e0..0x161a, brSmall/brBig), Ctx/Ctx2/Ctx3 (ctxA/B/C, toCall1 -> St at 0x1684,
  W1 = enterWrites ++ scrW ++ slotW), Mem1 (mc1, keep lemmas, zero table zt_holds/zt_apart/zv_al), Setup1 (words1, ctx1,
  slot1, setup1 : Setup m mc1 a sp1 ∧ slotAt = topSlotRef).
- WRITTEN, not yet built: Call1 (call1 via callStepI + value_level.equal), Mid (After1, st1, mid 0x1688..0x16a0, W2),
  Call2 (mc2, mem2, setup2, lev2, work2, zal2), Call3 (call2 via Tight.rootT_equal at b-128), Fin (AtL, finish at LEAVE).
- TODO: Paths (small: 0x16a8 li a0,1 -> AtL 1; ok: 0x16a4 li, j -> AtL 0; slots kept), Main (own equalAt_of_done without h0;
  rollback from state = False), Example, publicTrace, registration.
- TRAPS: bv_omega with `e.cpu.reg 2` or `sp1 e` (abbrev) un-generalized hangs (st_loc took >30 min) or gives kernel deep
  recursion (slot1): state address lemmas over a free S and instantiate. `x |>.f = y` in a theorem type broke parsing silently.
  Chain paren count: n items after `C0.trans` need n opening parens and the last item closes one extra.
  htr.sh takes HTRT env for the timeout; kill stray lean with pkill -f "ssz_hash_tree_root/".
## MILESTONE: ssz_hash_tree_root.equal BUILT (Main.lean), axioms [propext, Classical.choice, Quot.sound]
- Files: Tight CallI Base Pre Ctx Ctx2 Ctx3 Mem1 Setup1 Call1 Mid Call2 Call3 Fin Paths Main. stepBound = 400 + lrSteps
  (lrSteps = rootSteps consts KK 12), machine = MachineL.machine Image.ssz_hash_tree_root args 5024 readable writable.
- TRAP: kernel deep recursion from omega/addrEqH on big literals like 0xffffffffffffff00: use neg256/sub256 (Mid.lean).
- NEXT: registration (Axioms.lean, CheckRISCV64.lean, scope.json), then ssz_build_proof.
- Registered: Axioms.lean + tests/runner/lean/CheckRISCV64.lean (import ssz_hash_tree_root.Main; print equal, Tight.subStepT,
  Tight.rootT_equal); scope.json entry status proved (not_proved: public_trace, witness at that time).
- Witness.lean written (MerkleWitness.mW memory; scratch = B+0x800 (size 512), root = B+0xa00); entry now has 8 conjuncts
  (type end < 2^64 landed). Register Witness.nonvacuous after it builds.

## ssz_build_proof plan (NOT STARTED as proof; nothing in ssz_build_proof/ but Listed/Static)
- Stack: ENTER 96 -> frame 192; contract 4944; callees at 4944 - 192 = 4752 = Tight.subT 12 exactly (use Tight.subT_equal),
  child_level needs 128, value_level 0. Locals: slot 0, range 32 (lo 32, depth 40), index 48, pass 56, q 64, step 72,
  bits left 80, tree depth 88.
- Reference: BuildProofWalk.BuildProof.result_iff_walk (contract result <-> buildProofWalk), BuildProofWalkPasses.passes_eq
  (buildProofPasses = buildProofWalk), check_eq / write_pass_ok, checkLevels/proofLevels/treeLoop/qLoop (qLoop_eq),
  BuildProofWalkTree.tree_eq. Call sites: CallSiteBuildProof{,2,3,4}: Setup (agree, ctx, sha, zero apart), LevelState
  (lv, w = lv + 96, work end, need, LevelOf, sub, lev <= 12), valueLevel_call + initState (pass start), subtreeRoot_call
  (RangeOut, zeroAligned), childLevel_call + nextState (next level at w + 8, new work at w + 8 + 96).
- Reuse from ssz_hash_tree_root/: CallI.callStepI (callee reads zero table), the SETUP_CTX/zero table lemmas (copy Mem1
  zt_*, they are generic in the routine), sub256-style literal lemmas, sep8, slot_words pattern, Fin.finish pattern.
- Loop invariants: pass p in {0,1} at label 31 with (s2 = lv, s10 = w, s9 = bits used) matching proofLevels/checkLevels
  fuel recursion; label 36 tree loop matching treeLoop (pass 1 writes sib nodes at branch + 24 + 32*(D - s9)) or qLoop
  (pass 0). Steps bound: per pass <= 64 levels x (tree loop + child_level); give a constant budget with 2^64 factors
  like MerkleRec.consts.
## END OF RUN (agent 1)
- htr: equal + Witness.nonvacuous built and registered (Axioms, CheckRISCV64, scope.json non_vacuity). CheckRISCV64 passed
  once with equal registered (1671 jobs); rerun with Witness started at end of run (check2.log).
- htr NOT done: public_trace (Merkle SubPubStep/LeafPubStep not proved; no conditional lemma written).
- build_proof: nothing proved; plan above.
- check_lean_sources.py fails only on X86_64/ssz_encode_value/FK.lean (another agent's sorry).
