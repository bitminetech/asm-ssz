# Handoff: ssz_hash_tree_root / ssz_build_proof equal (x86-64)
Build helper: scratch agent-x86_64/htr/b.sh <Module> (log htr/last.log). Dump of decoded instrs: htr/d2.txt (offsets decimal).

## Findings
- STACK: MerkleRec bounds rootStack l = l*304+576 too loose for hash_tree_root (4256 - 96 frame = 4160 < 4224).
  Tight bounds hold: root l*304+512, sub l*304+400, leaf l*304+272. ssz_hash_tree_root/Tight.lean (Ssz.X86_64.MerkleTight)
  re-runs the joint induction with these (builds): MerkleTight.root/sub (EqualAt withBound), bR_le : bR ≤ 4160.
- ALIGNMENT GAP: levelRoot_call needs zeroAligned (ctxZero % 8 = 0); ctxZero = link.base + 0x20f8; Link.Valid/Admissible
  have no `link.base % 8 = 0`. Plan: theorem with hypothesis on base alignment; report.

## Files (ssz_hash_tree_root/, all build)
- Tight, Code (listings, targets, zero_addr), Steps (leaZ_step, shlD_step), Blocks (pre/ctx/slot/arg/work facts,
  access, rsp, straight; rootR, ctxN/ctxM1/ctxF/ctxM, slotM0/formV/slotM, workW).
- GAP 2 (found): CtxFor asks ctxFields = type + fieldsOffset (Nat). DescriptorValid allows fieldsOffset = size (no fields)
  with type + size = 2^64 (Fits). Then SETUP_CTX stores (type + fieldsOffset) mod 2^64 = 0 and CtxFor fails for the callee.
  htr_setup takes `fl : a.type + fieldsOffset < 2^64` as a hypothesis. Report.
- Built (run 1): Entry (Setup, Allowed incl. code, HPiece at 4256, SP = R-88), Head (`head`: 17 steps to Mid 0x35 / 0xe1),
  Final (post 7 steps, return_read, err), Mem (rd_over, u64_of_read, CtxWords, SlotWords, CtxBytes), Pre2 (ctxMem,
  ctxM_eq, ctx_words, ctx_keep, ctx_part 16, form_eq, to_callV 12 -> AtV), Zero (zero_table via decide +kernel),
  CallV (cenvV, callV_step_eq, cstackV_iff/sub, mcV_eq/off/code, apart_of, htr_setup).
- NEXT: CallVRun (adm + call_piece with ssz_value_level.equal -> AfterV), workB + CallR (MerkleTight.root), tail, Equal.
- Built: CallVRun (call_value: AtV -> AfterV, k ≤ 64), CallR (work_part: AfterV -> AtR, 7), CallRRun (call_root with
  hb fl ba: AtR -> AfterR, k ≤ rootS (lvTop m a)); scr_big now gives 328 ≤ size (own_le_need).
- NEXT: Equal.lean (tail zero+jmp, to_ret, guarantees, equal_of_edge with Edge = base%8 ∧ type+fieldsOffset<2^64).
- MILESTONE: Equal.lean builds: `Ssz.X86_64.ssz_hash_tree_root.equal_of_edge (edge : ∀ e m a, entry → admissible → Edge e m a)
  : spec.Equal .x86_64 stepBound machine`, Edge = base%8=0 ∧ type+fieldsOffset<2^64; stepBound = 128 + rootS (lvTop m a).
  Axioms clean (Axioms.lean). Not done: publicTrace (needs level_root publicTrace), witness, unconditional equal (gaps).
- CheckX86_64: import ssz_hash_tree_root.Equal + prints equal_of_edge, MerkleTight.joint/root; scope.json entry
  status "conditional". `lake build CheckX86_64` passes, 0 sorryAx (2026-12-04).
## build_proof (task 2) — starting
- NOT STARTED in Lean (run 1 ended after hash_tree_root). Facts gathered:
  - Routine build_proof at 0x1c20, size 0x33e; decoded listing in htr/d2.txt (lines 76..261, offsets decimal).
  - Frame: ENTER 128 (sub 0x88) -> RSP = R - 184; callee entry R - 192. Contract bound 4240: subtree_root callee
    bound must be ≤ 4048 = 12*304+400 = MerkleTight.bS at l = 12 (use MerkleTight.sub; MerkleRec bound too big again).
    child_level 104, value_level 8 fit.
  - Same SETUP_CTX (rip-rel lea at offset 160, disp 0x431) => same two Edge facts (base % 8, type + fieldsOffset < 2^64);
    subtreeRoot_call takes zeroAligned. Reuse ssz_hash_tree_root Steps/Blocks pieces (leaZ_step, shlD_step, ctx block
    shape differs: base register rcx (scratch) not rbp; write a new ctx block over rcx).
  - Plan: Code (listings by block), Head (index checks: gindex 0 -> 82 NOT_A_GINDEX, 1 -> 81 ROOT_HAS_NO_BRANCH, size ->
    80), Pass (one pass from label 30 with pass flag at rsp+56: value_level call, level loop label 31 with mixin branch
    (33: PATH_INTO_MIXIN, subtree call), tree descent loop label 36 (bit q, sibling subtree call in pass 1), label 38
    (PACKED / GAP refusals, child_level call, next level), end label 70 (branch size check -> 80, header writes, pass 1),
    invariants against BuildProofWalk checkLevels / proofLevels / treeLoop (Reference/BuildProofWalk*.lean,
    CallSiteBuildProof*.lean), Equal via BuildProof.result_iff_walk.

## Close run (2026-12-04)
- Aligned.lean: generic `Ssz.X86_64.Aligned.alignedMachine r args bound readable writable` = shared `Machine.machine`
  with `admissible ∧ e.link.base.toNat % 8 = 0`; rfl lemmas env_eq, final_eq, admissible_iff, stack_eq, exec_eq,
  returned_eq, samePublic_eq. Reusable by ssz_build_proof (import SszProofs.X86_64.ssz_hash_tree_root.Aligned).
- Equal.lean: `core` (per entry, shared machine + Edge), `equal_of_edge` (kept), `alignedMachine` (htr instance),
  `equal : spec.Equal .x86_64 stepBound alignedMachine` (Edge.1 from the aligned admissible, Edge.2 from
  DescriptorEnd.HashTreeRoot.fields_nowrap). Builds, axioms clean.
- Witness.lean: `Witness.nonvacuous : ∃ e m a, spec.entry m a ∧ alignedMachine.admissible e m a`; reuses
  ssz_level_root.Witness memory (desc 0x200000, value 0x200400, base 0x400000), scratch 0x200800 size 512, root 0x200a00,
  RSP 0x7fff0008, bound 4256.
- publicTrace: NOT done; Ssz.X86_64.ssz_level_root.publicTrace does not exist yet.
- Axioms.lean, CheckX86_64 (imports Witness; prints equal, Witness.nonvacuous, equal_of_edge), X86_64/scope.json entry
  status "proved" with machine note. `lake build CheckX86_64` passes, 0 sorryAx.
- Not touched: lean/verification-scope.json (the registration check_proofs.py reads); its htr x86_64 entry, if any,
  must name the aligned machine.

## Public trace run (2026-12-04)
Build: scratch htp/b.sh <Module> (log htp/last.log); htp/ren.pl = rename filter for subtree copies.
- FINDING: `MerkleRec.QP`/`jointPub` are stated at MerkleRec bounds (bR = l*304+576); htr calls level_root at
  MerkleTight.bR (l*304+512). A tight env is not admissible at the larger bound (for l = 12 the extra 64 bytes lie
  below the htr stack), so `PubAt` at bR cannot be used. Restated the joint two-run induction at tight bounds.
- Built (all in ssz_hash_tree_root/): PubTDef (QPT, Leaf/Sub/RootPubStepT, jointPubT), PubTRoot (sub_okT, pairT,
  root_pubT), PubTLeaf (root_okT, pairT, leaf_pubT), PubTSub1 (leafOk_ofT, leaf_twoT), PubTSub2 (PairT, T2T, loops,
  copy of PubL3), PubTSub3 (copy of PubC3), PubTSub4 (PairT.pair, sub_pubT), PubTMain (`MerkleTight.jointT`,
  `MerkleTight.rootPubT m a ent : PubAt level_root Root.args MerkleTight.bR ... RdR m a`). Copies = original proofs
  with renamed names and tight arithmetic (omega). All build.
- NEXT: htr local parts with exact access lists (head, err, ctx, slot/arg, work, ok tail, post, ret), value_level
  narrow SameRun (trTop_agreeN), root call via rootPubT + RdR agreement, assembly.
- Built: PubCallV (`Setup.call_value_x`), PubCallR (`Setup.call_root_x`, tight bound env, Root.machineAt
  MerkleTight.bR admissible, LevelRoot.entry), PubLocal (rebuild, instrs_of, preAcc, head_x (exact acc), err_x,
  ctx_x, slot_x, work_x, ok_x, post_x: `tr.map Prod.snd = <listed block>`).
- FINDING 2 (blocks use of QPT as is): RdR (pubShared) asks agreement on `Within ctx 64`; the Ctx has 6 words
  (SSZ_CTX_ZERO = 40, SSZ_CTX_SIZE = 64); htr's SETUP_CTX writes only Ctx bytes 0..48 (scratch+96..144);
  scratch+144..160 (Ctx bytes 48..64) are never written before ssz_level_root and are not htr-readable, so the two
  runs may differ there. No code reads Ctx bytes 48..64 (no field), so PublicTrace of htr is not refuted, but the
  joint two-run induction must be restated with Ctx 48 (pubSh) in all agreement sets. Same for value_level: use a
  narrow trTop agreement (descriptor + ctx 8 bytes + slot words 0, 16).
- PLAN: regenerate PubT* copies with both renames (tight bounds + pubSh/RdLn/RdSn/RdRn/RdCn), plus copies of the
  agreement lemmas (PublicNarrow, leaf PubAgree, root PubAgree, subtree PubHash/PubLeaf/PubLeafFrame).
- DONE: narrow + tight induction. htp/gen.py regenerates the copies (PubNVal, PubNLeafA, PubTLeaf, PubTRoot,
  PubNSubA, PubTSub1-4) from the originals (renames: pubShared->pubSh, RdX->RdXn, bounds->MerkleTight.*, QP->QPT,
  declared names +T); after regenerating, re-apply the arithmetic fix-ups (perl lines in this run: leafStack,
  stack_*_sub/root lines -> omega, subStack/rootStack/leafStack_eq removed, shared_ctxNT k<48, ctxZero_eqT 48).
  PubTDef: pubSh (Ctx 48), RdLn/RdSn/RdRn, pubSh_frame, QPT. PubTMain: `MerkleTight.jointT`,
  `MerkleTight.rootPubT m a ent : PubAt level_root Root.args MerkleTight.bR ... RdRn m a`. All build.
- NEXT: value_level narrow SameRun (descriptor + ctx 8 bytes + slot words), agreement at the two calls, Pub.lean.
