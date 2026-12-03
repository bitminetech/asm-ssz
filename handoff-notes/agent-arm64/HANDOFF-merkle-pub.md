# ARM64 publicTrace + witnesses of ssz_level_root / ssz_level_leaf / ssz_subtree_root
Build: scratch agent-arm64/mp/b.sh <Module after SszProofs.ARM64.> (log mp/build.log). One build at a time.
## Plan (agent 1, 2026-12-04)
- Framework MerkleRecPub.lean: SameEv sha evs1 evs2 (length + own-filtered events equal), project lemmas,
  PubAt (two DWalks from admissible entries with same base/sha/sp, memories agree on a narrow Rd set),
  QP n, step Props RootPubStep/SubPubStep/LeafPubStep, jointPub, conditional publicTrace_of.
- Witnesses: ssz_level_root/Witness.lean etc. (model: ssz_child_level/Example.lean, RISCV64 MerkleWitness).
## Files written (agent 1), build status in the next section
- MerkleRecPub.lean: ownS, SameEv (+refl/append/cons/of_eq/sha_events), dataBytes_same, calls_same, project_same,
  pubShared (desc, ctx 64, sha header 24, zero roots), RdR/RdS/RdL (+ *_readable), PubAt adm entry Rd m₁ a
  (quantifies DWalks of both entries; asks equal base, sha, entry SP only), PubR/PubS/PubL, QP n,
  RootPubStep/SubPubStep/LeafPubStep, jointPub, publicTrace_root_of/_sub_of/_leaf_of (contract PublicTrace from ∀ n, QP n).
- MerkleRecPubCall.lean: step_lcall_x (step_lcall + callee DWalk), mkEvent_bl_congr.
- MerkleRecPubHash.lean: SameEv.cons2, hash_same (two hash_pair walks SameEv from same base/sha/sp/args/bufOf).
- ssz_level_root/PubCallS.lean call_sub_x, PubCallH.lean call_hash_x, PubAfter.lean after_sub_x (python copies of
  call_sub / call_hash / after_sub exposing callee entry, admissible, DWalk, and the exact events after 5840).
- ssz_level_root/PubAgree.lean: byteAt_of_readLE, byte_of_u64, within_addr', agreeR, desc_agree, level_same, L_same,
  bnd_same, stack_same, rdS_rdR, rdS_call (subtree call memories agree on RdS).
- ssz_level_root/Pub.lean: ihSub_all, preTr_eq, buf_call, root_pub : RootPubStep (also MerkleRec.root_pub).
- Witnesses: ssz_level_root/WitnessMem.lean (MerkleWitness: memory, envOf, adm_gen), ssz_level_root/Witness.lean,
  ssz_subtree_root/Witness.lean, ssz_level_leaf/Witness.lean (nonvacuous for machine spec off args at recursiveStack).
## MILESTONE (agent 1): all files above BUILD, no sorry
- RootPubStep PROVED: Ssz.ARM64.ssz_level_root.root_pub (= MerkleRec.root_pub). Three witnesses PROVED.
- Remaining: LeafPubStep, SubPubStep. Then FINAL:
    publicTrace := MerkleRec.publicTrace_root_of (jointPub root_pub sub_pub leaf_pub)   (and _sub_of, _leaf_of).
- Traps met: `Within`/`Apart` resolve to Ssz.ARM64 BitVec versions when Ssz.ARM64 is open: write Ssz.Layout.Within.
  In files outside Ssz.ARM64.MerkleRec `Bytes` is an auto-bound implicit: use Crypto.Baseline.Memory.
  When copying a proof that does `generalize hmc : (fun p => u.mem.read8 p) = mc`, the goal is generalized too.
  Give PubAt's env arguments explicitly (underscores unify with the wrong env).
  mkEvent of run 2 carries e₂.sha: `show ... = mkEvent e₂.sha ..; rw [← hs]; exact mkEvent_bl_congr ..`.
## Plan for LeafPubStep (not started)
- packed path: packed_path gives existential events; need packed_path_x with exact events (copy loop events depend on
  counters from level fields a, b and the index word: all in RdL). child path: child_call_x (child_level callee walk),
  needs a NARROW child_level trace lemma (ssz_child_level.public_trace asks the whole child readable incl. sha input
  bytes, which differ after hash calls of a calling subtree): copy ssz_child_level/Public.lean vals_same/preTr_same/
  callee_same with agreement on pubShared + level 80 + index + slotSpan; child_mid_x; child_root_x via IH (PubR) with
  RdR agreement at the root call memory (child Level at work+8: 80 bytes = HoldsLevel of childLevel, equal in both runs).
## Plan for SubPubStep (not started): two-run versions of leaf_turn/leaf_loop/merge_loop/close_loop
  (Loop, Turn1, Merge*, Store, Close1-6, Fin); relational invariant: both runs' LSt/MSt/CSt with equal k, j, Fr bits and
  levelAt agreement; leaf calls via IH PubL (index word at S0+96 = lo + k both runs), hash calls via hash_same.
- CheckARM64 green (1362 jobs) with the new lines; scope.json non_vacuity set for the three, public_trace_status notes root_pub.
## LeafPubStep run (agent 2, 2026-12-04)
- BUILT: ssz_level_leaf/PubOkN.lean (okRN: value_level loads in PN = desc ∨ ctx64 ∨ slot24 ∨ span).
- BUILT: ssz_child_level/PubNarrow.lean: RdC, public_narrow (two child_level DWalks, agreement on RdC only,
  same base and SP → equal event lists).
- Next: packed path exact events (copy_loop_x), child_call_x, child_mid_x, child_root_x, leaf_pub.
- BUILT: ssz_level_leaf/PubPacked.lean (loopTr, pkTr, copy_loop_x, packed_x: exact packed walk),
  PubChildA.lean (child_call_x: c1Tr ++ BL :: callee evs, callee entry/adm/DWalk, t pc/sp, t mem = m off stack),
  PubChildB.lean (midTr, child_mid_x), PubChildC.lean (child_root_x: + callee entry, measure, adm, DWalk).
- Next: PubAgree-like facts (L/idx/childOf same, RdC at child call, RdR at root call) and Pub.lean (leaf_pub).
## SubPubStep run (agent sub, 2026-12-04)
Build: scratch agent-arm64/sp/b.sh <Module after SszProofs.ARM64.> (log sp/build.log).
- Method: exact-trace copies of the one-run parts (python copy, statement changed), then two-run lemmas;
  relational invariant at loop heads = one-run LSt/MSt/CSt in both runs with the same k/j/pend + `LvEq`
  (80 level bytes equal; walk bytes 64..80 change in leaf calls, so LvEq is carried, kept via `LvK` per part).
- BUILT (no sorry): ssz_subtree_root/PubBase.lean (P2 e₁ e₂ m₁ m₂ a: he/A both, hb hs hsp, ag on RdS; P.L lo dp
  cnt mm hN lw lv bnd S0 stack rL rR headTr lvEq0; LvEq, LvK), PubLeafX.lean (leaf_call_x: + LevelLeaf.entry,
  leafM.admissible, callee DWalk, result, level bytes 0..64 kept), PubHashX.lean (hash_call_x: + entry, Adm, DWalk,
  level 80 kept), PubTwo.lean (MerkleRec.pub_eq_l0/pub_val_l0, l0_of, span_of, P2.l0/ctxSha_eq/xI_eq/hashArgs_eq/
  leafArgs_eq, hash_two, idx_u64), PubLeafTwo.lean (rdL_two), PubLeafTwo2.lean (IHP, leaf_two: SameEv + LvEq after).
- Trap: inside `theorem P2.foo` the names S0/xI/hashArgs resolve to P2.* lemmas: name lemmas *_eq or qualify.
  PubAt application: pass the callee envs explicitly (underscores unify with the outer env).
- BUILT (cont.): PubTurnX (lvk_frame, turn_a_x), PubMergeX (merge_turn_x), PubStoreX (lvk_copy, merge_end_x,
  store_part_x), PubLoopTwo (ihLeaf_all, mergeRun_bit/nb, L2 loop context, merge_turn_two, merge_loop_two),
  PubLoopTwo2 (turn_two, leaf_turn_two, **leaf_loop_two**: whole leaf loop in both runs, SameEv; frontier
  data existential). NEXT: close loop two-run (close_head/inc exact; close_set/close_clear/close_hash need _x
  copies), setup_a/setup_c/zero_path/fin_part exact-trace copies, then sub_pub assembly.
- BUILT (cont.): PubCloseX (HashEv: own X, hash BL + callee walk, own Y; HashEv.prepend, hashEv_two, close_hash_x),
  PubCloseX2 (csPre/ccF/ccT, close_set_x, close_clear_x), PubFinX (finTrX, fin_part_x), PubCloseTwo
  (P2.ctxZero_eq, close_turn_two, **close_loop_two**). NEXT: setup_a/setup_c/zero_path exact copies (+ LvEq at s1),
  then sub_pub (PubMain.lean).
- BUILT: PubSetupX (aTr/cTr/zTr, setup_a_x, setup_c_x, zero_path_x), PubMain (s1_level, ssz_subtree_root.sub_pub,
  **MerkleRec.sub_pub : SubPubStep**). MILESTONE: SubPubStep PROVED (no sorry; files Pub*.lean in ssz_subtree_root/).
- CheckARM64: import ssz_subtree_root.PubMain + `#print axioms Ssz.ARM64.MerkleRec.sub_pub` added; lake build CheckARM64
  green (1466 jobs), sub_pub axioms [propext, Classical.choice, Quot.sound].
- NOT DONE by this run (leaf_pub did not build when this run ended at 04:20: ssz_level_leaf/PubAgree.lean whnf timeout,
  sibling still editing): MerkleRecPubMain.lean and scope.json public_trace fields. When leaf_pub builds, write
  MerkleRecPubMain.lean (imports ssz_subtree_root.PubMain, ssz_level_leaf.Pub, ssz_level_root.Pub):
    Ssz.ARM64.ssz_level_root.publicTrace := MerkleRec.publicTrace_root_of (jointPub root_pub sub_pub leaf_pub)
    Ssz.ARM64.ssz_subtree_root.publicTrace := MerkleRec.publicTrace_sub_of (...)
    Ssz.ARM64.ssz_level_leaf.publicTrace := MerkleRec.publicTrace_leaf_of (...)
  then #print axioms lines and scope.json.
- ssz_level_leaf/PubAgree.lean (L_sameL, idx_sameL, childOf_same, cl_same, rdC_call, rdR_call, span_case) and
  ssz_level_leaf/Pub.lean (leaf_pub, MerkleRec.leaf_pub) written; PubAgree being debugged.
- TRAP: `slotSpan (LevelLeaf.D m a) ...` vs `slotSpan (descriptorAt m a.desc) ...` (also LevelOf, LevelRoot.D)
  unify very slowly (whnf timeouts). Rewrite with `have eD : LevelLeaf.D m a = descriptorAt m a.desc := rfl`
  before passing. maxHeartbeats is per declaration: the reported spot is where the budget ran out.
- MILESTONE (LeafPubStep run): ssz_level_leaf/PubAgree.lean and Pub.lean BUILD. Ssz.ARM64.ssz_level_leaf.leaf_pub
  = MerkleRec.leaf_pub : LeafPubStep PROVED (no sorry).
- FINAL: MerkleRecPubMain.lean (MerkleRec.qp_all; ssz_level_root.publicTrace, ssz_subtree_root.publicTrace,
  ssz_level_leaf.publicTrace). CheckARM64: import MerkleRecPubMain + #print axioms public_narrow, leaf_pub and the
  three publicTrace; lake build CheckARM64 green (1488 jobs); all [propext, Classical.choice, Quot.sound].
  scope.json: "public_trace" set for the three, public_trace_status now "proved: ...".
- Not touched: the ssz_hash_tree_root entry still says "Ssz.ARM64.ssz_level_root.publicTrace does not exist".
