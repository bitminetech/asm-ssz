# RISC-V publicTrace + witnesses of level_leaf / subtree_root / level_root

Build: scratchpad/agent-riscv64/mp.sh <Module after SszProofs.RISCV64.> (log mp.log). One build at a time.

## DONE (build, no sorry)
- ssz_level_root/Witness.lean: namespace Ssz.RISCV64.MerkleWitness (admissibleBig: Board env admissible for
  bound <= 0x2000; memory mW = child_level Example words ++ work size word 512 at B+0x800; dvalid, ctxFor, L_eq,
  shared, value_apart, ...) and `Ssz.RISCV64.ssz_level_root.Witness.nonvacuous`
  (machine = MerkleRec.Root.machine (recursiveStack .riscv64), the machine of `equal`).
- ssz_subtree_root/Witness.lean `Ssz.RISCV64.ssz_subtree_root.Witness.nonvacuous` (range B+0x600 = (0,0)).
- ssz_level_leaf/Witness.lean `Ssz.RISCV64.ssz_level_leaf.Witness.nonvacuous` (index B+0x580 = 0, fields mode).
- Registered in Axioms.lean, CheckRISCV64.lean, scope.json (non_vacuity key).

## Design (RISC-V, RAW traces; differs from x86 SameObs)
- Two runs are compared on RAW access lists (Machine.accesses t), calls, length: `SameT base t₁ t₂`.
  Raw equality composes by `++`; the lift to the contract uses Footprint.dataBytes_congr (like child_level).
- MerkleRecPubX.lean: `extract_witness thm as new` (meta command, kernel-checked addDecl): from a theorem
  `∀ xs, ∃ A n, P` whose proof builds `Exists.intro` directly (pure RQ chains, no obtain of an ∃ first),
  a theorem `∀ xs, P[A := term]` with the exact access list. Tested: `extract_witness pre as pre_acc`
  (ssz_level_root.Pre) gives A in terms of e.base, e.cpu.reg 2, a only. Fails (error) on lemmas that
  `obtain` an existential before the witnesses (pathZero, callSub, loops): those need hand-written copies.
- MerkleRecPub.lean: `callTrace` = callStep copy exposing callee env ec, trace, runCall, Seg with
  accesses [fetch s.pc 4] ++ accesses trace, steps 1 + len, calls name :: calls trace, Post.
- MerkleRecPub2.lean (BUILT): SameT, PubAt (same a, same base, same sp, agree on Rd m₁ a), pub_lift,
  RdR/RdS/RdL (desc bytes, ctx 64, zero roots, level 80, slot span, + range 16 / index 8) ⊆ readable,
  PubR/PubS/PubL, step Props RootPubStep/SubPubStep/LeafPubStep (take callee EqualAt + PubAt in the shape of
  ssz_level_root.step / SubStep / ssz_level_leaf.step), QP n, qp_succ (copy of joint_succ arithmetic),
  qp_all, CONDITIONAL `publicTrace_root_of/sub_of/leaf_of (hR hS hL)` against the machines of `equal`.
  => final: publicTrace := publicTrace_X_of root_pub sub_pub leaf_pub.

## Milestone: RootPubStep DONE (2026-12-04, builds, no sorry)
- MerkleRecPubX: extract_witness now also defines `<new>_A` (the access list, over the binders it uses,
  implicit) and states `<new>` with it. Relational equality of two runs' lists: `simp only [X_A, sp1, hB, hSP]`.
- MerkleRecPub3.lean: ssz_hash_pair.sha_agree, ssz_hash_pair.hash_same (raw trace of hash_pair: same base, sp,
  args, sha address), MerkleRec.shared_same (desc bytes / zero roots / slot span equal for agreeing memories),
  rdR_eq, read8_two (bytes of two adjacent stores).
- ssz_level_root/PubA.lean: pre_acc(+_A), mixPre_acc(+_A) (extracted), callSubT (callSub copy via callTrace,
  exposes callee entry/adm/run), pathZeroT, pathMixT (pathMix copy exposing hash call entry/adm/run/sha).
- ssz_level_root/Pub.lean: MidOK, oneRun (one run = pre ++ call ++ MID ++ finAcc as a Done), range_byte,
  `Ssz.RISCV64.MerkleRec.root_pub : RootPubStep`. Pattern: oneRun for both runs, runWith_unique to identify
  t_i with the Done traces, pubS (IH) for the subtree call (agreement agS on RdS via RangeSetup.agree, rdR_eq,
  range_byte), hash_same for the hash call, branch equal by levelAt_same, then simp only [X_A, hB, hSP].
- Registered: callTrace, hash_same, root_pub, publicTrace_{root,sub,leaf}_of in Axioms/CheckRISCV64.

## REMAINING (not started)
1. LeafPubStep (ssz_level_leaf): pre is extractable? (Main uses `obtain ⟨A0, R0⟩ := pre`: try extract_witness
   pre). Packed path: copyLoop is an induction (hidden A): write copyLoopT with an explicit recursive access
   list def (count from public Level fields + index). Child path: child_level call -> need a NARROW child_level
   raw-trace lemma: copy ssz_child_level.pub_agree with agreement only on leaf RdL-derived bytes (desc, ctx 64,
   level words 0..80, index, slot span/walk headers, value_level pub bytes), then `whole` gives equal A.
   Root call via pubR (IH) with agreement on the child Level's 80 bytes in the leaf work area (equal: both are
   childLevel of agreeing data, frame lemmas) + desc/ctx/span; rootArgs m₁ a = rootArgs m₂ a by frame lemmas.
2. SubPubStep (largest): relational versions of the leaf loop / merge loop / closing loop (Loop.lean,
   Close5.lean inductions) with explicit access lists; leaf calls via pubL (IH) with agreement RdL at each call
   memory (level walk fields move: carry levelAt u₁ level = levelAt u₂ level through the loop); hash calls via
   hash_same. Extract chain blocks with extract_witness.
3. Then: `publicTrace := publicTrace_X_of root_pub sub_pub leaf_pub` for the three, register, scope.json
   public_trace keys.

## LeafPubStep run
- Build script leaf.sh (log leaf.log), same as mp.sh.
- DONE ssz_child_level/PubNarrow.lean: RdC (desc, ctx 64, level 80, index 8, slot span), RdW, rdW_*,
  VpN/vpN/vpOf_congrN, pub_agreeN, `pubN` (raw SameT-shaped triple for two child runs agreeing on RdC).
- Plan: no AtFin needed for the trace: per run build Done e.base e.cpu t (explicit acc) from pre_acc,
  toLoop copies / toChild_acc + callTrace(child) + toRoot copy + callTrace(root), then `fin` (needs only
  pc, sp, auth); runWith_unique identifies the given run.
- DONE (build) ssz_level_leaf/PubA.lean: pre_acc, toChild_acc (extracted), toLoopP (peelable copy of toLoop
  to 0x1322, view viewP) + toLoopP_acc, toLoopLt/toLoopGe (+_acc). PubB.lean: toRootX (+_acc), callChildT,
  callRootT (callTrace). PubC.lean: LoopOK, st0L, toLoopE, finD (fin from pc/sp/auth only), oneRunP, oneRunC.
- Next: PubD.lean (agreement: L_same, idx_same, childOf_same, rdL_eq, holdsLevel_bytes, rdC_agree, rdR_agree),
  Pub.lean (leaf_pub).
- DONE (build, no sorry) PubD.lean (L_same, idx_same, childOf_same, rootArgs_same, childLevel_same', rdL_eq,
  holdsLevel_bytes, within_eq, rdC_agree, rdR_agree) and Pub.lean: `Ssz.RISCV64.MerkleRec.leaf_pub : LeafPubStep`.
- Registered: imports ssz_level_leaf.Pub + `#print axioms` for ssz_child_level.pubN and MerkleRec.leaf_pub in
  Axioms.lean and CheckRISCV64.lean (after root_pub). sub_pub did not exist when leaf_pub finished, so
  MerkleRecPubMain.lean / scope.json public_trace are left to whoever lands sub_pub:
  `publicTrace := publicTrace_X_of root_pub sub_pub leaf_pub`.

## SubPubStep run (2026-12-04, agent "sub")
Build: scratchpad/sub/bs.sh <Module after SszProofs.RISCV64.> (log sub/last.log).
- ssz_subtree_root/PubExtract.lean: `extract_lists thm as new` (meta, kernel-checked): goes through casesOn of any
  inductive (with extra args), dite (differing witnesses join as `ite c`, cast back with if_pos/if_neg), absurd,
  matchers, theorem applications (unfolded), trivial Eq.ndrec/Eq.mpr; a casesOn whose major premise unfolds to a
  ctor is iota-reduced, one whose major unfolds to a case tree is commuted into it. Witnesses that are fixed terms
  (may use earlier kept witnesses) are substituted; List Access ones become defs `new_A`, `new_A1`, ...; the rest
  stay ∃. Works on pathZero, pathSetup, closeD, mergeEnd, pathEnd (via fixed-p wrappers), ...
- PubCall.lean (builds): hashCallT, leafCallT (copies through callTrace: callee env, Adm, entry, run, exact Seg,
  level bytes kept (80 for hash, 64 for leaf), leaf result).
- PubLoopT.lean (builds): lvl_keepW, lvl0, pathSetupT (+ level = m), turnLeafT / mergeHashT (three Segs: before,
  call, after; callee facts), mergeEndT (+ level kept).
- PubCloseT.lean (builds): closeCallT, closeAT, closeBT, closeCT (three Segs, callee facts, left/right/Npc slots).
- PubAcc.lean: extract_lists of pre, pathZero, pathSetupT, turnLeafT, mergeHashT, mergeEndT, exitLoop, closeAT/BT/CT,
  closeD, pathEndT/F (fixed-p wrappers of pathEnd).
- (sub) extract_lists tries a shallow pass first (no commuting into other theorems' case trees); deep only when a
  List Access slot stays open. Deep on closeA/B/C hit kernel deep recursion: fixed by extracting closeJump/closeTail
  first (closeJump_x, closeTail_x at the top of PubCloseT) and using them in the copies. turnLeafT exports
  s.mem = writes u.mem [(sp1 e + 0x0, lo + k)] (index word bytes).
- Written (building): PubLeafF (leaf_result_frameN, byte_of_u64eq copied from x86), PubTwo (Two, Two.of/trans/call/refl,
  PC + public equalities, keptS, sharedM, LvEq, read8_one), PubLeafT (rdL_two, lv_after), PubLoopR (three, mergeTwo,
  turnTwo, leafTwo), PubCloseR (closeStepTwo, closeTwo), PubMain (fin_of, key_two, MerkleRec.sub_pub),
  ../MerkleRecPubMain.lean (the three publicTrace).
- (sub) DONE 2026-12-04: `Ssz.RISCV64.MerkleRec.sub_pub : SubPubStep` (ssz_subtree_root/PubMain.lean) builds, no sorry,
  axioms [propext, Classical.choice, Quot.sound]. MerkleRecPubMain.lean: `Ssz.RISCV64.ssz_level_root.publicTrace`,
  `ssz_subtree_root.publicTrace`, `ssz_level_leaf.publicTrace` (= publicTrace_X_of root_pub sub_pub leaf_pub), same
  axioms. Registered: import MerkleRecPubMain + 4 #print axioms in Axioms.lean and CheckRISCV64.lean; scope.json:
  the three entries have "public_trace" and no longer the not_proved public_trace line.
- NOT touched: scope.json ssz_hash_tree_root entry still says the Merkle helpers' two-run steps are not proved (stale
  reason; that entry is not this agent's).
