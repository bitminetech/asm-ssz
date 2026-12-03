# Handoff: publicTrace + witnesses of ssz_level_leaf / ssz_subtree_root / ssz_level_root (x86-64)

Build: scratch mp/bb.sh <Module> (errors only, log mp/last.log). One build at a time.

## DONE (all build, clean axioms)
- ssz_subtree_root/Witness.lean `Ssz.X86_64.ssz_subtree_root.Witness.nonvacuous` (level_root witness memory, Range at
  0x200600 = (0, 0), regs rdi ctx, rsi level, rdx range, rcx work, r8 out).
- ssz_level_leaf/Witness.lean `Ssz.X86_64.ssz_level_leaf.Witness.nonvacuous` (index word at 0x200600 = 0; level mode 3
  = fields, so the work conjuncts are used).
- Both in CheckX86_64 (imports + #print axioms) and scope.json (non_vacuity). `lake build CheckX86_64` passed.
- MerkleRecPub.lean: SameRun, SameObs (+nil, append, of_access, call), SameEnv (of_public, stack), dataBytes_sub
  (caller data bytes of a callee part = filter of the callee's), dataBytes_cons, calls_cons,
  `ssz_hash_pair.publicTrace_ctx` (hash_pair trace depends only on the 8 bytes ctx.sha).

## FINDINGS (why the contracts' own `publicTrace` cannot be the induction hypothesis)
1. Level bytes 80..96: `HoldsLevel` (child_level result) covers 80 bytes, `levelSize` = 96. At the leaf -> root call
   the child Level lives at leaf work+8; its bytes 80..96 are leaf work bytes never written: they may differ between
   the two runs (work is not readable for the leaf). level_root.readable includes them. So the IH must ask agreement
   only on the first 80 bytes of `level`. (No function reads level bytes 80..96: offsets read are 0,8,0x10,0x18,
   0x28,0x30,0x38, walk 0x40/0x48 by child_level/value_level.)
2. `sha` input bytes [sha+24, sha+88): in `sharedReads`, rewritten by every hash_pair call with contents the hash_pair
   contract does not state. After any hash call the two runs may (as far as the proofs know) differ there. So the IH
   must not ask for them: hash_pair needs only ctx.sha (publicTrace_ctx). child_level / value_level: their
   publicTrace asks the whole readable set (incl. sha input, level 96 bytes) -> a narrow version is needed (TODO, see
   below), derived like ssz_child_level/Public.lean (`mode_frame`, `callee_same` take AgreeOn readable; write narrow
   copies taking agreement on descriptor bytes, ctx 64, level 80, index 8, slot span).
3. Walk fields: leaf calls move level walk fields (bytes 64..80). The subtree loop invariant `Core.walk` keeps only
   `WalkOf` (an existential). The two runs' walk fields are equal (leaf result = (childLevel D m L idx).2, a
   function of agreeing bytes), but the relational invariant must carry `levelAt u1.mem level = levelAt u2.mem level`
   (or SameBytes 80) and re-establish it after each leaf call from the leaf contract result + frame lemma.
4. Work size words: [work] is read and only stored (subtree: leaf work size = [work] - delta; leaf: child work size
   = [work] - 0x68). Values differ between runs, never used for an address or a branch: PublicTrace still holds. Do
   not put work bytes in the agreement set.
No contract/assembly counterexample found: every branch/address depends on level fields, range, index, ctx,
descriptor, value bytes (child_level walk) or counters.

## DESIGN of JointPub (to reuse on ARM64 / RISC-V)
- Agreement sets (narrow readable): RdL/RdS/RdR m a p := descriptorBytes m desc p ∨ Within ctx 64 p ∨
  Within (ctxZero m ctx) (65*32) p ∨ Within level 80 p ∨ [Within index 8 | Within range 16 | -] ∨ slotSpan ... p.
  Each ⊆ contract readable, so the contract hypothesis gives it.
- PubAt M entry Rd m₁ a := ∀ e₁ e₂ m₂ f₁ f₂ r₁ r₂, entry m₂ a → M.admissible e₁ m₁ a → M.admissible e₂ m₂ a →
  SamePublic e₁ e₂ → (∀ p, Rd m₁ a p → m₁ p = m₂ p) → M.exec e₁ f₁ r₁ → M.exec e₂ f₂ r₂ → SameRun r₁ r₂,
  at the cumulative machines Leaf/Sub/Root.machineAt bL/bS/bR (as `Q n`).
- QP n mirrors Q n (measure < n). jointPub : ∀ n, QP n by the same strong induction, from three step lemmas
  leaf_pub / sub_pub / root_pub, each taking QP n for its local callee.
- Lift to the contract: contract envs have bound 4224; shrink to bL (admissible_shrink); runs are the same traces;
  data bytes at 4224 = filter of data bytes at bL (dataBytes_sub with ce = shrink e).
- Per function step: both runs decompose with the existing pieces (head, call pieces, loops, post); the existing
  lemmas give exact lengths for local parts (level_root: head 19, mid 2, mix 9, post 8, ret 1); calls give
  1 + callee length (equal by IH). Access lists of local parts: rebuild each part with run_block_instrs / block_pt
  (ssz_child_level/Trace.lean pattern), `run_unique` identifies the traces (same state, same length), the `*_access`
  block lemmas give the lists in terms of entry registers, equal by SameEnv + public values.
- Call parts: SameObs.call from SameRun of the callee runs (IH or publicTrace_ctx), SameEnv of callee envs (rsp at
  call equal, bound equal by levelsOf_same, link), callee stack ⊆ caller stack (cstack lemmas of each call site).

## DONE run 1 (continued), all build, no sorry
- MerkleRecPub2.lean: pubShared, RdL/RdS/RdR (+ rd*_readable), PubAt, exec_shrink, `pub_lift` (generic: PubAt at
  bound b -> contract PublicTrace at spec.stackBound), QP n, desc_agree, and the CONDITIONAL theorems
  `Ssz.X86_64.ssz_level_leaf.publicTrace_of`, `ssz_subtree_root.publicTrace_of`, `ssz_level_root.publicTrace_of`
  (each : (∀ n, QP n) → spec.PublicTrace (X.machineAt (spec.stackBound .x86_64))), LeafPubStep / SubPubStep /
  RootPubStep (Props), `jointPub (hl hs hr) : ∀ n, QP n`.
  => FINAL: `publicTrace := publicTrace_of (jointPub leaf_pub sub_pub root_pub)` once the three step Props are
  proved. Nothing else is needed for the contract statements.
- MerkleRecPub3.lean: `samePublic_call` (callee entries of one `call rel` from two states with equal rip, rsp, df,
  arg regs are SamePublic), `call_same` (PubAt of the callee (IH) + the two callee Exec + admissible + agreement on
  Rd at the call memories -> SameObs of the caller's call parts ∧ equal callee lengths), `call_same_run` (same from a
  SameRun, for hash_pair via publicTrace_ctx), `sameRun_of_obs` (whole-run SameObs + equal length -> SameRun).
- ssz_level_root/PubHead.lean: TEMPLATE of a local part. `Setup.head_acc` (head with exact access list `headAcc rsp
  level` and calls = []), `head_same` (two runs: SameObs). Method: rebuild the run with run_block_instrs +
  blockOk_of_straight (same Straight facts as the original proof), `ssz_child_level.run_unique` identifies it with the
  existing piece (same start, same length), then enter_access / pre_access / enter_final.
  Name traps: `calls_none`, `observe_instr` are ambiguous (MerkleRec vs Machine): qualify with MerkleRec.

- ssz_level_root/PubMid.lean `Setup.mid_acc` (access [read level+0x30], calls []), PubMix.lean `Setup.mix_acc`
  (mixAcc SP level), `Setup.post_acc` (postAcc SP; xor + LEAVE). The ret: accessOf_ret = [read rsp] (Step.lean).
  So every LOCAL part of level_root has its exact list; only the two call parts and the assembly remain.
- CheckX86_64 prints all of the above (clean axioms); `lake build CheckX86_64` passes (2026-12-04).
- scope.json: non_vacuity set for leaf and subtree; public_trace still "missing" for all three (honest).

## REMAINING PLAN (in order)
1. level_root RootPubStep (file ssz_level_root/Pub*.lean):
   - mid_same (Mid.lean `mid`, 2 instrs cmpMI/je; access [read level+0x30]; branch on (L m a).mixin which is equal in
     both runs: level bytes 48..56 agree (RdR level 80; subtree call keeps level bytes 0..64: AfterS facts)).
   - mix_same (CallH.mix_piece 9 = mixB(8) + ?; mix_access: [read r12+0x38, 4 writes SP+0x10..]).
   - post_same (Final.post, 8: xor, leave(7 pops/add), use leave access lemmas), ret (accessOf_ret, as in Step.lean).
   - CallS: copy CallSRun.call_run into a new lemma exposing (trace, f, Exec (cenvS e u b) f (project ..), adm, ent,
     piece trace = (u.rip, callS) :: trace, cstackS_sub). Then call_same with IH (QP n).2.1 at mcS u₁, side conditions:
     ent₂ (subtreeRoot_call for run 2), SamePublic via samePublic_call (u₁,u₂ AtS: rip, rsp = SP, df, rdi..r8 = args),
     bound: bS equal (levelsOf_same + desc agreement), agreement RdS (mcS u₁) (stArgs a (rS e₁)): pubShared/level80/slot
     bytes are not stack and unchanged by the head (Keep0) so equal m₁ p = m₂ p (RdR); range bytes at SP: (0, depth)
     both runs (AtS.lo/depth, depth = (L m a).depth equal by level agreement). Measure: measure_root_sub as root_case.
   - CallH: copy CallHRun2.hash_run exposing Exec/adm/entry; SameRun by ssz_hash_pair.publicTrace_ctx (ctx.sha bytes:
     ctx 64 in pubShared, unchanged); call_same_run.
   - Assemble like Step.to_ret + core: chain SameObs.append over head, call, mid, [mix, hash], post, ret; then the Exec
     traces equal the rebuilt ones by finished_unique; sameRun_of_obs.
2. level_leaf LeafPubStep: pre/dispatch (branch on level mode, RdL), packed path: pack block + rep movsb loop: the copy
   count = min 32 (B - I<<<5) from level fields a, b and index (public); copy access list from ssz_level_leaf/Copy.lean
   (copyAcc); child path: child_level call needs a NARROW child_level trace lemma (its publicTrace asks the whole
   readable incl. level bytes 80..96 and sha input; write copies of ssz_child_level.Public mode_frame/callee_same and
   Frame.ChildLevelFrame.args_frame/slotAgree taking agreement on pubShared ∪ level 80 ∪ index 8 ∪ slot span), root
   call by IH (QP n).2.2 with agreement on the child Level's 80 bytes (= HoldsLevel of childLevel, equal by
   frame lemmas) and the child slot span (⊆ parent span, CallSiteLeaf).
3. subtree SubPubStep (largest): relational invariants = the existing Core/LSt/MSt/CSt for both runs with the same
   public parameters (k, j, frontier bits) plus `levelAt u₁.mem level = levelAt u₂.mem level`; each leaf call: IH
   (QP n).1 with agreement RdL at the call memories (index word at R-88 = lo + k in both runs), then the walk fields
   after the call are equal (leaf result walk = (childLevel D mc L idx).2, frame lemma) ; hash calls via
   publicTrace_ctx. Loop trip counts: mm m a (count, lo, depth), depth: public.

## RUN 2 (2026-12-04): RootPubStep DONE (builds, no sorry)
- PubAt changed: now `PubAt r argsOf b R W entry Rd m a` over Machine.machine envs, asking only `SameEnv e₁ e₂`
  (link, rsp, bound) instead of SamePublic: the admissible entry fixes rip, df and the used arg regs; R9 of a 5-arg
  call after an earlier call may differ (subtree leaf calls). publicTrace_ctx and call_same(_run) take SameEnv.
- ssz_level_root/PubCallS.lean `Setup.call_run_x`, PubCallH.lean `Setup.hash_run_x`: copies of call_run /
  hash_run exposing the callee trace, Exec, entry, admissible (python copy of the proof; only statement/refine changed).
- ssz_level_root/PubAgree.lean: MerkleRec.read_of_load (equal 8-byte loads -> equal bytes), MerkleRec.pubShared_frame,
  rdS_agree (subtree call memories agree on RdS; Range bytes via read_of_load on AtS.lo/depth), ctx_agree (hash call
  memories agree on ctx.sha via MixSetup.ctxSame), sub_ok (EqualAt via `joint n`, bounds, entry, measure, bS value).
- ssz_level_root/Pub.lean: SameObs.run_app, tail_same (post + ret), `pair` (whole two runs, both branches),
  `MerkleRec.root_pub : RootPubStep`.
- Trap: call_same / call_same_run need explicit (s₁ s₂ i₁ i₂ := ...) or the `by` side goals see metavariables.
- NEXT: LeafPubStep (narrow child_level trace lemma first), then SubPubStep.
- read_of_load and pubShared_frame moved to MerkleRecPub3.lean (MerkleRec namespace), reusable by leaf/subtree.
- ssz_child_level/PublicNarrow.lean: `RdC`, slotAgreeN, args_frameN, `ssz_value_level.Setup.trTop_agreeN` (agreement
  on pubShared only), mode_frameN, slotP_frameN, callee_sameN, `ssz_child_level.publicTraceN` (entry m₁, entry m₂,
  admissible both, SameEnv, agreement on RdC m₁ a -> SameRun). Python copy of Public.lean with the sets narrowed.
- CheckX86_64 prints root_pub and publicTraceN (clean axioms); `lake build CheckX86_64` passes.

## LeafPubStep plan (not started beyond publicTraceN)
- Packed path: `Setup.packed` gives an existential length (n ≤ 48), so run_unique cannot identify it. Rebuild the whole
  packed run instead: pre (Head.pre, 12, rebuild like level_root head_acc: enterCode 0x8 4 + preB) + dispatch (2) +
  packB (pack_facts/pack_access: reads level+0x10, +0x18, index; writes out 0..32) + copy_run (Copy.lean: exact
  copyAcc (rsi) (rdi) n with n = packedCopyCount (L m a) (idx m a), rsi = nv (L.a + 32 idx), rdi = nv out) + jmp +
  post (8) + ret, all plain except ret -> closes 0, then finished_unique against the Exec trace. Everything in the
  list is a function of (rsp, args, L m a, idx m a): equal in both runs (levelAt_same on level 80, index agreement).
- Child path: child_block (5) acc copy; copy CallCRun.call_child into call_child_x exposing (trace, Exec, entry,
  admissible) like PubCallS; SameRun of the child_level runs by publicTraceN (agreement RdC at mcC: off-stack bytes
  keep entry values (mcC_off) and RdC(mcC) ⊆ RdL(m) by pubShared_frame + slot frame; index word: the leaf's own index
  arg, not stack); root_block acc; copy CallRRun.call_root into call_root_x; IH (QP n).2.2 at mcR with agreement RdR
  (mcR u) (la m a): child Level 80 bytes at work+8 = HoldsLevel (childLevel D m L idx).1 in both runs (child_level
  result, CallSiteLeaf), child slot span ⊆ parent span (CallSiteLeaf.levelRoot_call (c)), shared bytes unchanged.
  Measure/bounds as leaf_case in MerkleRec.lean (copy into a `root_ok` like sub_ok).

## SubPubStep run (2026-12-04, agent "sub")
Build: scratch sp/bb.sh <Module> (log sp/last.log).
- ssz_subtree_root/PubTwo.lean (builds): `Two e₁ e₂ m₁ m₂ a N₁ N₂ s₁ t₁ s₂ t₂` (SPiece in each run, one
  length, SameObs), Two.nil/append, `Two.of` (existing pieces = rebuilt runs by run_unique), `rebuild`
  (listed straight block of st -> Run with T.map snd = blk), rebuild_one, calls_block, sameObs_block,
  sameObs_jcc/jmp.
- ssz_subtree_root/PubHead.lean (builds): `Setup.head_acc` (19 steps, access = headAcc rsp range level),
  `head_two`.

## LeafPubStep run (2026-12-04)
- Build script: mp/bbL.sh (own log mp/lastL.log).
- ssz_level_leaf/PubLocal.lean (builds): preAcc, postAccL, Setup.pre_acc (12), dispatch_acc (2, [read level+0]),
  childb_acc (5, []), rootb_acc (7, [read work+0, write work+8+0x60+0]), post_acc (8), tail_same (post + ret).
- ssz_level_leaf/PubPacked.lean (builds): packAccL, Setup.packed_x: packed path with EXACT length
  14 + (count+1) + 1 and access list packAccL a ++ copyAcc (nv (L.a + 32 idx)) (nv (out+0)) count (copy of
  `packed`, copy loop identified with copy_run by run_unique).
- ssz_level_leaf/PubCallC.lean `Setup.call_child_x`, PubCallR.lean `Setup.call_root_x` (builds): callee trace,
  Exec, admissible, contract entry exposed.
- NEXT: PubAgree (RdC agreement at mcC, RdR agreement at mcR, la m₂ a = la m₁ a, root_ok), Pub.lean (pair, leaf_pub).
- ssz_subtree_root/PubCallH.lean (builds): `Setup.hash_call_x` (python copy of hash_call; also gives callee trace,
  Exec at cenvC e (call d) u 576, HashPair entry + machine admissible at mc = step(call) mem, L0Agree m mc, hst).
- ssz_subtree_root/PubHash.lean (builds): `PubNums m₁ m₂ a` (L, lo0, dp equal; cnt_eq, mm_eq, hN_eq, lw_eq,
  hashArgs_eq), `pubNums ent ag` (from agreement on RdS), `HashPost` (hash_call's tail facts), `hash_two`
  (two Core states at one hash call offset with the same node numbers -> Two + HashPost in both runs; via
  publicTrace_ctx, ctx.sha agreement from L0Agree + ag).
- ssz_subtree_root/PubCallL.lean (builds): `Setup.leaf_call_x` (python copy of leaf_call; also gives callee trace,
  b = bL mc args, Exec at cenvC e (call ..) u b, Leaf machine admissible, LevelLeaf entry at mc, LeafSetup m mc a
  (xW e) kk, hst, mc frame (mc p = u p off [R-128, R-120)), after-call frame (f p = mc p off leaf-writable and
  off stack), the LevelLeaf.result at mc). NOTE: it does not export lvl64 (level bytes 0..64 kept); re-derive
  from the after-call frame (level bytes are not leaf-writable: copy the lvl64 block of CallL2.leaf_call).

### SubPubStep plan from here (what is left)
1. leaf_two (crux), file PubLeaf.lean: inputs both Setups (N = bS m a), ih : QP n, hμ, E, ag (RdS), Core u₁ u₂
   at 0xf1 with the leaf_call register facts, sx (index word lo+kk) both, and LEVEL AGREEMENT
   `∀ i < 80, u₁.mem.read (addr (level+i)) = u₂.mem.read (addr (level+i))`. Output: Two + leaf_call tail facts
   both runs + level agreement for f₁ f₂. Steps:
   - LeafOk for both runs from `joint n` exactly as MerkleRec.sub_case (copy into a lemma `leafOk_of`).
   - args equal: leafArgs m₂ a (xW e₂) = leafArgs m₁ a (xW e₁) (xW by E.rsp; sdp by PubNums.dp).
   - rdL_agree: ∀ p, RdL mc₁ args p → mc₁ p = mc₂ p. pubShared: pubShared_frame (L0Agree from
     kept_agree h.entry hs.keep) turns pubShared mc₁ into pubShared m₁, then mc₁ p = m₁ p (L0Agree fields) = m₂ p (ag)
     = mc₂ p. level 80: mc p = u p (level not stack) + level agreement. index: mc_eq (frame slot 0x20) +
     read_of_load on sx₁ sx₂. span: (kept_agree ..).2 + SlotAgree slotSame.span as in level_root rdS_agree.
   - SameRun by call_same with (ih.1 mc₁ args ent₁ μ) (μ as in sub_case: measure_same + measure_sub_leaf);
     SameEnv of callee envs: rsp by hst₁ hst₂ E.rsp; bound b₁ = b₂: bL = leafStack (lvL), lvL mc args = lvS m a
     (levelsOf_same, desc agreement) and lvS m₂ a = lvS m₁ a.
   - level agreement after the call: bytes 0..64 kept (not leaf-writable; lvl64 block of CallL2), bytes 64..80:
     run 1 result at mc₁; run 2 result at mc₂ moved to mc₁ by a NARROW copy of
     Reference/FrameContractRoot.lean LevelLeafFrame.result_frame taking AgreeOn (RdL m a) (slotAgree uses desc +
     span only; args_frame needs level 80 and index only); equal u64 words -> equal bytes.
2. Local parts with exact access lists, method of PubHead (rebuild + run_unique): zero_path (13), test20 (2),
   test21 (5), merge_end (5), store_part (13), close_start (2), post (8, copy level_root post_acc), ret; and the
   local blocks inside leaf_part (leafB + j0 store), merge_turn (m21/merge blocks, incM, jmp), close_turn parts.
3. Parts with existential lengths (count_part n<=9, work_part n<=16, fin_part n<=15, leaf_part, merge_turn,
   close_turn, loops): run_unique cannot identify them. Either copy their proofs with the exact length in the
   statement (python copy; branch conditions are public: dp, lo, cnt, mm, bits of k, pending bit) or rebuild the
   parts in two-run form from the block lemmas. Relational loop invariant = LSt/MSt/CSt in both runs with the same
   k, j, pending + rip equal + level agreement (80 bytes) at u₁ u₂; F and h differ (data).
4. Assembly: copy Step.to_ret/main_path in Two form, then ret (accessOf_ret), finished_unique as in root_pub.
- ssz_subtree_root/PubLeafFrame.lean (builds): MerkleRec.leaf_slotAgreeN, leaf_args_frameN, `leaf_result_frameN`
  (LevelLeafFrame.result_frame with AgreeOn (RdL m a) only).
- ssz_subtree_root/PubLeaf.lean (builds): l0_pub (L0Agree -> AgreeOn pubShared), slot_kept (Kept -> SlotAgree),
  `rdL_agree` (two leaf call memories agree on RdL mc₁ (leafArgs m₁ a (xW e₁)), from the level agreement of the
  two call states, the index words sx₁ sx₂, LeafSetup both, and leaf_call_x's mc frame). Next: leaf_two.
- ssz_subtree_root/PubLeaf2.lean (builds): MerkleRec.leafOk_of (LeafOk from `joint n` + leaf measure < n + bL =
  leafStack (lvS)), MerkleRec.byte_of_u64eq, Setup.level_not_leafW (level bytes 0..64 not leaf-writable).
- ssz_subtree_root/PubLeaf3.lean (builds): `LeafPost` (leaf_call tail), **`leaf_two`** (the crux: one leaf call in
  both runs -> Two + LeafPost both + level bytes 0..80 equal after the call). Needs level agreement before the call.
- ssz_subtree_root/PubAxioms.lean: #print axioms of head_two, hash_two, leaf_two, rdL_agree, leaf_result_frameN:
  all [propext, Classical.choice, Quot.sound].
- NOT added to CheckX86_64 / scope.json (SubPubStep is not proved; sibling's leaf_pub exists in ssz_level_leaf/Pub.lean).
- REMAINING for SubPubStep: items 2-4 of "SubPubStep plan from here" above (local parts with exact access lists,
  the branchy/loop parts in two-run form carrying LSt/MSt/CSt both runs + same k/j/pending + level agreement,
  assembly + ret + finished_unique, then `sub_pub` and MerkleRecPubMain.lean).
- DONE: `Ssz.X86_64.MerkleRec.leaf_pub : LeafPubStep` in ssz_level_leaf/Pub.lean (builds, no sorry). Also
  ssz_level_leaf/PubAgree.lean: readLE_bytes_eq, holdsLevel_bytes, slotAgreeL, L_same, idx_same, childOf_same,
  la_same, childLevel_same', rdC_agree, rdR_agree, root_ok. Pub.lean: `ssz_level_leaf.pair`.
- Traps: `(childSlot ..).2` vs projections: a defeq check whnf-unfolds childSlot (timeout); `generalize` the
  childSlot term first. linter.constructorNameAsVariable times out on rdR_agree: set_option off in PubAgree.
- CheckX86_64: import ssz_level_leaf.Pub, `#print axioms Ssz.X86_64.MerkleRec.leaf_pub` added.
- sub_pub did not exist when this run ended: MerkleRecPubMain.lean (publicTrace_of (jointPub leaf_pub sub_pub
  root_pub) for the three) and scope.json public_trace are NOT done. Witnesses for leaf and subtree already existed.

## SubPubStep run 2 (2026-12-04)
Build: scratch sub2/bb.sh <Module> (log sub2/last.log).
- Method: `XP e m a N s t n A` (PubX.lean) = SPiece with EXACT access list A and no callee; XP.append,
  xp_block (listed straight block), xp_one (one-instruction piece: one_frame, jcc_piece, jmp_piece),
  `Two.of_xp` (two XP of one length, equal A -> Two). Local parts are python-style copies of the one-run
  part with XP pieces and the A rewritten to closed form in `fs e k` (fs_same E: equal in both runs).
- Level agreement: `LvEq a u₁ u₂` (80 level bytes equal), `LvKeep a u v` (one run keeps them), helpers
  lvKeep_off (part writes only stack), lvKeep_work (stack + work), lvKeep_hash (HashPost frame).
  Bytes 64..80 are subtree-writable (walkBytes), so LvEq must be carried, not derived from Core.keep.
- PubL1.lean (builds): cpAcc, test20_x, test21_x, store_part_x (+ memory facts).
- PubL2.lean (builds): leafB_x, j0_x, merge_pre_x, mst_hash, merge_post_x.
- PubL3.lean (builds): `Pair n e₁ e₂ m₁ m₂ a` (ih, h₁ h₂ at bS, μ₁ μ₂, E, ag), T2, merge_turn_two,
  merge_loop_two, leaf_turn_two, **leaf_loop_two** (whole leaf loop in both runs, data existential).
- NEXT: start parts (count/work/zero path), close loop, fin, post, assembly.
- PubC1.lean, PubC2.lean (build): close_start_x, test41_x, bit41_x, close_inc_x, cst_hash, setF_x, setT_x,
  set_post_x, cmpQ_x, clearF_x, clearT_x. PubC3.lean (builds): Pair.ctxZero_eq, close_turn_two,
  **close_loop_two**.
- NEXT: PubF1 (fin_x, post_x, tail_two), PubF2 (count_x, work_x, zero_x), PubMain (pair, sub_pub).
- PubF1.lean (fin_x, post_x, tail_two), PubF2.lean (count_x, work_x (+ memory off stack/work = m), workAcc),
  PubF3.lean (zero_x): build.
- PubMain.lean (builds, no sorry): Pair.lvEq_entry, Pair.finish, Pair.pair, **`Ssz.X86_64.MerkleRec.sub_pub :
  SubPubStep`**.
- NEXT: MerkleRecPubMain.lean (three publicTrace), CheckX86_64 #print axioms, scope.json public_trace.
- DONE (2026-12-04): lean/Proofs/SszProofs/X86_64/MerkleRecPubMain.lean: `Ssz.X86_64.ssz_level_leaf.publicTrace`,
  `ssz_subtree_root.publicTrace`, `ssz_level_root.publicTrace` = publicTrace_of (jointPub leaf_pub sub_pub root_pub).
  CheckX86_64: import MerkleRecPubMain, #print axioms sub_pub + the three publicTrace: all
  [propext, Classical.choice, Quot.sound]. scope.json public_trace set for the three. `lake build CheckX86_64` passes.
- Not done: lean/verification-scope.json registration (Registered/X86_64 files) for these three; not in this task.
