# Merkle recursion ARM64 handoff (ssz_level_leaf, ssz_subtree_root, ssz_level_root)

Build one module: scratchpad agent-arm64/mr/b.sh <Path.After.SszProofs.ARM64> (log mr/build.log).
Instruction dump of the three functions: mr/dump.out (offsets 5536..6404).
Offsets: level_leaf 5536 (216 B, ENTER 0 = 96 frame), level_root 5760 (156 B, ENTER 48 = 144),
subtree_root 5920 (488 B, ENTER 32 = 128). BL targets: 4704 hash_pair, 5248 child_level.
No relocations in 5536..6408 (relocations only at 4784, 8204).

## Coordinator repair (done first, 2026-12-03)
- Contract.lean `Admissible.dataApart` is now `∀ p, writable p → ¬image e p` (was readable ∨ writable).
  Readable bytes may lie in the text (zero table). dataBytes already drops image bytes from Run.reads.
- Fixed uses: ssz_hash_pair/Entry.lean (notImage), ssz_child_level/CalleeEntry.lean (callee dataApart),
  ssz_value_level/Example.lean and ssz_child_level/Example.lean (data_range p (Or.inr hp)). scope.json text.
  lake build CheckARM64 green after it (1267 jobs, all axioms clean).

## Design
- KeepWalk.lean: PermInv (perm equal, lazy-free not set) kept by every instruction -> every DWalk.
  Gives Keep (canRead/canWrite) and, with image bytes unchanged (callee unchanged guarantee), Linked.
- Induction at cumulative stack bounds (CallSiteBounds rootStack/subStack/leafStack), lift at end.

## Status (all built, no sorry)
- KeepWalk.lean: PermInv, permInv_exec (all 91 instrs, ~50 s), permInv_evalInst.
- MerkleRecBase.lean (ns Ssz.ARM64.Contract): Inner (same images, stack inside), dataBytes_inner,
  mem_dataBytes_inner, calls_inner, dataBytes_append, calls_append, stackUse_ge/le, Good (rd wr cl st) with
  nil/append/mono/of_callee, sub_shift, stack_callee, DWalk.permInv, local_call_walk, withStack, equalAt_lift.
- MerkleRecStep.lean (ns Ssz.ARM64.MerkleRec): copy of value_level/Step.lean with Plain = 5536..6408.
- MerkleRecStep2.lean: pairEv, step_str_sp, step_ldr_sp, step_stp.
- MerkleRecCall.lean: keep_of_permInv, codeLoaded_keep, lib_length, linked_keep, callee_reg/sp/mem, Kept,
  step_lcall (BL + callee from EqualAt + Admissible -> Seg, Ctx after, Guarantees, unchanged), sp_sub_toNat,
  callee_adm (callee Admissible from caller's: k frame bytes, locals L, readable/writable inclusions).
- ssz_level_root/Code.lean, ssz_level_leaf/Code.lean, ssz_subtree_root/Code.lean generated (iNNNN, enter_code,
  leave_code); level_root Code built.
- MerkleRecDefs.lean: names (transitive 7), rootArgs/subArgs/leafArgs, rootLv/subLv/leafLv, rootSpec/subSpec/leafSpec
  (withStack, cumulative stack), rootM 5760/subM 5920/leafM 5536, cst (StepConsts), K = 2^64, stRoot/stSub/stLeaf.
- MerkleRecBridge.lean: levelsOf_agree, workNeed_agree, measure_agree, apart_of_disjoint (Layout).
- MerkleRecCall.lean also: Ctx.widen, local_ne_sha, calleeName_at, good_bl.
- ssz_level_root/Pre.lean: s0 S0 F18 Wr rC rL rK rO dep memBl preTr PreOut, within96/104, pre (5788..5832). BUILT.
- ssz_level_root/Facts.lean: Bnd Adm adm_of reg0-3 fit bound room S0_eq S0_toNat S0_aligned stack_iff frame_toNat
  frame_stack enter_keep m0_eq frame_within notStack m0_byte rd0 rdok0. BUILT.
- ssz_level_root/Call1.lean: rA, pre_byte, stack_of_frameNat, work_pos, work_ge, range_setup (RangeSetup at the BL). BUILT.
- ssz_level_root/Call2.lean: Wall, IHSub, SubOut, sub_args, sub_fit, sub_len, call_sub. BUILT (30 s).
- MerkleRecDefs: rootSpec_readable/... field equations: ALWAYS rewrite with them, never rely on defeq
  (defeq of spec fields unfolds slotSpan/descriptor -> 6+ min).
- TRAP kernel deep recursion: any kernel defeq step that must reduce `S0 e.state`/`rA e.state` (enterState
  chain) explodes. Prove list/arg facts (argRegs, argFit, length) in separate lemmas over a variable r, then
  instantiate (sub_args etc.). Also `rcases h with rfl` on v = a.ctx recursion: use `h <;> rw [h]`.
  Trap: builds are slow when the reference agent changed CallSite files (whole upstream rebuild, >10 min);
  other agents build at the same time. Do not use `timeout` on lake (kills mid-upstream build).
## Plan for level_root rest
- Post.lean: 5840 ldr mixin (RdOk level+48), cbz; mixin path 5848..5880 (ldr +56, str sp+112, str xzr sp+120,
  stp xzr sp+128, movs, add x2 sp+112) then BL hash_pair (equal_at ssz_hash_pair.equal, env bytes 512,
  callee_adm with L = Within (S0+112) 32, MixSetup); 5884 movz; LEAVE 5888 (leave_walk, frame slots from Ctx).
- Equal.lean: root_step : entry -> rootM.admissible -> IHSub -> EqualAt rootSpec stRoot rootM e m a;
  Guarantees from Good (own events: frame/locals are stack; level loads readable) + SubOut + hash Guarantees.
- BUILT also: MerkleRecGood (OwnOk, good_of_own, ownOk_pev/aev/pair/pairEvent/plainEvent), MerkleRecLeave
  (leave_ctx), MerkleRecBytes (byte_of_extract, mixin_byte), level_root Post (level_notW, level_rd, level_val,
  rL_add, frame_notW, tail), MixSetup (rootAt_congr, rootAt_mixin, shared_notW), MixSteps (mixTr, mixMem,
  mixMem_eq, MixOut, mix_steps), Mix (hp_args, hp_fit, hp_len, xA, mix_byte, mix_setup), Mix2 (hp_stack,
  HashOut, call_hash).
- NEXT: ssz_level_root/Run.lean (enter + pre + call_sub + 5840/5844 + both paths + tail as one Walk with
  facts), Good for own event lists, then Equal.lean root_step : EqualAt rootSpec stRoot rootM e m a.
## MILESTONE (2026-12-04): level_root step PROVED
- ssz_level_root/{Head,Body,Body2,Equal}.lean built, no sorry.
  Ssz.ARM64.ssz_level_root.root_step : LevelRoot.entry m a → rootM.admissible e m a → IHSub m a →
    EqualAt rootSpec stRoot rootM e m a
  IHSub m a := ∀ e' m' a', SubtreeRoot.entry m' a' → measure (SubtreeRoot.D m' a') a'.node .subtree <
    measure (LevelRoot.D m a) a.node .root → subM.admissible e' m' a' → EqualAt subSpec stSub subM e' m' a'.
- Pattern for the other two (copy): Facts (Adm, regs, bound, room, S0, frame_within, notStack, m0_byte, rd0,
  rdok0), Pre (steps to first BL with Ctx W small), CallN (setup lemma for the CallSite structure, then
  call via callee_adm + IH/equal_at + step_lcall; extract Guarantees fields with *_spec equations), Good of own
  events (good_of_own + ownOk_*), FinOut, X_finish (EqualAt from one Walk + Good + bounds; abstract list L!).
- Trap: never elaborate Guarantees fields against a concrete event list (whnf timeout); use X_finish with
  an abstract L. `obtain ⟨rfl, rfl⟩ := walk'.unique ...` deletes the named final state; use subst after facts.
- Trap: BSD sed has no \b; `Fin` clashes with Lean's Fin.
## MerkleRec.lean (built): SubStep, LeafStep (the two missing steps, as Props), Joint n, joint (induction on n,
   uses root_step), adm_lift, names_sub_*, equal_root_of (LevelRoot.spec.Equal .arm64 stRoot (machine .. 5760
   rootArgs), CONDITIONAL on SubStep and LeafStep). Contracts' callees lists are now transitive (7 names).
## Coordinator notice 2026-12-04 (gaps C, D, LeafKeep): new LAST entry conjuncts coming for the three entries:
   value & descriptor bytes apart from sha 88; work + workSize < 2^64. Call-site setups (LeafSetup etc.) will be
   restated to take loop-invariant facts. Until CHANGES.md shows them, carry named hypotheses ShaSafe, wend,
   LeafKeep in the subtree/leaf step lemmas. root_step does not need them (destructuring patterns end in `_`).
## Next: level_leaf (LeafStep): new steps needed: cbnz (5588), UBFM lsl 5 (5612; ggi/Arith has
   `evalBitfield .W64 .UBFM d v 63 62 = v <<< 1 := rfl` style), csel rd rn rm CC (5632), sub imm (5652, 5692),
   ldrb post (5644), strb post (5648); packed loop invariant vs packedLeafWalk; calls child_level (5680,
   equal_at ssz_child_level.equal, LeafCall.childLevel_call) and level_root (5716, IH, LeafCall.levelRoot_call
   with RootSetup). Then subtree_root (SubStep): frontier loop.
- MerkleRecStep3.lean built: exec_cbnz, exec_lsl5, exec_csel_rr, exec_sub_imm (no Ctx step wrappers yet). ldrb/strb post still to do.
## 2026-12-04 (agent 2): level_leaf progress
- Contract change landed (leaf entry 22 conjuncts; leaf result has 5th conjunct workSize kept when not packed).
  MerkleRec (with root_step) still builds after it.
- BUILT: MerkleRecStep4 (cbnz both ways, lsl5, csel_rr, subi, ldrb/strb post), ssz_level_leaf/{Base (s0 S0 F18 Wl),
  Facts (Bnd Adm Wall reg0-4 fit bound room S0_* frame_within notStack m0_byte rd0 rdok0 frame_notW), Head (pre to
  5588, HeadOut, W0, level_notW/rd/val, w0_empty), Tail (tail, good_enter, good_tail, leaf_finish), Loop (copyB,
  copy_loop, copyB_read), Packed (pack_setup 5592..5636), PackedRef (copy_src, cnt_eq, src_eq, zeroMem_out/in),
  PackedFin (packed_path: PathOut with result, Good, kept, length ≤ 182)}.
- NEXT: child path (5660..5716): ChildPre, call child_level (equal_at ssz_child_level.equal, LeafCall.childLevel_call),
  mid (5684..5712 incl. str work+104), call level_root via IH (LeafCall.levelRoot_call, RootSetup), ChildFin, then
  Equal.lean leaf_step : LeafStep.
## MILESTONE 2026-12-04 (agent 2): LeafStep PROVED, no hypotheses
- Ssz.ARM64.ssz_level_leaf.leafStep : MerkleRec.LeafStep (axioms propext, Classical.choice, Quot.sound).
  MerkleRecLeaf.lean: MerkleRec.equal_root_of_sub (subStep : SubStep) : LevelRoot.spec.Equal ... (only SubStep left).
  CheckARM64 + scope.json updated; lake build CheckARM64 green (1319 jobs).
- Files ssz_level_leaf/: Base Facts Head Tail Loop Packed PackedRef PackedFin ChildA ChildB ChildC Equal.
  Patterns worth reusing for the subtree step:
  * Ctx with W := Wl s Wc B; start a stretch under W0 (nothing) when the next call needs memory = entry
    memory, widen with Ctx.widen; W for "only out written" = Wp.
  * child_call (ChildA) = template for a call through a library `equal` (callee_adm with L := False).
  * child_root (ChildC) = template for a call through the IH; generalize the callee stack bound
    (`generalize hBc' : rootStack .. = Bc at admR callee hBc`) right after the IH call, pass `(by rw [hmc]; exact hBc)`
    to callee_adm (else whnf timeout). Use l0agree_of_kept / span_of_kept with a `kept` invariant.
  * same_w64, holdsU64_same, holdsLevel_same (ChildB) for frame facts after an 8-byte store.
  * Traps met: `G.steps` is `(project ..).steps`, state `have h : evs.length ≤ _ := G.steps`; rw on abbrevs
    (rL etc.) fails, use `show` / `exact`; `rw [e0]` before `e8` destroys the e8 pattern; `by cases h` inside
    ⟨..,..⟩ needs parentheses; Within over BitVec needs A.toNat + 8 ≤ 2^64 to rule out wrap.
## NEXT: SubStep (ssz_subtree_root, 5920..6404, ENTER 32 = frame 128, locals sp+96..128)
  Not started (only Code.lean). Plan: Facts/Head (5948..: ldr range lo/depth, count compare), ZeroPath
  (b.lo not taken: COPY32 zero tree; Copy32.lean has helpers), Setup (m = min(count-lo, 2^depth), frontier
  x27 = work+8, h x28 = x27 + 32(depth+1), leaf work at sp+112, size word store when not packed), leaf loop
  invariant vs Reference subtreeWalk (see x86 Blocks*/CallL*/CallH* and the x86 HANDOFF invariants), merge loop
  (hash_pair via ssz_hash_pair.equal + SubtreeCall.hashPair_call/HashSetup.of_kept), closing loop (zero roots),
  copy to out, LEAVE. Leaf calls through IH with SubtreeCall.levelLeaf_call (LeafSetup: keep, walk, x8, xFits,
  xWork, idx, hk, lwSize). Then MerkleRec: equal_root from joint; sub/leaf equal theorems via equalAt_lift
  (sub_stack/leaf_stack bounds), public_trace for the three.
## 2026-12-04 (agent 3): SubStep in progress (build script: scratch agent-arm64/sub/b.sh <Module>, log sub/build.log)
- BUILT: MerkleRecStep5 (step_lslv, step_lsrv, step_tbz_taken/next, step_ldp), MerkleRecCopy (copyTr, copy_seg:
  COPY32 as 4 Seg steps under Ctx, mem = copyMem), ssz_subtree_root/{Base (s0 S0 F18 Ws Bnd Adm Wall Ctx.trans regs fit
  bound room S0_* frame_within notStack m0_byte rd0 rdok0 frame_notW local_stack local_within ws_contract),
  Head (pre: 5948..5976, HeadOut at 5980, W0, rdok_w0), Nums (lo dp cnt mm sz hN lw lws abbrevs, dp_le, nums,
  *_val loads), Start (head, good_head, ownOk_rd, ownOk_frame, pr_frame), Tail (tail 6376+LEAVE, good_tail,
  sub_finish), Bytes (rootAt_congr2, rootAt_copy, copy_out), ZeroPath (shl5, add_shl5, cc_ofNat, cs_ofNat,
  good_copy, ctx_fits, zero_fits, zero_rootAt, zero_rd, ctx_rd, rC_add, zero_val, level_notOut, levelAt_same),
  Zero2 (perm_rd/wr, perm_st_rd/wr, w0_wall, zero_path: lo >= count, full result)}.
- PLAN loops: Ctx restarted at s1 = state at 6088 (k=0) with F = {18,19..25,27,28} (callees keep them), W = Wall;
  Ctx.trans back to s0 for LEAVE.
- BUILT (agent 3, cont.): SetupA (setup_a 5980..6036: x25 = mm; one_shl, sub_ofNat, c_ofNat), SetupB (holds_of_read,
  add_imm, SOut (state at 6088 k=0), lws_ge, lw_writable, frame_wr/rd, BOut, bTr, setup_b 6040..6060), SetupC (wr8,
  rdok_wr, local_notLw, local_self, l112_byte, setup_c 6064..6084 both modes -> SOut + Ctx(s0) Wall), Inv (FL, fl_kept,
  fl18, slot, Inv {walk wsz lwz l112 fr}, kept_of_ctx, byte_addr, inv_of_same, local_disj, inv_local),
  HashCall (hs_args/fit/len, node_lt, notHashW, HashOut, hash_call: any BL to hash_pair from a loop state, Ctx(s1) FL),
  LeafCall (IHLeaf, ll_args/fit/len, xI, LeafOut, notLeafW, leaf_call at 6124 via IH). All no sorry.
- TRAP: abbrevs (lo, dp, hN, lw...) are separate omega atoms from their bodies; use `show lo m a + k < _` or
  `simp only [hN, lw, lws, sz, dp] at *` in small lemmas.
- NEXT: Turn1 (LSt at 6088, pre_call 6088..6120, str xzr -> MSt j=0), Merge (merge loop by induction on k+1-2^j,
  6305 per iteration), Store (6180..6208 -> LSt k+1), Loop, Close (6212..6324), Fin (6328..6372), Equal.
- BUILT: Turn1 (leafF, Regs, regs_of, LSt (6088), MSt (6132), preTr, turn_a: LSt k -> MSt k 0 via leaf_call),
  Merge (bit_ofNat, shr_ofNat, MEnd (6180), bit_le, merge_turn), Merge2 (merge_end, merge_loop vs mergeRun,
  len + 6305 j <= 6305*64+3), Store (mergeRun_low, storeTr, slot_fit, inv_copy, store_part -> LSt k+1, good_store),
  Loop (leaf_turn vs leafTurn, len <= leafSteps + cst.loop; leaf_loop vs leafLoop, len <= n*(...)). No sorry.
- NEXT: Close1 (6088 exit + 6212/6216 -> CSt j=0 at 6220, pending word S0+104), Close2 (close_turn, 4 paths),
  Close3 (close_loop vs closeRun), Fin (6328..6372 + tail), Equal (sub_step : SubStep).
- BUILT: Close1 (CSt at 6220, shared_notW, kept_rd, zero_mem, zero_ptr, close_start), Close2 (COut, cout_same,
  close_head, close_inc), Close3 (pw_after, close_hash at 6280), Close4 (close_set: bit set, both pending cases),
  Close5 (close_clear), Close6 (close_turn vs closeRun step, close_loop), Fin (FinOut, fin_copy, fin_part).
- Equal.lean (sub_step, subStep : SubStep) and MerkleRecMain.lean (equal_sub_of, equal_leaf_of, the three
  `Ssz.ARM64.<fn>.equal`) written; SOut.out strengthened (lw word excluded only when not packed). Building.
- public_trace NOT started (would need lockstep two-run versions of every loop lemma).
## MILESTONE 2026-12-04 (agent 3): SubStep PROVED; three equal theorems unconditional
- Ssz.ARM64.ssz_level_root.equal / ssz_subtree_root.equal / ssz_level_leaf.equal (MerkleRecMain.lean), axioms
  propext, Classical.choice, Quot.sound. CheckARM64 updated (lake build CheckARM64 green, 1350 jobs); scope.json:
  three entries "proved", "public_trace_status": "not proved".
- NOT DONE: public_trace for the three (needs two-run lockstep versions of every loop lemma + callee public traces
  carried by the induction) and the level_root example.
