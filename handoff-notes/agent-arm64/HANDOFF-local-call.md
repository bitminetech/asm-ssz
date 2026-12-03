# Local call / depth machine handoff

## Milestone 1 DONE (lake build CheckARM64 green, 65 print lines, all within propext, Classical.choice, Quot.sound)
- Trace.lean: callInstr (BL, BLR), depthAfter, DWalk base sha d s t evs (last at depth 0 RET + alive; step with
  inner : ¬(ret ∧ d = 0), rest at depthAfter i d). Walk base sha ret := DWalk 0 ∧ t.pc = ret (def; Walk.last theorem
  keeps old signature). DSeg d d'. RetSeg s u evs := ∀ k, DSeg (k+1) k. DWalk.dseg, DWalk.retSeg.
  Seg base sha ret := ∀ d t rest, DWalk d u t rest → DWalk d s t (evs ++ rest) (flat at every depth, ret phantom).
  Seg.walk (apply a Seg to a Walk; replaces old `seg _ _ w`), Seg.call (BL step + RetSeg = flat Seg), Seg.cons needs
  notRet and notCall. seg_plain has trailing autoparam notCall (by rfl/decide); generic step lemmas in value_level,
  vmp, ggi Step.lean got the same trailing autoparam `nc` and pass `(nc := nc)`.
- Contract.lean: Exec := ∃ evs, DWalk e.base e.sha 0 e.state f evs ∧ run = project; Admissible has no retOutside.
- ShaTrace: seg_of_staticPath and sha_seg give RetSeg (no `away`). vmp sha_seg_keep same. All `away`/away_of removed.
- LocalCall.lean (shared): EqualAt, equal_at, calleeEnv, local_call, local_call_ret, local_call_pc.
- ssz_value_level.equal := equal_of + level_fits (LevelBounds.value_level_walk_below). In CheckARM64.
- ssz_child_level/CallValue.call_value rebuilt with Seg.call + vrun (no hret). Old child LocalCall.lean deleted.
## Next: value_level Example (ZeroTable question), child_level proof.

## Milestone 2 (CheckARM64 green, 73 print lines, all within the 3 allowed axioms)
- LocalCall.lean also has equal_of_induction (strong induction on a measure μ, EqualAt at e m a).
- value_level Example NOT done. Entry needs Context -> CtxFor -> ZeroTable m (ctxZero) with
  bytesAt m (a + 32 d) 32 = EthLib zeroSubtree d for every d ≤ 64 (the true roots, not just presence).
  Kernel: one SHA-256 of a 64-byte literal by `decide +kernel` takes about 2 s; `zeroSubtree 64` (EthLib zeroRoots,
  built by zeroRootM in StateM) did not finish in 6 min (killed). Likely no sharing of Z_d in combine Z_d Z_d.
  Way forward: prove `zeroSubtree (d+1) = combine (zeroSubtree d) (zeroSubtree d)` for d < 64 from the zeroRoots
  definition (no such lemma exists in Reference or EthLib), then 64 small kernel hashes against the image table
  (Image.lean words, table at text offset 8336, 2080 bytes), split over files. Rest of the witness: copy ggi
  Example (Boolean descriptor) + Ctx bytes + ShaList + Boolean PLACE slot.
- child_level (lean/Proofs/SszProofs/ARM64/ssz_child_level/), all built:
  Code (enter_code 5248 128, leave_code 5504 128), Step (step_str_sp), Prologue (pro: 5276..5292, ProOut),
  Fields (fields: 5296..5332 incl. mode test; SlotRoom; writes slot at SP+96), CallValue (call_value via Seg.call+vrun),
  Call (args_run 5484..5492 AtBl; bl_run = BL + callee, VOut).
- Still to do for child_level:
  * variable path 5336..5420 (cmp x9,#2; b.ne 5424; walk resume check 5344..5364; loop 5368..5388: invariant
    x10 = i, x11 = walkFrom; exit when i >= idx (b.cs); writes walkI/walkV at level+64/+72 (5392/5396); slot p=b=x11,
    form 1 (5400..5412); x1 = level.a (5416); b 5484).
  * fixed path 5424..5480 (mode fixed: elem node addr via NODE macro 5468..5480 ldr x16,[x19]; mov x17,#72; madd).
    Note 5468..5480 are reached by fall-through from fixed and by... check: fields/variable jump to 5484, fixed falls.
  * after BL: 5500 mov x0,#0 (step_movz), LEAVE via leave_walk (LeaveReady from VOut.ctx: sp, frame bytes untouched
    since callee writes only child 80 bytes).
  * whole run (ENTER enter_seg at s0 -> Ctx at enterState s0 128 with F = fun n => n == 18 ... choose F so that
    x0..x3, x9..x11, x19..x22 are free), then contract side: Ok/LvPerm at callState from the child entry needs
    the reference frame lemmas (Frame*.lean, coordinator: being added; do not prove private versions), then
    Guarantees, rollback trivial (status 0), result via ValueLevelWalk.ChildLevel.result_iff_walk and
    LevelBounds.child_level_below.
