# ssz_get_generalized_index ARM64 handoff

Folder: lean/Proofs/SszProofs/ARM64/ssz_get_generalized_index/. Scratch: scratchpad/agent-arm64/ggi/ (dec.txt = decoded instrs).
Coordinator (msg): do NOT write own descriptor-walk reference; use lean/Reference/SszReference/Reference/GindexWalk.lean
(`Ssz.Reference.gindexStep`, `gindexWalk`) + lean/Proofs/SszProofs/Reference/GindexWalk.lean (equals getGeneralizedIndex,
restates contract result). Do machine side first; check for those files before fixing the invariant; report mismatches.

## Done (all compile)
- Step.lean: Ctx, upd, St C o r p s (status/pc/mem/sp/regs/flags), Code o i, ev/ld/pl events, step_* per instr form.
- Code.lean: c<offset> : Code o instr for all 121 instrs (6704..7184).
- Arith.lean: flag lemmas cond_cs/cc/eq/ne/hi/ls, cond_ne_add1, awc_sub_fst, imm_ext, imm16_ext, shift64_lsl0, ubfm_*.
- Model.lean: pure model: MEv, evs, Lp(x1 x3 x11 x14 x15), Kc(x9 x10 x12 x13), Out(next/done/fail), t50/t51/t52/tail,
  lenK/lenPath, fieldPath, vecPath, elemPath, posPath, iter, loop, proEvs/proK/proL, failStatus.
- Lands.lean: Keeps/Keep/temps, Live, KOk, Lands C r s res, Lands.pre, Lands.fail, macro rv.
- Tail.lean: blk50..53, tail_lands.
## Next: path lemmas (lenPath, fieldPath, elemPath, vecPath, posPath), iter_lands, loop induction, prologue, final blocks,
  then contract side (Entry, invariant vs gindexStep, Equal, Public via rdR trick: model reads rdR m = u64 read restricted
  to readable bytes, so public trace is free), Example.
## Style that works: obtain ⟨t1,g1,h1⟩ := step_X h L cOFF (by decide)...; exact ⟨t, _, g1.trans (g2.trans ...), hN⟩ (event lists defeq).
## Milestone 2 (machine side done, builds)
- Paths.lean: RdOk/Good, lenPath/fieldPath/bytes/bits/blk25/vecPath/elemPath _lands. Iter.lean: posPath_lands, iter_lands.
- Final.lean: loop_lands (fuel induction), ret_walk, exit_walk, step_str, pro_lands, done_walk.
- Reference walk landed: Ssz.Reference.gindexStep/gindexRun/gindexWalk; Proofs: GindexWalk.result_iff_walk, GindexStep.Inv, GindexRel.step_rel.
- MISMATCH to report: gindexStep index after depth splice is (i1 <<< depth) % 2^64 ||| leaf; asm LSLV shifts by depth mod 64,
  so at depth = 64 the asm keeps i1 ||| leaf. Only differs when over is set (i1 ≠ 0), so results agree. Invariant uses
  (x1 ≠ 0 ↔ over) ∧ (¬over → x15 = index).
## Next: Sim.lean: iter vs gindexStep relation; then Run (whole call), Entry, Equal, Public, Example.
## Milestone 3 (builds): Splice.lean (MRel, nstep1/2, rel_list, rel_depth), Values.lean (bv_*, clz_eq, dep_eq, packed_eq),
  Sim.lean (Rd, W, stepAt, LoadsOk, LRel, Corr, step_pos, tail_sim, leaf_*, kind_range, pos_sim), IterSim.lean (iter_sim).
## Next: LoopSim (induction with step_rel for next Inv), Call (whole walk: pro_lands + loop_lands + done/exit), rdR def,
  Entry/Equal/Public/Example. Trap: whnf timeouts when unification fails on descriptorAt/u64At terms -> give explicit terms,
  avoid `apply` search tactics; files importing SszReference need `lake build <module>`.
## DONE: equal, public_trace, Example.nonvacuous build; axioms propext, Classical.choice, Quot.sound only.
Files: Step Code Arith Model Lands Tail Paths Iter Final Splice Values Sim IterSim LoopSim Length Call Run Footprint Equal Public Example.
stepBound m a = 64 * pathCount m a.path + 80.
