# ssz_child_level ARM64 handoff (run 2026-12-03 night)
Build: scratchpad/agent-arm64/cl/b.sh <ssz_child_level.Module> (log cl/build.log). One build at a time.
NOTE naming: asm mode 1 = FIXED (old file Fields.lean, lemma `fields`, 5296..5332), mode 2 = VARIABLE, mode 3 = FIELDS (Cont.lean).
## Machine side DONE (all built, no sorry)
- Prologue.lean: ProOut got field `mem`.
- Loop.lean: vAt, loopTr, cs_sub, Ctx.widen (in ssz_value_level ns), loop (induction).
- Var.lean: wiOf/wvOf/bbOf, restartOf, i0Of v0Of nOf varV, varEnd, varTr, WalkRoom, var_tail, var (5336..5420).
- Cont.lean: cN cR cB cP cA, contTr, ContFree, ContOk, cont (5336,5340,5424..5480).
- Defs.lean: s0 m0 S0 cC cL cX cH cI cM fP slotP slotB slotF argA memW memBl modeTr preTr W0 W F18.
- Head.lean: MEntry (machine facts), rd_mono, s0_sp, s0_reg, slot_room, enter, modes, to_bl.
- Tail.lean: callState_reg, call_ctx, S0_eq, m0_eq, frame_notW, from_bl (BL+callee via bl_run, movz, LEAVE).
## Next: contract side
- MEntry from Admissible + entry; Ok/LvPerm (callState u blOff) via value_level ok_of with callee Adm at memBl (needs frame lemmas
  valueLevel_frame / slot frame for callee entry at m_c). stepBound, Guarantees, Equal, Public.
- Coordinator 2026-12-03: zero table witness landed (ZeroTable.lean, ZeroTableBytes.lean): do value_level and child_level
  Example after equal.
## Contract side progress (all built)
- Entry.lean (machine, Adm, reg*, c*_eq, S0_toNat, frame_stack, notStack, m0_byte, rd0, rdok0), Ref.lean (Ref.cs, same, slot,
  node_addr, fixed_cs, var_cs, var_walk, var_snd, var_header, nonvar_snd, fields_facts), Vals.lean (rdL, cI_eq, cM_eq, vAt_walk),
  WSets.lean (notW0, notW, child_within, walk_within), VarBr.lean (var_start, var_scan, varV_eq), ContBr.lean (shl5, rdokA, rdokL,
  rdokL0, node/field/ctx bytes, ContVals, cont_vals), MEntryOf.lean (mentry, slot_vals), Callee.lean (mcOf, slotOf, memBl_byte,
  slot_read, cs_lt), CalleeEntry.lean (bArgs, slot_at, callee_frame via Frame.calleeFrame, calleeE, AtCall, callee_adm).
- Frame.calleeFrame (Reference/FrameContractLevel.lean) gives callee entry + valueLevel = childLevel.1 + readable map.
## Next: Run.lean (to_bl+from_bl with callee ok_of/lv_perm), Footprint, Equal, Public, Example.
## MILESTONE: Ssz.ARM64.ssz_child_level.equal PROVED (Equal.lean, built, no sorry). stepBound = 110 + 6*idx.
- Run.lean (trC, hsha_of, run_of), Foot.lean (GoodC, AllC, MFoot, trC_good), FootOf.lean (Rp, Wp, mfoot), Equal.lean.
## Next: CheckARM64 + scope.json; Public.lean (public_trace); Examples (value_level, child_level) with ZeroTable witness.
- CheckARM64 green (lake build CheckARM64), child_level equal axioms clean; scope.json status proved (no public_trace yet).
## public_trace plan
- Callee trace: value_level okR_of uses P = callee readable, which includes the 8 unwritten slot bytes [S0+120,S0+128)
  (stack garbage, differs between runs). Plan: OkR24 copy with P24 = shared ∨ Within slot 24 ∨ slotSpan; trOf_same'
  (regs 0..3, sp, base, read64 equality at Rd8 P addresses); preTr congruence (loopTr_congr); memBl congruence.
- DONE: ssz_value_level/OkR24.lean (P24, okR24); PubVals.lean (write_congr, slot3_congr, p24_class);
  Public.lean part 1 (loopTr_congr, varTr_congr, contTr_congr, trOf_eq) built. Trap: never `rw` inside `if` on memory
  reads (whnf timeout), use simp only; `have h' := h` max recursion -> generalize first.
- In progress: Public.lean part 2 (stack_iff, m0_same, rdEq, rdR, ValsSame/vals_same), then preTr_same, memBl byte
  congruence, callee trOf equality, public_trace.
## MILESTONE: public_trace PROVED (Public.lean). CheckARM64 green; scope.json has public_trace; arm64.md updated.
## Not done: Example (non-vacuity) for ssz_value_level and ssz_child_level (zero table witness now in
   Reference/ZeroTable.lean: withTable, zeroTable_withTable; CtxFor and ShaList must be built in the example).
