# Handoff: LocalCall + Ssz.X86_64.ssz_child_level.equal (x86-64)

Build: scratch cl/b.sh <Module> (lake build, errors only, log cl/last.log).
`lake build CheckX86_64` passes (2026-12-03 end of run).

## DONE
- lean/Proofs/SszProofs/X86_64/LocalCall.lean (Ssz.X86_64.LocalCall): EqualAt, equal_iff, equal_of_induction,
  closes_finished, isReturn_op, last_ret, ret_cases, `call`, foldl_max_ge, le_stackUse, byte_cases.
  `call`: EqualAt for Machine.machine r argsOf boundOf spec.readable spec.writable at mc a; live s;
  fetchLinked s = some i; isCall i; Env e (e.link = link, e.cpu = step i s); admissible e mc a; notRet (no ret is
  fetched at the return address in a text-loaded memory) =>
  ∃ trace f run: Run s ((s.rip,i)::trace) f, balanced closes, Run e.cpu trace f, closes 0 trace,
  run = project e f trace, Exec e f run, Guarantees (all 8 fields), Returned e f, f.ms = none, TextLoaded f.mem.
  Axioms: call [propext, Quot.sound]; equal_of_induction [propext, Classical.choice, Quot.sound].
- ssz_value_level/Witness.lean: nonvacuous (true zero table at 0x210000 via ZeroTable.zeroTable_of_list,
  machine memory = writeSeg of the table bits; builds in ~20 s). In CheckX86_64 and scope.json.
- ssz_child_level/ (builds): Code (listed per instruction, pcAt, one_run, fetch_listed, pc_*, call_target,
  size 245), Steps (addRMd, shlRI, imul2/imul3 full equations, df_* lemmas, accessOf addRMd/shl/cmpRR/cmpRI),
  Entry (args, machine, Setup, Allowed, stack_iff [R-96,R+8), rsp_sub, Piece (run,len,closes,depth<=104,
  safe on dataBytes, calls = "ssz_value_level"), Piece.append/nil/congr, SafeAcc, safe_of_acc, block_piece,
  one_piece), Blocks (pre, fixB, varA, varB, stepB, varC, fldB, argB: facts/access/rsp/straight;
  fixP fixM varM fldA fldC fldM fldN).

## Reference side is READY (no waiting)
- Reference/FrameContractLevel.lean `Frame.calleeFrame : CalleeFrameStmt`: from ChildLevel.entry m a, a
  `changed` set (not sharedReads, not parent slotSpan, not child) with mc = m outside it, slot bytes in changed,
  slot%8, Fits slot 32, slotAt mc slot = (childSlot D m L idx).2 => ValueLevel.entry mc (calleeArgs a (D.nodeAddr c.1)
  slot), valueLevel at mc = (childLevel D m L idx).1, callee readable ⊆ child readable ∪ slot.
  Take changed = caller stack ∪ walkBytes level.
- walk loop: ValueLevelWalk.walkScan_eq; childLevel_walkV, walk_fields (LevelBelow.lean); bounds
  MerkleWalkBounds.ChildLevel.child_nowrap; fields: ChildShape.level_shape + NodeValid (element+length <= fieldsCount).

## Plan for the rest (not written)
1. Pre.lean: ENTER piece (block_piece l_enter, Frame.enter_*), pre piece, jne. Keep0 e M (non-stack = entry),
   Keep e a M (non-stack non-walk = entry), keep_u64 loads, keep_text. Head state at 0x22:
   rsp = nv(R-88), rbx = ctx, r12 = level, r13 = nv idx, r14 = child, rax = nv mode, df false.
2. Fixed (mode 1), Var (mode 2: varA, jae, varB?, loop invariant rcx = i, rdx = walkFrom m i L.b against walkScan,
   exit at i = idx, varC), Fields (else): reach 0xd6 with slot bytes = childSlot, rsi = nodeAddr c.1.
   Steps: 7 ENTER + <=36 + 5*idx; stepBound m a := 120 + 5 * idx m a (callee 64).
3. Call.lean: argB piece, admissible of callee env ⟨link, step callI u, e.authority, 8⟩ at mc := (step callI u).mem.read,
   EqualAt from ssz_value_level.equal via LocalCall.equal_iff, then LocalCall.call (notRet: fetch_listed at 0xe4 gives
   zeroD). Callee piece: depth via le_stackUse (callee rsp R-96), safe via byte_cases + G.reads/G.writes +
   calleeFrame readable inclusion; calls: callName = "ssz_value_level" (target from call_target, != sha by
   Link.Valid.apart), callee calls = [] by G.calls.
4. Post: zeroD rax, LEAVE (copy verify Leave.leave_tail, ssz_hash_pair.pushMem_slot), ret. rollback vacuous
   (status 0). result via ValueLevelWalk.ChildLevel.result_iff_walk or directly childLevel.
5. publicTrace: callee part through ssz_value_level.publicTrace; dataBytes of caller = filter of callee's.

## Milestone 2 (run 2, built): Mem (Keep0/Keep/Saved, loads, stack addresses, depth), Head (jump pieces, enter_piece,
Setup.head -> state at 0x22), Ref (cs/cw abbrevs, Ready structure at 0xd6, u64_store_same/other), Fixed (Setup.fixed:
Head at 0x22 -> Ready, 9 steps; slot_stores, level_out, level_safe), Desc (layout, desc/ctx loads, fields_shape,
dispatch2 -> 0x52), Fields (Setup.fields -> Ready, 17 steps), Var (header_ok, var_start, loop: 0x6a -> 0x77, 5n+2).
Next: Var2 (varA/jae/varB start, varC with walk stores; needs slot_stores variant on Keep), Call, Leave, Equal.
- Built: Var2 (Setup.variableMode -> Ready, n <= 18 + 5 idx), CallEntry (loaded_frame, cargs, cenv, AtCall, call_step_eq,
  changed_ok, call_frame = calleeFrame applied: callee entry at mc, valueLevel = childLevel.1, readable inclusion, mc = m off
  stack/walk). Next: CallAdm (admissible of cenv), CallRun (LocalCall.call -> Piece + After), Leave, Equal.
- Built: CallAdm (cstack_iff, cstack_sub, call_admissible), CallRun (After, calleeName_vl, level_out2, call_run: AtCall s ->
  Piece s f (1+k), k <= 64, After f; uses LocalCall.call + ssz_value_level.equal). Next: Leave (xor, LEAVE, ret), Equal.
- Built: Final (to_call, slot_addr, post: After -> W at 0xf4 with callee-saved restored, rax 0; return_read).

## Milestone 3: Ssz.X86_64.ssz_child_level.equal PROVED (Equal.lean), stepBound m a = 110 + 5 * idx m a
- Axioms [propext, Classical.choice, Quot.sound]; in CheckX86_64 and scope.json (status proved; publicTrace, witness missing).
- Trap: after `unfold result`, `exact hf.walkI` timed out on (cw m a).1 vs (childLevel ..).2.1; fix: `unfold cw at w`.
- Trap: multi-line `{s with ...}` instances fail to parse inside terms; keep them on one line.
- Next: publicTrace (callee part via ssz_value_level.publicTrace; caller dataBytes = filter of callee dataBytes), Witness.
- Witness.nonvacuous PROVED (container with one Boolean field, fields mode). In CheckX86_64 and scope.json. Only publicTrace missing.

## publicTrace plan (NOT done)
- Pieces only carry `safe` (footprint) and an existential trace; publicTrace needs exact access lists and exact step counts.
- Add to Piece an `acc : accessList obs = A` (or prove a second "Trace" structure) with A in public terms; Blocks *_access
  lemmas already give exact lists in state registers. Exact step count of the variable path: 2+1+3+1+(2 if idx < walkI)
  + 5 (idx - i0) + 2 + 6 + 1 (walkI, idx are readable, so public).
- Callee part: Ssz.X86_64.ssz_value_level.publicTrace on the two call memories (they agree on the callee readable bytes:
  calleeFrame readable inclusion + both slots hold the same public values). The caller's dataBytes over the callee
  observations equal the filter of the callee's run.reads/writes by (not caller stack, not code), since the callee stack
  is inside the caller stack (cstack_sub) and the link is the same.
