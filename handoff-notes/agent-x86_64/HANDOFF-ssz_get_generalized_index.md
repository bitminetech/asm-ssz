# Handoff: Ssz.X86_64.ssz_get_generalized_index.equal

Folder: lean/Proofs/SszProofs/X86_64/ssz_get_generalized_index/ (namespace Ssz.X86_64.ssz_get_generalized_index)
Scratch: scratchpad/agent-x86_64/gi/ ; single-file check: `$G/lean.sh <abs path>` (G = scratchpad/agent-x86_64)

## Finding (report it)
- x86 `shl %cl, %r8` masks the count mod 64. Reference `gindexStep` shifts by depth. Differ only when
  depth = 64 (chunks - 1 >= 2^63): asm keeps index ||| leaf, reference keeps leaf. Both set over there, so walks agree.
  Walk.lean: `asmStep` (shift by depth % 64), `asmWalk_eq : asmWalk D steps = gindexWalk D steps` (needs chunks < 2^64).

## Files (status)
- Steps.lean: BUILT (lake). Step equations for new forms + accessOf lemmas (acc_*). clCount s = masked CL count.
- Code.lean: checks with lean.sh (listed theorems, pcAt, block_run, one_run, pc_jump, pc_next, pc_canonical).
  Offsets: enter 0, init 14, head 74 (jae->441), h2 83 (jne->460), h3 96 (jbe->460), h4 109 (jne->172), h5 115 (je->137),
  h6 121 (je->137), h7 127 (jne->467), lenA 137 (jne->474), lenB 150 (jmp->441), posA 172 (jbe->191), posB 184,
  posC 191 (jne->244), contA 206 (jae->481), contB 215 (jmp->350), posD 244 (jae->488), posE 253 (je->265),
  posF 259 (jne->283), bytesB 265 (jmp->350), posG 283 (je->295), posH 289 (jne->313), bitsB 295 (jmp->350),
  elemA 313 (ja->339), elemB 335, elemC 339, lstA 350 (je->368), lstB 356 (je->368), lstC 362 (jne->383), lstD 368,
  depA 383 (je->430), depB 393, nxt 430 (jmp->74), fin 441 (jne->495), okB 449 (jmp->500), e81..e85 460..488 (jmp->500),
  e86 495, leave 500, ret 514. Frame: rsp = R - 88; locals 0 gindex ptr, 8 depth, 16 over word.
- Walk.lean: checks (asmStep, Sim, step_sim, run_sim, asmWalk_eq).
- Arith.lean: checks (flags: ae/e/ne/be/a of Flags.sub, e/ne of Flags.logic; imul_eq, mul_shrd, shr63, lea_dbl,
  shl1, bsr_index).

## Plan
- Entry (machine, Setup, Keep), Piece (bound 96, no calls), block facts, per-branch turn lemmas,
  loop induction against asmRun, exit (fin/okB/e8x, leave, ret), Equal, publicTrace, Witness.
- stepBound: function of pathCount.

## Milestone 2 (Entry, Piece built by lake before image rebuild; Head/Length written)
- Entry.lean BUILT: args, machine, Setup (bound 96), stepsBase/nodesBase/fieldsBase/cnt/stepAt, Keep (bytes outside
  [R-88,R-48) = pushMem), keep_store/keep_data/keep_text/keep_u64, desc_u64, node_u64 (i<nodesCount, off+8<=72),
  field_u64, step_u64, path_u64, stack_iff. NOTE: no `rN` abbrev (omega cannot see through it): write
  (e.cpu.regs.get .rsp).toNat.
- Piece.lean: Piece (run, acc, len, plain, depth<=96), append, join, block_piece, jump_piece, jcc_piece, jmp_piece,
  flag_jump; Com (live, rsp = nv (sp e) with sp e = R-88, keep, slot = gindex, rbx=cnt, rbp=k, r15, r12, r13),
  Com.frame, Com.store (8<=off<=32), local_apart, sp_add; abstract-state versions one_step, flag_jump', jmp'.
- Head.lean: Head structure, WalkOk, rd/wr, seg_done (k=cnt -> 441), seg_head (k<cnt -> 83), seg_h2 (->460 if packed
  else 96, r10 = step), seg_h3 (->460 if kind<=2 else 109, r11 = kind), seg_h4 (->115 if step=len else 172).
- Length.lean (untested): seg_lkind (115 -> 137 if list kind else 467), seg_lenA (137 -> 150 if k+1=cnt else 474),
  seg_lenB (150 -> 441, r8 = 2i+1, flag or bit63).
- TRAP: passing `X86.step i u` (a concrete step term) as a state argument makes unification whnf the step function
  (timeouts). Always `generalize` the post-step state (see seg_h2) or use one_step/flag_jump' (abstract result).
- TRAP: `{s with a := .., \n b := ..}` needs all fields on lines after `{s with` (column rule).

## Milestone 3: Head.lean and Length.lean BUILT (lake)
- Patterns that work: one_step (hregs/hmem/hrip/hms by `rw [instrdef, step_lemma ..]`), flag_jump' then
  `rw [e_sub, reg, show (4 : Val) = nv 4 from rfl, nv_eq_lit ..] at r1`; straight blocks: block_piece + facts each by
  `simp only [runBlock, List.foldl, blk, instr defs, step lemmas, live]` (for shrI pass `st : ∀ x, x.ms = none → ..`).
- After a piece, `generalize runBlock blk u = u1 at ...` before using u1 as the next state.
- refine ⟨tr1 ++ tr2, t, by simpa using p1.append p2, ...⟩ (give the trace explicitly).
- Next: Position.lean (posA/posB/posC 172..204, contA/contB, posD..posH, bytesB, bitsB, elemA..C), List.lean (lstA..D,
  depA, depB, nxt), Exit.lean (e81..e86, fin, okB, leave, ret), Init.lean (enter+init -> Head 0), Turn, Loop, Equal.

## Milestone 4: Position.lean (seg_depth 172->191, seg_posC 191->206/244), Container.lean (seg_contA 206->481/215,
  seg_contB 215->350), Leaf.lean (seg_posD 244->488/253, seg_kind 253->265/295/313, seg_packed 265|295->350,
  seg_elemC 339->350, seg_elemA 313->339, eSize) all BUILT. Com.set helper in Position.lean.
- Literal trick: `show ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 1 by decide`; `show (4 : Val) = nv 4 from rfl`.
- Next: List.lean (350 dispatch, lstD 368, depA 383, depB 393, nxt 430), Exit.lean, Init.lean, Turn, Loop, Equal.

## Milestone 5: List.lean BUILT: seg_lst (350->368/383, lsN), seg_lstD (368->383), seg_depA (383->430/393),
  seg_depB (393->430, r8 = (idx<<<(d%64))%2^64 ||| leaf, flag or (idx>>>(64-d) != 0)), one_stepF (keeps flags),
  isL, arithmetic setcc_val/subD/movRRd_val/shl_nv/or_nv/or_nz.
- Next: seg_nxt (430 -> 74 with Com (k+1)), Exit.lean, Init.lean, Turn.lean (compose per asmStep branch), Loop, Equal.

## Milestone 6: Exit.lean BUILT: seg_nxt (430->74, Com (k+1)), seg_err (460..488 -> 500, rax=code), seg_e86 (495->500),
  seg_fin (441 -> 495 if over else 449), seg_ok (449->500, writes gindex, rax 0), seg_tail (LEAVE at 500 -> w at 514,
  ret step equation, callee-saved restored, leaveAcc), all without sorry.
- Next: Init.lean (enter + init -> Head 0), Turn.lean, Loop.lean, Equal.lean, Witness.

## Milestone 7: Init.lean BUILT: seg_enter (e.cpu -> T at 14, enterAcc R, 7), seg_init (T -> Head 0 (st0 D), initAcc, 15).
- Coordinator note (depth-64 shl mask) already handled by Walk.lean asmStep/Sim/asmWalk_eq.
- Next: Turn.lean (compose segments per asmStep branch with explicit turnAcc/turnLen), Loop.lean (induction over
  steps against asmRun), Equal.lean (Exec uniqueness via finished_unique, Guarantees, Returned), publicTrace, Witness.

## Milestone 8: Tail.lean (seg_tailLoop: 350 -> Head (k+1) with splice, tailAcc/tailLen) and Pos.lean (seg_position:
  172 -> LeafOut (350 data or 500 refusal), posAcc/posLen, isPacked) BUILT, no sorry.
- TRAP: `set` abbreviations do not reach goals created later (LeafOut unfold): rewrite with
  `show nodeRec (dOf m a) st.node = n from hn.symm`. Defs with `let` bodies: `dsimp only [def]` before `rw [if_pos ..]`.
- TRAP: simpa over defs with case splits on unknown kinds times out; prove `posAcc .. = explicit` first.
- Next: Turn.lean: Head k st -> per asmStep outcome; then Loop, Equal.

## Milestone 9: Valid.lean (node_facts from AllValid) and Turn.lean BUILT: `turn` : Head k st s, WalkOk, k < cnt ->
  ∃ tr t, Piece s t tr (turnAcc (sp e) (stepsBase+8k) D st step last) (turnLen D st step last) ∧
  TurnOut e m a k (asmStep D st step last) t, with step = stepAt m a k, last = decide (k+1 = cnt).
  TurnOut: next -> Head (k+1) ∧ WalkOk; stop -> 441 state; fail c -> 500 state with rax = c.
- TRAP: `exact` on a goal whose WalkOk part has `(splice ..).1 < 2^64` timed out; use `dsimp only; exact`.
- Next: Loop.lean (induction on cnt - k, with asmRun over (range cnt).map stepAt drop k), Final/Equal.

## Milestone 10: Loop.lean BUILT: `loop` (rest k st s) Head/WalkOk/k<=cnt/rest = drop k steps ->
  Piece (walkAcc (sp e) (stepsBase) D k st rest) (walkLen D st rest) ∧ LoopOut (asmRun D st rest) t.
- Remaining plan: Final.lean (exit 441/500 -> 500 state, seg_tail, ret; whole Run, closes, access list, length),
  pure lemmas: WalkOk preserved by asmStep next; reads Safe for walkAcc; Equal (Guarantees via result_iff_walk +
  asmWalk_eq), returned; publicTrace needs congruence of walkAcc across memories agreeing on readable bytes;
  Witness needs a concrete DescriptorValid memory (one uint64 node).
- stepBound plan: 40 + 70 * pathCount (turnLen <= 67).

## Milestone 11: Final.lean (seg_exit) and Whole.lean (`whole`: Run e.cpu trace f, closes, access list = allAcc,
  length = allLen, depth <= 96, no calls, status, unchanged data, u64 result, Returned) BUILT, no sorry.
- TRAP: Whole needs `attribute [local irreducible] asmRun asmStep walkAcc ...` (else unifier evaluates the walk) and
  `set_option linter.constructorNameAsVariable false in`.
- Remaining for equal: reads/writes guarantees (classify allAcc bytes: need pure walk invariant: WalkOk preserved
  by asmStep next, k < cnt), steps bound (walkLen <= 2 + 67*len), then Equal.lean. Then publicTrace, Witness.

## Milestone 12: Bounds.lean BUILT: step_ok (WalkOk kept by asmStep .next, needs step < 2^64, AllValid).
- TODO Equal.lean: (1) walkLen <= 2 + 67*len (turnLen <= 67) -> stepBound m a := 40 + 67 * pathCount m a.path;
  (2) every write in allAcc is stack (enter/init/walk P+8,P+16) or Within gindex 8 (exitAcc);
  (3) every read is stack or readable (descriptor via node_in/field_in, path header, steps k<cnt) - induction on
  walkAcc with step_ok; (4) result via GindexWalk.result_iff_walk + asmWalk_eq (chunks_lt) + whole facts
  (status, u64 result); (5) exec uniqueness via finished_unique; stack via stackUse_le; calls via calls_none.
- Not started: publicTrace (needs walkAcc/walkLen congruence for memories equal on readable bytes), Witness.

## STATE AT END OF RUN 1 (context exhausted)
- All 21 files build with lake, no sorry. Axioms of whole/step_ok: propext, Classical.choice, Quot.sound.
- Module chain: Steps, Code, Walk, Arith, Entry, Piece, Head, Length, Position, Container, Leaf, List, Exit, Init,
  Tail, Pos, Valid, Turn, Loop, Final, Whole, Bounds (import Bounds gets everything).
- `equal`, `publicTrace`, Witness NOT written. Next agent: write Equal.lean per the TODO in milestone 12.

## RUN 2
- Equal.lean CHECKS (lean.sh, axioms propext/Classical.choice/Quot.sound): stepBound = 40 + 67 * pathCount,
  turnLen_le (67), walkLen_le, allLen_le, Safe (stack or writable/readable per access), Setup.safe_all,
  Setup.result_of (needs `attribute [local irreducible] asmRun in`), setup_of, `equal`.
- Next: Public.lean (DAgree congruence of walkAcc/walkLen/asmRun), Witness.lean, Axioms.lean.
- Equal.lean BUILT by lake. Public.lean CHECKS (lean.sh): DAgree (header + node/field records), DAgree.walk
  (walkAcc/walkLen/asmRun equal), Setup.dagree/stepsOf_agree/allAcc_agree/allLen_agree, `publicTrace`.
  TRAP: `rfl` inside `first` after split_ifs times out on nodeRec terms; use `with_reducible rfl`.
- Witness.lean written (Boolean-node descriptor like ARM64 Example, m = data below 0x400000 else mem).
- DONE: Witness.lean and Axioms.lean; `lake build SszProofs.X86_64.ssz_get_generalized_index.Axioms` succeeds.
  equal, publicTrace, Witness.nonvacuous, whole: propext, Classical.choice, Quot.sound; asmWalk_eq: propext, Quot.sound.
  Left for coordinator: CheckX86_64.lean lines and scope.json entry (files outside the folder are read-only).
