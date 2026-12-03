# ssz_child_level RISC-V handoff (run 2026-12-03 evening)

Build: scratchpad/agent-riscv64/bl.sh <Module after SszProofs.RISCV64.> (log bl.log). One build at a time.

## Task 1 DONE
- verify_merkle_proof: Facts.Adm = MachineL.Admissible; Main.machine = MachineL.machine; exec_of_runCall from MachineL;
  equal_machine0/public_trace_machine0 added. Builds.
- get_generalized_index: Entry.Adm/machine general; Equal uses MachineL.exec_of_runCall; Main has *_machine0;
  Example.adm0 wraps Board.admissible with Admissible.ofMachine. Example builds.

## ssz_child_level files (ssz_child_level/)
- Facts.lean: args, bound 128, Adm, Q, Tr, regsOf/wk, Away, Facts (entry in Nat form).
- Pub.lean: walkList/walkEnd, Pub, vpOf (callee pubOf from entry memory), pubOf (irreducible), ReadOk, Safe, Good,
  RunG (blocks with public accesses), ldOk, InFrame, away_frame.
- Pre.lean: RQ/q1/q2, pubv, rd_level, rd_index, enterRun, pre (0x1070 -> 0x1098).
- Modes.lean: pub_fixed, pub_fields, slotW, stSlot, walkW, Wmid, fixed, fields (-> 0x1126), tk_ne, tk_geu, shl5, mulv.
- Walk.lean: pub_var, viewL, loopAcc, loop (induction), varHead, varLoop, varTail, variable.
- ToCall.lean: join (moves), toCall (0x1070 -> jal 0x112c).
- Fin.lean: fin (li a0 + LEAVE -> Done).
## Next
- Ref.lean: Safe from entry; slot/node = childSlot; vp transport; CalleeFrame use.
- Call.lean / Main.lean.
- Coordinator: zero table witness landed (Reference/ZeroTableBytes.lean, Proofs/Reference/ZeroTable.lean: zeroTable_of_bytes, withTable, zeroTable_withTable); use for non-vacuity of value_level and child_level after equal; build CtxFor in example on Board.lean.

## Status (later)
- BUILT, no sorry: Facts Pub Pre Modes Walk ToCall Fin Ref.
  pubOf split into irreducible parts (lvOf idxOf i0Of v0Of vsOf endOf elemOf fldsOf nodesOf frOf moOf fnodeOf nodeOf
  sp0Of sbOf sformOf); lvOf_eq, idxOf_eq.
- Ref.lean: slot_ref (node/slot words = childSlot, < 2^64, childLevel.2), safe_of (Safe from entry), rd_walk, rd_field.
- CalleeFrame is PROVED by the reference agent: Ssz.Proofs.Reference.Frame.calleeFrame (FrameContractLevel.lean).
- Traps: RunG.ofQ must be `exact RunG.ofQ (fun e m g => by ...)` (term mode), never refine ?_ (A unassignable).
  Branch `taken` args: give term lemmas tk_ne_t/tk_ne_f/tk_geu_t/tk_geu_f, not `by rw`. Long chains (>15) hit
  maxRecDepth: split with RQ.weaken (R2 := view). Count parens: n elements need n-1 chain parens + weaken's.
  views: never list a register twice (wk checks all entries). `variable` is a keyword.
## Next
- Call.lean: whole run (toCall + LocalCallL.call + fin), callee Admissible, vp transport (pubOf mc b = P.vp),
  callee accesses Q from value_level `res` + calleeFrame part 3; calleeName lemma.
- Main.lean: equal, public_trace.
- BUILT (no sorry): CallMem (Chg, mcOf, mc_out, chg_apart), CallRef (slAt, calleeB, slot_words, slot_child,
  callee_frame via Frame.calleeFrame), VP (VpShared, vp_shared, vpOf_congr, vp_eq), Call (callee_name, known0,
  jal facts, argRegs4, callee_adm), Whole (Ends, finQ, frame_slot, calleeQ, whole).
- Traps: kernel deep recursion from `rfl` on list getElem/slAt: use generic lemma (argRegs4); give `stJ.known r v rfl`
  explicit v. `img` macro clashes with value_level's img (0x1100) once value_level.Main is imported.
- Next: Main.lean (stepBound, machine, equal, public_trace), then Axioms/Check/scope/docs.
## DONE (child_level)
- Main.lean: stepBound = 400 + 5*index value, machine (MachineL), walk_words, good_of, equal, walk_congr, pub_agree,
  public_trace, equal_machine0, public_trace_machine0. Axioms of equal/public_trace: [propext, Classical.choice, Quot.sound].
- Frame.lean: calleeFrame_holds : CalleeFrame (from Ssz.Proofs.Reference.Frame.calleeFrame).
- Next: Axioms.lean, CheckRISCV64.lean, scope.json, docs/models/riscv64.md; non-vacuity example not done.
## Registered (end of run)
- Axioms.lean and CheckRISCV64.lean import ssz_child_level.Main and .Frame; print child equal/public_trace/equal_machine0,
  calleeFrame_holds, verify/gindex equal_machine0. `lake build CheckRISCV64` and `SszProofs.RISCV64.Axioms` pass;
  only propext/Classical.choice/Quot.sound. scope.json: machine = MachineL (raEven only), child_level proved.
  docs/models/riscv64.md: general machine, local call, value_level, child_level, gindex, verify bullets.
- NOT done: non-vacuity example for value_level/child_level (coordinator: use ZeroTable.lean witness + Board.lean;
  needs a concrete valid descriptor, Ctx, and a Level written by valueLevel).
