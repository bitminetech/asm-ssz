# Local call / general machine handoff (RISC-V)

Build: scratchpad/agent-riscv64/bl.sh <Module after SszProofs.RISCV64.> (log bl.log in same folder).

## Milestone 1 DONE (all build, axioms propext/Classical.choice/Quot.sound)
- MachineL.lean: Admissible (= Machine.Admissible without raOutside; raEven kept), Exec/Returned/SamePublic
  (abbrevs of Machine's; Exec already ends at the depth-0 return), machine r args bound readable writable,
  machine0 (old), Admissible.ofMachine, exec_of_runCall, exec_unique, EqualAt, equal_iff,
  equal_of_induction (strong induction on a measure), equal_restrict, publicTrace_restrict.
- LocalCallL.lean: Auth.trans, step_mem, runCall_mem/runCall_auth/runCall_placed (open problem 2),
  runWith_exact, placed_of, sailOf/sailAt (open problem 1: scalar board regs + caller Sail RAM map
  remapped to the CPU bytes), byte_cases, `call` (the local call lemma; takes EqualAt, so recursion works).
- ssz_hash_pair: Facts.Adm now MachineL.Admissible; machine := MachineL.machine ...; equal/public_trace
  against the general machine; equal_machine0/public_trace_machine0 (old machine) by restriction;
  Example.adm0 wraps Board.admissible with ofMachine (nonvacuous now for the general machine).
- ssz_value_level: Adm general; machine general; strict SlotFits adapted (Entry sfit.1, AsmEq takes
  PartBelow from LevelBounds.value_level_partBelow); `equal` (no extra hypothesis) and public_trace build.
- ssz_child_level/ScratchAx.lean = axiom audit scratch: delete before finishing.

## Not transferred
- ssz_verify_merkle_proof: internals take Machine.Admissible (its Facts.Adm); none use raOutside.
  Owner change: Facts.lean Adm -> MachineL.Admissible, Main exec_of_runCall -> MachineL.exec_of_runCall,
  machine -> MachineL.machine. Not done (folder not mine).

## Next: ssz_child_level (task 3)

## Milestone 2: ssz_child_level BLOCKED (end of run)
- ScratchAx.lean deleted.
- Blocker: the callee entry at the call memory mc. mc = entry memory m plus the 128-byte frame
  (child slot at sp) and, in VARIABLE mode, the walk fields. ValueLevel.entry mc b and
  valueLevel (D mc b) mc ... = (childLevel (D m a) m L idx).1 need frame lemmas for the reference
  readers (DescriptorValid, CtxFor, IsNodeAddr, SlotValid, slotSpan, valueLevel). None exist;
  Descriptor holds its memory (descriptorAt mc d ≠ descriptorAt m d; only node?/field? read D.mem).
  ssz_child_level/Frame.lean states the exact need as `CalleeFrame` (a def, not assumed). The
  ChildMain.child_slot / ChildShape.child_isNodeAddr / LevelBelow.child_level_below lemmas give the
  rest at memory m.
- Machine side of child_level not started: ENTER 32 (F=128), three modes, walkScan loop,
  NODE macro, LocalCallL.call at 0x112c (jal to value_level), LEAVE.
