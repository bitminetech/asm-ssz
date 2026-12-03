# ssz_value_level / ssz_child_level RISC-V proof handoff

Build: scratchpad/agent-riscv64/bvl.sh <Module after SszProofs.RISCV64.> (log /tmp/claude-501/vl_build.log).
First build of the day waited ~25+ min on SszModels.RISCV64.Decode.DecodeValue (image regenerated).

## Files (ssz_value_level/), none built yet at time of writing
- Core.lean (VL namespace): St/Run framework with stores W (mem = writes c0.mem W), Tr parameter,
  instruction lemmas load/store/storeZ/liR/addiR/addR/mvR/srliR/slliR/mulR/brT/brF/jumpR/retDone.
- Facts.lean: args, bound 0, Adm, Q (=Footprint.Ok), Pub (public values fixing the path), pubOf, usesElem,
  eAddr, asmLevel (Level as RISC-V computes it, mod 2^64), ReadSafe, Safe (load side conditions), Good.
- Prog.lean: Tr, regsOf, RunB (∃ A n, n ≤ c ∧ ∀ e m, Good → Run ∧ ∀ x∈A, Q) - accesses depend only on
  (base,a,P), so public_trace follows from pubOf m₁ a = pubOf m₂ a. wk tactic, InLevel, ldOk, stOk.
- Pro.lean (RQ, q1/q2, pro1, loop), Ends.lean (fields, packed, elems35/32/B), Mid.lean (pro2, pro3, nest9,
  nestP, place0/9/B/V), Fin.lean (close: whole run to Done + Out; lastW, read_lastW, holds_of),
  Part.lean (pre20, part9/4/6/8/O, node23), Paths.lean (pro, Res, from30), Back.lean (readback).
## Plan remaining
- Res producers (fields/packed/30/part) and 6 top paths; master `run : Res base a P` for all P.
- Ref: Safe from entry; asmLevel = valueLevelWalk under entry + RAM + PartBelow.
- Main: equal, public_trace.
## Findings
- COUNTEREXAMPLE to ssz_value_level contract `equal`: SSZ_FORM_PLACE slot of a variable-size type
  (e.g. ByteList) with count 0 and s.b + partOffset = 2^64 (s.b = 0x80000000, offset = 2^64-0x80000000):
  SlotValid holds (readPart cap 0 ok; SlotFits gives only a + 0 ≤ 2^64), but valueLevel puts a := 2^64,
  so HoldsLevel (needs < 2^64) is unsatisfiable; asm stores 0. Same for empty List/Vector parts (b := 2^64).
  Proving `equal` under extra hypothesis `s.b + partOffset < 2^64` for that case. Fix: SlotFits strict.
## Status 1
- BUILT: Core Facts Prog Pro Ends Mid Fin Part Paths Back Leaves. Leaves.res : Res base a P for every P
  (machine run from Good to Done, accesses fixed by (base,a,P), level = asmLevel m a P).
- Scratch.lean in ssz_value_level: delete before finishing.
- Traps: named ?A holes are synthetic opaque (use term-mode RunB.ofQ (fun e m g => by ...)); give `have` a type
  when instruction lemmas need R; whnf timeouts came from a wrong ReadSafe component and from subst on pubOf;
  pubOf is @[irreducible] (use unfold pubOf); rfl/decide on BitVec ofN facts can time out: use tk_eq' + simp.
- Remaining: Safe from entry (Safe.lean), asmLevel = valueLevelWalk (Ref.lean), Main (equal + public_trace).
## Status 2 (value_level DONE modulo contract defect)
- BUILT also: Safe Kinds Entry Ram Ref AsmEq Main. Main.lean: stepBound (320), machine, run, equal_of
  (= Spec.Equal statement with extra entry hypothesis PartBelow m a), public_trace (no extra hypothesis).
  #print axioms equal_of / public_trace / asm_eq: [propext, Classical.choice, Quot.sound].
- `equal` itself NOT provable: counterexample (see Findings). PartBelow (Ref.lean) is the missing condition.
- Scratch.lean = axiom audit file; delete before finishing.
## child_level plan
- LocalCall.lean: call of value_level from a caller at depth d: runCall depth shift lemma (Done at depth 0
  => Seg at depth d+1 -> d) + callee equal_of gives memory/regs after.
- Child slot PartBelow: fields mode slot b = L.b, offset <= container size (partCapacities) => below 2^64.
## Status 3 (end of run)
- Scratch.lean removed. ssz_child_level/LocalCall.lean BUILT: runWith_shift, Seg.callee (Done of callee at
  depth 0 -> caller Seg depth d+1 -> d; caller supplies Auth of callee's final memory). Axioms standard.
- child_level NOT started beyond LocalCall. Open problems for it:
  1. Callee Admissible at the call needs a Sail state agreeing with the CPU at the call (board/view):
     build it from SailRun.step_sail along the caller prefix, or prove a value_level `run` variant without
     board/view (Main.run only uses memory/regs/perms/placed/raEven of Adm).
  2. Callee needs PartBelow for the child slot (equal_of); for fixed/variable/fields children the part
     address is bounded by the parent value (partCapacities offsets <= size) -- to prove.
  3. Auth for callee final memory (writes of permitted stores) for Seg.callee.
  4. ENTER 32 (FrameMacros.enter F=128), three modes, walk scan loop invariant vs walkScan, LEAVE.
