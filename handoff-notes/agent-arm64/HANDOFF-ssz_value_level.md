# ssz_value_level / ssz_child_level ARM64 handoff

Folder: lean/Proofs/SszProofs/ARM64/ssz_value_level/ (and ssz_child_level/). Scratch: agent-arm64/vl/ (b.sh <Folder.Module>, dump.out = decoded words 4832..5528).

## Facts
- value_level: offset 4832, 404 bytes, leaf, no stack. RET at 5232. child_level: 5248, ENTER 32 (frame 128), BL 5496 -> 4832 (local, not a relocation), LEAVE 5500.., RET 5528.
- NODE macro = ldr x16,[ctx]; mov x17,#72; madd xd, x13, x17, x16 (nodes + elem*72).

## CONTRACT FINDING (value_level, and so child_level)
`HoldsLevel` needs every field < 2^64, but the walk's part start `b + offset` (Nat) can be exactly 2^64:
nested slot of a List[uint64,N] at p = 2^64-24, size header 24, PartRef offset 24 count 0. readVar allows off = size,
readPart with cap 0, cnt 0 succeeds; SlotFits: p + 24 <= 2^64. Walk: vlPacked a := 2^64 (also fixed/variable b for
other element types; PLACE form: s.b + offset with partUsed 0, Fits allows = 2^64). Asm writes 0. So `equal` is false as written.
Plan: prove everything with an explicit extra hypothesis on the walk level (a, b < 2^64); report.

## Built
- Exec (subs imm, csel CC, madd, lsr imm, add lsl), Code (i<offset> per word, plain_at), Step (generic Ctx s F W, step_* lemmas, walk_ret).
- Lv (fld, LvHolds, lv_store, RdOk, step_ld, step_st), Ends (frz incl x0, frzR, VC, VOut, b90 b50 b40 b32 b35 with trNN/GNN),
  Mid (b30 Ok30, b23 Ok23, EA), Part (b20 Ok20, Gl), Top (values vP vB vForm vKind vLen vSsz vCh, vDep, Gp, trV/trOf, GV, Ok, pro),
  Run (vrun: Walk s f (trOf base s) ∧ VOut s f (GV s)). ALL BUILT, no sorry. (milestone 1, machine run done)
## Next: Bridge (contract values -> machine values), Agree (GV = ofNat walk fields), Ok from entry, Footprint, Equal(_of), Public, Example.
## Milestone 2 (value_level DONE modulo contract fix): Agree, Facts, Entry, OkOf, Result (agreeV), Footprint (Good, trOf_good, trOf_len<=60),
  OkR, Equal (equal_of with extra hyp LevelFits64 := ∀ k<10, lvN (W m a) k < 2^64), Public (public_trace, unconditional), Axioms.lean.
  Axioms clean. Coordinator: SlotFits being made strict + a lemma "every Level field < 2^64" -> then equal := equal_of + that lemma.
  Example NOT done: value_level entry needs Context -> ZeroTable (65 SHA-256 zero roots in memory) — no witness exists anywhere.
## Next: child_level.
## Milestone 3
- Footprint.Good now has field `pc` (every event at base + o, o < 10416); built OK.
- Facts.slot_cases adapted to strict SlotFits (hfits.1 in nested branch). NOT rebuilt: Reference/MerkleWalkBounds2 is broken
  mid-change by the reference agent (2026-12-03 evening). Rebuild ssz_value_level.Axioms once Reference builds.
- ssz_child_level/LocalCall.lean (Walk.head_pc, walk_seg) and CallValue.lean (call_value: BL + vrun as a caller Seg) BUILT.
- SHARED DEFECT: Contract.Admissible.retOutside makes every local call inadmissible (return address base+o+4 is in the
  image), so ssz_value_level.equal can never be instantiated at a local call site. call_value uses vrun instead.
## child_level plan (not started beyond the call):
- Code facts exist (Code.lean i5248..i5528). ENTER 32 = EnterCode 5248 128, LEAVE = LeaveCode 5504 128, mov x0 #0 at 5500.
- Ctx relative to s0 = enterState s 128, F = {18} (+ track x19..x22 by RegOut), W = child 80 bytes ∪ level+64..80 ∪ [sp+96,sp+120).
- Need step_str with base .sp (exec_str_off with checkRegSPAligned .sp), Ctx.trans to resume after call_value (callee VOut.ctx).
- Loop 5368..5388: invariant x10 = i, x11 = v, x21 = idx; exit when idx <= i (b.cs).
- Bridge: childLevelWalk, ChildMain.child_slot / child_apart / childLevel_slot / ChildShape.child_isNodeAddr, child_nowrap.
