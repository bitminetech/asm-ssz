# Handoff: decode call-site edges (asm-ssz reference layer)
Build: scratchpad/cd/b.sh <ShortModule> (log scratchpad/cd/last.log).

## DONE (built, no sorry)
- CallSiteDecodeRel (ns CallSite.DecodeRel): FieldsAt, PartAt, varTable, nestedStop/Step, elemStart, nestedStart,
  inductive DecCall (vec 20, contPart 30, fixedField 41, varField 49, elemFixed 52, elemNested 67; loop index k,
  prefix accepted `hpre`), hit oracle, step_hit, extract (any P with a step congruence holds of every child),
  call_ok (CallOk), call_mok (MOk), call_acc (AccOk).
- CallSiteDecodeRef (ns CallSite.DecodeRef): walk_same, ref_walk, ref_region, needW_le, after_unique.
- CallSiteDecodeFacts: part_seq, call_levels, call_var.
- CallSiteDecodeChild (ns CallSite.DecodeChild): childArgs, ChildSetup, child_nums, child_entry_core.
- CallSiteDecodeResult: child_nodeOf, child_reference, child_result (b), child_readable (c).
- CallSiteDecodeMeasure: childFuel, valueFuel_eq, TopCall, top_callOk, top_mok, measure_call (decode->decode measure: a,b,c).
- CallSiteDecodeWrite: childRoom, addr_toNat, parent_region, child_inPlace, child_vr.
- CallSiteDecodeWrite2: write_call (decode->decode write: ∃ v N, AccOk ∧ a ∧ b ∧ c, room = childRoom).
- CallSiteDecodeTop (ns CallSite.DecodeTop): deSlot, deState, Verdict (@[irreducible]; b of top), topArgs, TopSetup,
  top_nums, walk_next_irrel, top_walk_eq, top_callOk', top_entry_core, top_reference, top_result, top_readable,
  deSlot_fixed/var, top_measure (deserialize_size and deserialize measure pass: a,b,c).
- Trap: a lemma whose conclusion is `match decWalk … (deSlot (descriptorAt m d) v) …` makes every application whnf
  the walk (timeout). Wrap such conclusions in an irreducible def (Verdict).
- CallSiteDecodeTop2: topRoom, top_nodeOf, top_*_nat (plain-descriptor facts), top_vr, top_write (write pass).
- CallSiteDecodeBounds: dvFrame, l2Frame, extra, frames, decStack, decRank, frames_self/down, levels_pos, cont_levels,
  call_frames, stack_call, dv_stack, dv_stack_gap, top_stack, top_stack_exact.
- AxiomsCallSiteDecode: 36 prints, all within propext/Classical.choice/Quot.sound (scratchpad/axioms-callsite-decode.txt).
- Trap 2: `exact lemma` whose `if (deSlot (descriptorAt m d) v).form …` matches the goal still timed out; generalize
  the slot (`generalize deSlot … = S at …`) or prove facts on a plain D after `generalize nodeRec D D.root = n`.
## OPEN
- Step bounds (need ISA step constants). Composition of the two DE_TOP results into the L2 results is the ISA side
  (deTopWalk runs the walk of Verdict; deSlot_fixed/var; deserializeSize_link', deserialize_link).
## Findings
- Stack: decode_value frame 192/176/192 (ENTER 96/112/96), L2 160/128/160. Root call <= 22 frames: L2 + 22 frames =
  4384/4000/4384 = deserializeStack exactly. Direct decode_value call on a place-form variable container with 12 levels
  needs 23 frames: 4416 > 4384 (arm64, riscv64), 4048 > 4000 (x86-64): contract stackBound too small for that entry.
- Step bounds not defined (needs ISA step constants).
## Follow-up 2026-12-04 (coordinator): decode_value stackBound
- ssz_decode_value.spec.stackBound := decodeStack isa (24 × 176 = 4224 x86-64, 24 × 192 = 4608 arm64/riscv64); CHANGES row.
- CallSiteDecodeBounds: dv_stack (no exception), decodeStack_eq, dv_stack_spec; dv_stack_gap deleted. AxiomsCallSiteDecode builds.
- AxiomsDecodeEntry / AxiomsFrame fail in SubtreeContract.lean:190 and FrameContractRoot.lean:87,121 (Merkle contracts
  being changed by another agent; not touched here, not related to decode_value).
