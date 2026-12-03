# Handoff: Ssz.X86_64.ssz_value_level.equal / ssz_child_level.equal (x86-64)

Folder: lean/Proofs/SszProofs/X86_64/ssz_value_level/ (child_level: ssz_child_level/, not started).
Build: scratch vl/b.sh <Module> (lake build, errors only). Quick check: ./lean.sh <abs path> (needs deps built).

## Findings (report to coordinator; do not weaken contracts)
- C1 BitList wrap: `lea 7(%r10),%rax; shr $3` wraps when the part count >= 2^64-7. A BitList node with
  length (limit) 2^64-1 is allowed by DescriptorValid (builder gives finish 0 16 8 (ceilDiv len 256)); a part with
  cnt = 2^64-1 (paddingClear on bit 7 of last byte, 2^61 data bytes, Fits) is a valid slot. x86 writes b = 0,
  reference b = 2^61. MerkleWalkBounds2 header already notes "count + 7 not bounded by the entry".
- C2 part address 2^64: SlotFits gives Fits a used = a + used <= 2^64, so a = s.b + partOffset = 2^64 is allowed when
  used = 0 (empty ByteList/BitList/List part, cnt 0; e.g. s.b = offset = 2^63, both %8 = 0). Reference level.a (packed)
  or level.b (fixed/variable elements) = 2^64; HoldsU64 needs v < 2^64, so `result` is false for every run. Same in
  nested form: v + off with off = size, v + size = 2^64, cnt 0.
- So spec.Equal is not provable as written; plan: prove `equal_of_noWrap` with an explicit hypothesis, report.
- child_level: the call edge needs the value_level entry at the memory of the call (walk fields + stack changed).
  No frame (memory congruence) lemmas exist for descriptorAt/slotValue/valueLevel (Descriptor carries `mem`).

## Built so far
- Code.lean: per-instruction listed theorems l<offset>, pcAt, one_run, pc_jump/next/canonical.
- Steps.lean: subRI, addRM, cmpMI, shrRI step lemmas; accessOf addRM/cmpMI/imulr/shift; flag lemmas
  (e_sub, ne_sub, be_sub, a_sub, e_logic, logic_zf), imul_eq, imul2_facts, imul3_facts.
- Fin.lean: Fin (tail to ret), Fin.cons/ret/jmp/taken/fall, Abs (abstract step), Fin.abs, Seg (segment) with
  trans/congr/fin/abs/jmp/taken/fall, set_saved, keep_saved.
- Tail.lean: Ok, at90, at50 (M50/A50), at40 (M40/A40, read v), at32 (M32a/M32/A32), at35 (M35/A35).
- Mid.lean: To structure, at30_head/var/fixed/packed.
## Method
- obtain ⟨s1, a1⟩ : ∃ t, Abs i s t R M := ⟨_, Abs.of (step_lemma ..) rfl rfl rfl live⟩; Ok via ok.store/ok.next;
  rips via `rw [a.rip, pc, pc_next]; rfl`; chain Fin.abs backward or Seg.abs/trans forward.
- simp normalizes `x + 0`; use rw for hypotheses that mention `+ 0`.
- Do not name a variable `to` (keyword).

## Milestone 2 (all run blocks built)
- Mid.lean: To kit (To.load/store/storeI/reg/regF/flag/taken/fall/jmp/cmpImm/test), at30_head/var/fixed/packed.
- Blocks.lean: elemAddr, at23, at22_list/other, at21_bits/other, R20/at20, at160_cont/bytes/other.
- Head.lean: RP/AP/chunksV/pro_head/pro_zero/depthV/pro_bsr, WP/A1/at1_head/place/cont/part, at10_head/part/cont/flat/vec.
- Entry.lean: args, machine, Setup, Keep, regs, stack_iff, tx, ok, start, keep_store/load/ret, readable_not_level.
- Level.lean: rs_off, holds_read, Pre (+congr), pre_prologue, pre_length, pre_store, holds_level, level50/40/32/35.
- Values.lean: var_vf24 (copy), Setup.valid/ctxFor/slotValid/allValid/layout/nodeAddr_fit/readable_node/slot/ctx,
  node_index, node_some, node_eq, load/load_node/load_slot/load_ctx.
- Out30.lean: nv, wr, rd8, tr50/40/32/35/30, keep_M50/35/32a/40, can, run30 (DONE, all 3 cases).
- Next: run50/run40 wrappers, run23, part dispatch (trPart), run10/run1/prologue, top lemma, Safe, Equal.
- Traps: pass explicit values to block lemmas (rw closes goals with metavariables); `nv` abbrev hides from rw
  (use exact (BitVec.ofNat_mul _ _).symm); avoid simp on descriptor terms (whnf timeouts), use rw [if_pos].

## Milestone 3 (2026-12-03 late)
- Coordinator confirmed C2; a reference agent is making SlotFits strict (+ lemma: every Level field of the walk
  < 2^64). C1 (BitList count + 7) is NOT covered by a strict SlotFits ((cnt+7)/8 < 2^64 does not bound cnt+7): report.
- Out30 (run30), Out20 (run50, run40, trPart, vlPart_kind, elem_facts, elemAddr_eq, runPart), Slot (slot_nested,
  slot_place_part), Top (trAP, trA1, C, pro, At1, W1 (def), keep_W1, pre_W1, load_at, load_atN),
  Paths (trTail, trTop, NoWrap, PackedFits, walk_eq, nv_add_mod, top_nested DONE, top_place written).
  Level conclusions are conditional: runX gives Fin + Keep unconditionally, HoldsLevel under bounds.
- Build blocked at the time: SszProofs.Reference.MerkleLinks failed (reference agent mid-change). Rebuild Paths.
- Next: Run.lean (runTop: pro Seg + top_nested/top_place), Safe.lean (accesses of trTop safe), PackedFits from
  entry (packed_cover + apart_bound via valueLevelWalk_eq), Equal.lean (equal_of_noWrap, publicTrace), Witness.

## Milestone 4: Ssz.X86_64.ssz_value_level.equal PROVED (no extra hypothesis)
- Files: Run, Safe, Equal (equal_of_noWrap, guarantees_but_result, packedFits needs maxHeartbeats 2000000),
  NoWrap (bitList_count, Setup.noWrap from strict SlotFits + BitLengthFits, `equal`), Axioms.lean.
- lake build SszProofs.X86_64.ssz_value_level.Axioms: equal, equal_of_noWrap -> [propext, Classical.choice, Quot.sound].
- Traps: `Address` under `open X86` is not Crypto.Baseline.Address -> whnf timeouts; omega treats abbrevs
  (P m a, K m a) and unfolded terms as different atoms; Within lv 96 vs levelSize defeq is slow.
- Next: publicTrace (trTop congruence over readable bytes), Witness, then ssz_child_level (wait for
  Reference/Frame*.lean; local call lemma shape: RISCV64/MachineL.lean EqualAt/equal_of_induction, LocalCallL.lean).

## Milestone 5 (end of run)
- publicTrace PROVED (Public.lean: tr30_congr, trTop_congr, Setup.trTop_agree, publicTrace).
- Axioms.lean audit: equal, publicTrace, equal_of_noWrap -> [propext, Classical.choice, Quot.sound].
- NOT done: Witness (non-vacuity) for value_level; all of ssz_child_level (wait for Reference/Frame*.lean;
  LocalCall shape: RISCV64/MachineL.lean EqualAt/equal_of_induction, LocalCallL.lean `call`, do not import).
- Reuse for child_level: value_level's `guarantees_but_result`, `Setup.final`, `equal` (callee result through
  finished_unique), the To/Seg kit pattern (copy, it is routine-specific via `vl`).
