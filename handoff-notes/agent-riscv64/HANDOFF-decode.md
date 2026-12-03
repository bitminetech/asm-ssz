# RISC-V ssz_decode_value handoff (run 1, 2026-12-04)

Build: scratchpad/agent-riscv64/dec.sh <Module after SszProofs.RISCV64.> (log dec.log). One build at a time.
Folder: lean/Proofs/SszProofs/RISCV64/ssz_decode_value/. No sorry anywhere.

## File map (all BUILT unless marked)
- Spec.lean: args, frameBytes 192, bound 4608 (= decodeStack .riscv64), machineB B, machine, AdmB, rank (= decRank),
  stepsFor r = 2^(72(r+1)), stepBound m a = stepsFor (rank m a), DecAt B m a (EqualAt at machineB B), DecBelow r,
  DecAll, **DecStep** (the one open piece), decAll_of_step, rank_fits, **equal_of_step : DecStep → spec.Equal .riscv64 stepBound machine**,
  rank_pos, frame_le, child_bound (r' < r → 192 r' ≤ B − 192), stepsFor_mono, stepsFor_split (own ≤ 2^71, k ≤ 2^64 children each ≤ stepsFor r → ≤ stepsFor (r+1)).
- Base.lean: Call (B m a e), sp0, sp1 (= reg 2 + -(ofN 192)), Good (ent adm hB hb ih), Q (Footprint.Ok), childFuel,
  stepInner (decStep without decFinish), decStep_eq (rfl), st0, walkOf (the walk of decodeValue_link_entry), inner
  (@[irreducible]), inner_eq, walkOf_eq (walkOf = decFinish slot (inner C)), cur, Frm (chg saved pos0 next0 p0 form0),
  Cur (pos next holds), keep (x2 sp1, x8, x27, x9 ctx, x19 cursor), view0 (at 0x542), viewOk, viewErr c, RunC (+trans le mono ofRun),
  **Body C k** (what the path lemmas prove: inner ok → RunC 0x542 → 0xc12 with Cur st; inner error c → RunC 0x542 → 0xc6e with a0 = c).
  Imports ssz_encode_value.Run (E.St, E.Run and the per-instruction lemmas: addi li add mv sub orR andi slli srli sll mul
  brT brF jump ld lbu sd sdZ sb). That file belongs to the encode agent: if it changes, adapt.
- Stk.lean: sub_frame, toNat_add_small, toNat_ofN_small, Good.spBig/spAl/frameB/sp1_toNat/frameStack/slotStack/slotAl/
  slotR/slotW/qSlot (frame slots sp1+k), Good.curFit/curAl0/curByte/curW/curAl/curR/curWr/qCur (cursor words).
- Tail.lean: near_eq, far, read8_away, read64_away, read8_restore, Good.slotTopStack, Good.notW_stack,
  Frm.curStore (Frm survives a store to a cursor word), Rst8, Rst (Frm + every cursor byte = entry byte), rst8, rst16,
  viewEnd c, upd_keep, **tail280 c : RunC C 0xc6e (viewErr C c) (Frm C) 0xc7a (viewEnd C c) (Rst C) 4**.
- Done.lean: span_ge (0xc94 ≤ imageSpan), **equalAt_of_done** (EqualAt part from Done + Q + steps + calls + result + rollback
  + Chg + ret), listed_leave, Good.canRTop, **leaveDone** (0xc7a → ret: pc = ra, sp, calleeSaved, a0, mem kept; 13 steps).

## Path map (image offsets; local = image − 0x500). Registers: s1 x9 ctx, s2 x18 node, s3 x19 cursor, s4 x20 p,
## s5 x21 b, s6 x22, s7 x23 scope, s8 x24, s9 x25, s10 x26, t0 x5, t1 x6, t2 x7, t3 x28, t4 x29, t5 x30, t6 x31, a5 x15, a6 x16, a7 x17.
- 0x500..0x518 ENTER 96 (FrameMacros.enter N=0x500 F=192). 0x518..0x542 setup: mv s1/s2/s3; ld pos,next; sd 32,40;
  ld p,b,form,scope; sd 48,56; ld s6 kind (0(s2)).
- 0x542 beqz t0 (form) → 0x55c (label 10). Else (form ≠ 0, walk `s.form ≠ formPlace`): 0x546..0x54c next := p + value_fixed
  (node+0x30), stored to cursor.next; 0x552 kind 9 (container) → 0x79c (40); else s5 := p, s4 := p+8, j 0x624 (30).
- 0x55c label 10: ssz_size (node+0x18) = 0 → 0x624 (30). container → 0x79c (40). vector (7) → 0x5dc (20).
  Leaf (walk decLeaf): 0x570 scope ≠ size → 0xc34 (201 SCOPE=2); 0x574..0x580 pos+size > end → 0xc38 (202 TRUNCATED=5);
  0x584 boolean (2): 0x58a lbu, > 1 → 0xc3c (203 NOT_A_BIT=0x10); 0x596 bitvector (5): length&7 ≠ 0 and last byte >> (length&7) ≠ 0
  → 0xc40 (204 PADDING_BITS=0xf); 0x5b4 label 15: pos := pos+size; COPY_IN 0x5b8..0x5d8 (write mode byte loop 0x5c6..0x5d8);
  0x5da j 0xc12 (288).
- 0x5dc label 20 (vector of fixed elements, walk decFixedEntries): scope ≠ size → 201; NODE s8 element (node+0x10, stride 0x48,
  ctx nodes 0(s1)); s9 length; s10 := p; loop 0x5f8: s9 = 0 → 288; DE_CHILD (s8, s10, s5, PLACE 0, scope elem ssz_size) jal at 0x612;
  0x616 a0 ≠ 0 → 0xc6e (280); s10 += mem_size (node+0x20); s9 −= 1; j 0x5f8.
- 0x624 label 30 (walk decPart): container (9): s8 := next; DE_CHILD (s2, s8, s8, NESTED 1, s7) jal 0x640; a0 ≠ 0 → 280;
  WRITE_PARTREF (s8, 1) at 0x64a..0x65a (write mode: sd s8−s5 at 0(s4), sd 1 at 8(s4)); j 288.
  0x660 label 31 ByteList (4): length < scope → 0xc44 (205 LIMIT=0x11); pos+scope > end → 202; pos += scope; s8 := next;
  WRITE_PARTREF (s8, s7); COPY_IN 0x69a..0x6ba; next := s8 + round8 s7 (0x6bc..0x6c6); j 288.
  0x6cc label 33 BitList (6): pos+scope > end → 202; scope = 0 → 0xc48 (206 EMPTY_ENCODING=0xc); last byte 0 → loop 34 at
  0x6f0..0x6fe: all zero → 0xc4c (207 NO_DELIMITER=0xd), else → 0xc50 (208 TRAILING_ZEROS=0xe); label 35 0x700: s6 := log2 last
  (loop 351 at 0x702..0x70c); 0x70e bits := s6 + 8(scope−1); length < bits → 205; pos := t3; s9 := (bits+7)>>3; s10 := next;
  WRITE_PARTREF (s10, s8); COPY_IN 0x744..0x764; 0x766 s6 ≠ 0 and write: clear bit s6 of byte s10+s9−1 (0x772..0x788);
  0x78c label 36 next := s10 + round8 s9; j 288. Else → 0x9b0 (50).
- 0x79c label 40 (container, walk decFields): s8 first field (ctx fields 8(s1) + 32·element), end of fields at sp+88, pos at sp+72,
  0 at sp+80, s10 := s8. Pass 1 loop 0x7c0 (label 41): s10 ≥ end → 0x82c (44); flags (field+0x18) & 1: variable: first var field
  to sp+80 (0x7d2..0x7d8), pos+4 > end → 202, pos += 4 (label 45 0x7da), j 0x826; fixed (label 42 0x7f0): t1 := s4 + mem_offset
  (field+8), NODE s6 field node (field+0), s9 := ssz_size, DE_CHILD (s6, t1, s4, PLACE, s9) jal 0x81e, a0 ≠ 0 → 280;
  0x826 label 43 s10 += 32, j 0x7c0.
  Label 44 0x82c: t3 := pos − start; no var field: scope ≠ t3 → 201, else 288. Label 46 0x842: LOAD32 first var field offset
  (start + ssz_offset (field+0x10)), ≠ t3 → 0xc5c (211 FIRST_OFFSET=7).
  Label 47 0x870 (spans, walk checkSpans): NEXT_END 0x870..0x8ba (93 at 0x876, 94 at 0x88c, 95 at 0x8b8; t0 next var field or 0,
  t1 its offset or scope), LOAD32 start of s10 0x8bc..0x8e2; t1 < start: t0 = 0 → 0xc68 (214 OFFSET_PAST_SCOPE=9) else
  → 0xc6c (215 OFFSET_UNORDERED=8); label 48 0x8f0: t0 = 0 → 0x8f8 (49), else s10 := t0, j 0x870.
  Label 49 0x8f8 (bodies, walk decBodies): s10 := sp+80; loop 491 0x8fa: NEXT_END 0x8fa..0x944, sd t0 at sp+64, LOAD32 start,
  s9 := t1 − start, t1 := s4 + mem_offset, NODE s6, DE_CHILD (s6, t1, s4, PLACE, s9) jal 0x9a0, a0 ≠ 0 → 280; s10 := sp+64;
  s10 ≠ 0 → 0x8fa; j 288.
- 0x9b0 label 50 (vector/list in a part, walk decElems): NODE s8 element; elem ssz_size = 0 → 0xa54 (60).
  scope = 0 → 0xa3a (55). divu s9, remu; remainder ≠ 0 → 0xc54 (209 SCOPE_UNDIVIDED=4); length < s9 → 205; s10 := next;
  WRITE_PARTREF (s10, s9); next := s10 + round8 (mem_size · s9) (0x9fa..0xa0a); loop 52 0xa0e: s9 = 0 → 288;
  DE_CHILD (s8, s10, s5, PLACE, elem ssz_size) jal 0xa28; a0 ≠ 0 → 280; s10 += mem_size; s9 −= 1; j 0xa0e.
  Label 55 0xa3a: WRITE_PARTREF (next, 0); j 288.
- 0xa54 label 60 (variable elements, walk decVarEntries): vector: s9 := length, t1 := 4 s9, scope < t1 → 0xc58
  (210 SCOPE_TOO_SMALL=3), pos + t1 > end → 202, LOAD32 at pos ≠ t1 → 211, j 0xb00 (64).
  Label 62 0xa9e (list): scope = 0 → 55; scope < 4 → 210; pos+4 > end → 202; LOAD32 t5; t5 < 4 → 0xc60 (212 OFFSET_BELOW_TABLE=0xb);
  t5 & 3 ≠ 0 → 0xc64 (213 OFFSET_UNALIGNED=0xa); scope < t5 → 214; s9 := t5 >> 2; length < s9 → 205; pos + t5 > end → 202.
  Label 64 0xb00 / loop 65 0xb02 (walk checkOffsets): t1 ≥ s9 → 0xb6e (67); LOAD32 offset t1 (0xb0e..0xb2c); t4 := t1+1 ≥ s9 → 0xb6a (66);
  LOAD32 offset t4; next < this → 215; t1 := t4; j 0xb02. Label 66 0xb6a: scope < last → 214.
  Label 67 0xb6e: s10 := next; WRITE_PARTREF (s10, s9); pos := t2 + 4 s9; table at sp+72; s6 := 0; loop 68 0xb94: s6 ≥ s9 → 288;
  LOAD32 start, stop := scope or LOAD32 4(t3) (label 69 0xbee: a5 := stop − start); s10 := next; DE_CHILD (s8, s10, s10, NESTED 1, a5)
  jal 0xc08; a0 ≠ 0 → 280; s6 += 1; j 0xb94.
- 0xc12 label 288 (walk decFinish): form (sp+56) = 1 and write: t2 := p (sp+48), t3 := next − p, sd t3 at 0(t2) (0xc2c);
  0xc30 label 289 a0 := 0; j 0xc7a.
- 0xc34..0xc6c refusal codes (each `li a0, c; j 0xc6e`): 201 SCOPE 2, 202 TRUNCATED 5, 203 NOT_A_BIT 0x10, 204 PADDING_BITS 0xf,
  205 LIMIT 0x11, 206 EMPTY_ENCODING 0xc, 207 NO_DELIMITER 0xd, 208 TRAILING_ZEROS 0xe, 209 SCOPE_UNDIVIDED 4,
  210 SCOPE_TOO_SMALL 3, 211 FIRST_OFFSET 7, 212 OFFSET_BELOW_TABLE 0xb, 213 OFFSET_UNALIGNED 0xa, 214 OFFSET_PAST_SCOPE 9,
  215 OFFSET_UNORDERED 8 (0xc6c falls through). Check each against Status.* in the reference when proving.
- 0xc6e label 280: cursor := sp+32, sp+40 (restore). 0xc7a label 299: LEAVE 96 (leaveDone).
- Six call sites (jal): 0x612 (20, DecCall.vec), 0x640 (30, contPart), 0x81e (42, fixedField), 0x9a0 (491, varField),
  0xa28 (52, elemFixed), 0xc08 (68, elemNested). Each: callStep (MerkleRecCall) with eq from Good.ih at bound B − 192
  (child_bound + CallSiteDecodeBounds.call_frames), callee entry via CallSiteDecodeChild.child_entry_core, result via child_result.

## Run 2 (2026-12-04): head, label 288, step, path split

### New files (all in the decode folder; import order Base < Stk < Done < Tail < Ref < Head < Setup < Fin < Fin2 < Step < Paths)
- Ref.lean: RO / RO8 (bytes the call only reads), Good.roKeep/roKeep64 (Frm keeps them), roR, roQ, notW_of,
  regionShared, regionSlot, sharedRO, slotByteRO, slotRO, slotAl', desc, descRO, nodeAddr_eq, nodeRO, nodeAl,
  node_eq, argRO, argAl (node words), ctxFit, ctxRO, ctxAl (Ctx words).
- Head.lean: viewIn (entry view), HM (head memory), listed_enter, sub_add_cancel', Good.viewIn, Good.pc0,
  Good.notTop, HM.read, HM.store, Good.curNS, Good.roNS, HM.fin (head memory -> Frm and Cur st0),
  RunC.cons / RunC.f1 / RunC.f2 (one-instruction RunC blocks), RunC.zero (adds x0 = 0 to a view),
  **enterC** (ENTER 96 as RunC 0x500 -> 0x518, 12).
- Setup.lean: vPos vNext vP vForm (the four frame words), RunC.snoc, **setupC** (0x518 -> 0x542, 14).
- Fin.lean: finOf (decFinish state), finOf_eq, VR (irreducible valueRegion) + vr_iff, SizeOk, u64Bytes_get,
  extract_ofN, sub_ofN, wOf, Good.word / vFormEq / vPEq / ctxW / ctxW01, Frm.wStore (Frm survives a store of
  writable bytes), Good.regionCursor, **size_store** (the 288 size store keeps Frm and gives Cur (finOf st)).
- Fin2.lean: ofN_ne_of, Good.form_lt, Good.writes_iff, **tail288** (0xc12 -> 0xc7a, viewEnd C 0, Frm and
  Cur (finOf C st), 11; three paths).
- Step.lean: AlignW (finding A1 as hypothesis), NestedRoom (request R1 as hypothesis), bodyBudget
  (= stepBound − 50), stepBound_ge, walkOf_ok, entrySt, headC (0x500 -> 0x542, 26), Good.sizeOk,
  done_of_run, equalAt_ok, equalAt_err, **step_of_body**, **equal_of_body**.
- Paths.lean: nd, sl, childOf, stA, rA, bA, Outcome, body_iff, kL (= bodyBudget − 16), views V20 V30 V40,
  vec20, Out20 Out30 Out40, case conditions IsLeaf Is20 Is30 Is40, **GroupA..GroupF**, out30_of,
  **body_of_paths**, **equal_of_paths**.

### Changes to run-1 statements
- Base.Body error branch now gives `c < 2 ^ 64 ∧ RunC ...` (as planned).
- Base.Cur has a fourth field `fit : writes = true → ∀ x, 2^64 ≤ x → lastStore st.writes x = none`
  (every walk store lies below 2^64). Without it a later store can wrap onto an earlier one and
  HoldsStores cannot be kept. Head gives it for []; each store path must keep it (its bytes < 2^64).

### Contract finding A1 (alignment, write mode)
- `entry` never requires `(slotRef m a).p % 8 = 0` for a value not in place, nor for a PartRef in place,
  nor `cursor.next % 8 = 0`. serialization.md states these (Type Value: "Each nested value in a part
  starts at a multiple of 8"; Type PartRef: "Starts at a multiple of 8"), and L0.SlotAligned has the
  shape, but DecodeValue.entry omits it.
- The routine stores 8-byte words there: label 288 `sd t3, 0(t2)` at 0xc2c (t2 = slot.p, nested, write
  mode); WRITE_PARTREF at slot.p (place, variable size) and slot.p + 8 (not in place); child sizes at
  cursor.next. The RISC-V model refuses a misaligned access (Access.permitted: address % width = 0).
- Counterexample: write mode, form NESTED, slot.p ≡ 4 (mod 8), all other entry parts as usual (room,
  apartness, accepted reference): the machine stops at 0xc2c, so `exec` has no run and EqualAt fails.
- Carried as hypothesis `AlignW` (only p for a value not in place so far). The paths that store at
  slot.p in place (PartRef) and at cursor.next will need the same kind of hypothesis.

### Reference requests
- R1 (`NestedRoom`, Step.lean): for an entry with `(slotRef m a).form ≠ formPlace`, an accepted walk
  `decWalk (D m a) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
  ⟨pos m a, next m a, []⟩ = .ok st` has `(slotRef m a).p + 8 ≤ st.next`. (nonplace_next gives only
  `p ≤ st'.next`; After gives `next = p + img.size` with ImgV img; the size header makes img.size ≥ 8.)
- served: Ssz.Proofs.Reference.DecodeRequests.nested_room (R1 NestedRoom; also gives p + value_fixed ≤ st.next)
- served: Ssz.Proofs.Reference.DecodeRequests.stores_in_region (leaf store in valueRegion: every walk store, write mode) and Ssz.Proofs.Reference.DecodeRequests.lastStore_lt (Cur.fit for the final walk state)

### Proved in run 2 (all build, no sorry; axioms propext, Classical.choice, Quot.sound)
- enterC, setupC, headC (Head task); size_store, tail288 (Tail288 task); step_of_body, equal_of_body;
  body_of_paths, equal_of_paths.
- `equal_of_paths : AlignW → NestedRoom → GroupA → … → GroupF → spec.Equal .riscv64 stepBound machine`.

### Next: group A plan
- Leaf (IsLeaf): 0x542 beqz form (taken, form = 0) → 0x55c ld t1 ssz_size (node+0x18) → beqz (not taken)
  → kind ≠ 9, ≠ 7 → 0x570 decLeaf checks (201..204) → 0x5b4 pos += size, COPY_IN 0x5b8..0x5d8 (write
  mode byte loop: needs a loop lemma; each byte store keeps Frm via Frm.wStore-like lemma for 1 byte,
  Cur.holds via lastStore_append, Cur.fit from p + size < 2^64) → 0x5da j 0xc12. In-place region:
  valueRegion place = Within p (inPlace) ∨ …; the leaf's own store (p, bytesAt …) is in it by
  WriteRegion clause 3 only through the reference, so the leaf likely needs a reference request like R1
  (the walk's stores lie in valueRegion) — check write_inside / AccOk first.
- Dispatch to label 20/30/40: short straight runs; the non-place path stores p + value_fixed to
  cursor.next at 0x54c (Frm.curStore; Cur (stA C)).
- Converting register values: s6 = C.e.cpu.mem.read64 (ofN node) = ofN (nd C).kind via Good.word and
  Good.node_eq; t1 = ofN sszSize via node word 0x18 (nodeRec_words pattern of encode Ref.lean).

### Open (exact names)
- Paths.lean: GroupA (dispatch + leaf), GroupB (ByteList/BitList from 0x624), GroupC (label 20 from
  0x5dc), GroupD (label 30 container from 0x624), GroupE (label 30 lists/vectors from 0x624), GroupF
  (label 40 from 0x79c). Each is an `∀ C, Good C → ...` statement; `equal_of_paths AlignW NestedRoom A..F`.
- Label views: V20 (0x5dc), V30 (0x624), V40 (0x79c); memory `Frm C mem ∧ Cur C (stA C) mem` (st0 at 20).
  Non-place entry: 0x546..0x54c store `p + value_fixed` to cursor.next (Frm.curStore keeps Frm; Cur stA).

### Traps (run 2)
- `valueRegion` (and anything whose `whnf` reaches the `if` on the slot form) evaluates `readLE` on the
  symbolic memory and times out. Use the irreducible `VR` (Fin.lean) in statements; when a lemma's
  hypothesis is `valueRegion`, pass `(C := C) (p := p)` explicitly and use `have := L (p := p) g hw;
  exact this hv h` (Ref.regionShared pattern). Anonymous `⟨hw, hv⟩` against `writes ∧ valueRegion` timed
  out: use `right; exact ⟨hw, hv⟩` in tactic mode after `unfold VR at hv`.
- A theorem named `Good.X` cannot mention a global `X` in its statement (it resolves to itself): name it
  `Good.XEq` or write the full name.
- Long nested `RunC.cons` terms hit max recursion: build runs as `have Rk := RunC.snoc R(k-1) (...)`,
  the first step with `(R := ...) (M := ...)` explicit.
- A branch against x0 needs x0 in the view: wrap the step in `RunC.zero`.
- `lake env lean` does not work in this workspace (missing asm-crypto oleans); test in a temporary
  module inside the folder (delete it after).

## Status (end of run 1; items 1 to 3 below are DONE in run 2, see above)
- PROVED (all build, no sorry): equal_of_step (the induction closes from DecStep); equalAt_of_done; leaveDone; tail280.
- OPEN, in order:
  1. Head.lean: ∃ t A, Seg e.base e.mem e.cpu 0 t 0 A 26 [] ∧ (∀ x ∈ A, Q C x) ∧ St e.base e.mem 0x542 (view0 C)
     (fun mem => Frm C mem ∧ Cur C (st0 C) mem) t. ENTER by FrameMacros.enter (N := 0x500) (F := 192) at_0 + listed
     at_2..at_16 (k ↦ store savedReg k 2 (96 + 8k)); canW from adm.stackPerm. Setup at_18..at_3e (14 instr) with E.mv/E.ld/E.sd.
     Needs: slot aligned (entry conjunct 3), node address aligned and readable (descriptor bytes; look for a reference
     node-alignment lemma, encode used Disp.node_al), Cur st0 from ContractBridge.u64At_read64 (pos m a = u64At m cursor),
     HoldsStores _ [] (lastStore [] = none). Frm.saved from FrameMacros.enter_read64.
  2. Tail288 (0xc12 → 0xc7a, at most 11 instr): from viewOk and Frm ∧ Cur st with inner = .ok st, to a0 = 0 and
     Frm ∧ Cur st' where decFinish slot (.ok st) = .ok st'. Nested + write: sd (next − p) at p; needs (a) the 8 bytes at p
     writable (valueRegion of a nested slot = Within slot.p room: from WriteRegion's write clause on the reference's
     header store, or from DecodeEntry3.write_inside_entry), (b) a lemma lastStore (ws ++ [w]) = w's byte on w, else
     lastStore ws (induction on ws), (c) Cur.pos/next untouched (p apart from cursor: WriteRegion).
     Status codes: Body's error branch should also give c < 2^64 (every path has a literal code); add it to Body
     (Base.lean) before proving paths, so status (ofN c).toNat = c.
  3. Step.lean: DecStep from (∀ C, Good C → Body C k C) with k + 60 ≤ stepBound: Head ++ Body ++ (Tail288 | tail280)
     ++ leaveDone, then equalAt_of_done with result from DecodeEntry3.decodeValue_link_entry (walkOf_eq; walk bounds
     from walk_bounds_entry give u64At = st.pos via read64), rollback from Rst, Chg from Frm.chg.
  4. Body paths (Base.Body), simplest first: leaf refusals and copy (0x55c..0x5da), ByteList (0x660), BitList (0x6cc),
     vector of fixed elements (0x5dc, first recursion: callStep + Good.ih at B − 192), label 30 container nested,
     label 50/55/60/65/67/68, container passes 41/44/46/47/49. Step budget per call: stepsFor_split (own ≤ 2^71,
     ≤ 2^64 child calls each ≤ 1 + stepsFor (rank − 1)).
- Contract or assembly findings: none this run. Reference requests: none yet.

## Traps (new)
- The reference agent edits DecodeEntry*/contracts: a build of Base can fail in their files mid-edit; wait for their fix.
- In access-list case splits: `simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hx;
  rcases hx with rfl | rfl | ...` (subst on the nested shape failed).
- View weakening after `Function.update R 5 _`: show x ≠ 5 from `viewX 5 = none := rfl`, then update_of_ne.
- `Memory` in these files is the RISC-V memory; the reference walk takes `Crypto.Baseline.Memory`.
- `Nat.mod_eq_of_lt (by omega)` after `toNat_add` can rewrite the wrong `%` (the outer `% 8`): use toNat_add_small / toNat_ofN_small.
- A literal 192 inside a BitVec toNat omega proof gave "(kernel) deep recursion": prove it generic in F, instantiate (sub_frame').
- `rw [tk 1 ..]` fails on `t.reg 9`: `savedReg 1` is not syntactically 9; use `exact (tk 1 _).trans (fr 1 _)`.

## Paths C D run (2026-12-04)

### FINDING P1 (blocks every path with a child call): RunC cannot hold a call
- `RunC` fixes the access list `A` and step count `n` before the start state (`∃ A n cs, … ∧ Run … A n cs`, and `Run`
  is `∀ s, St … s → ∃ t, Seg … A n cs`). A run over a `jal ssz_decode_value` has the callee's accesses in `A`. They
  depend on the call memory, which the predicates (`Frm`, `Cur`) do not fix, and `DecBelow` gives only `EqualAt` (no
  trace uniformity like encode's `TraceAt`). So `Out20`, `Out30` (container, lists), `Out40` cannot be proved as stated.
- Fix (my proposal): per-state runs. `RunP` in SelfCallDefs.lean:
  `Placed → ∀ s, St N R M s → ∃ t A n cs, n ≤ k ∧ cs all "ssz_decode_value" ∧ (∀ x ∈ A, Q C x) ∧ Seg s 0 t 0 A n cs ∧ St N' R' M' t`.
  `RunP.ofC : RunC → RunP`, `trans`, `le`, `mono`, `cases`, `split`. `done_of_run` uses only the entry state, so
  `RunP` suffices for `equal`.
- Paths.lean change request: define `Outcome` (and so Body, Out20/30/40) with `RunP` in place of `RunC`
  (or redefine `RunC` as `RunP` in Base.lean; then enterC (Head.lean), RunC.zero, done_of_run need small edits;
  all other blocks go through ofRun/trans/le/mono). My statements: `OutcomeP`, `Out20P`, `Out30P`,
  `GroupCP`, `GroupDP` (SelfCallDefs.lean); `OutcomeP.ofC` converts an old outcome.

### TASK 1: the self call lemma (for groups C, D, E, F) — SelfCall.lean
- `Good.selfCall (g : Good C) (hHR : HoldsOfResult) (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
   (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset) (hcall : TopCall C.m C.a j t sc st')
   (hwf : writes C.m C.a = true → WriteCallF C.m C.a j t sc st') (ht : t.p, t.b, t.form, sc < 2^64)
   (hcur : st'.pos < 2^64 ∧ st'.next < 2^64) (hP : FrameProp C P)
   (r2 : R 2 = some (sp1 C)) (r10 : R 10 = some (ofN C.a.ctx)) (r11 : R 11 = some (ofN ((D C.m C.a).nodeAddr j)))
   (r12 : R 12 = some (sp1 C)) (r13 : R 13 = some (cur C)) :
   RunP C N R (CallM C t sc st' P) (N + 4) (callView R (codeOf (childOf C j t sc st')))
     (AfterM C (childOf C j t sc st') P) (1 + stepsFor (rank C.m C.a - 1))`
- `CallM C t sc st' P mem` = Frm ∧ Cur st' ∧ the 4 slot words at `sp1 + ofN 0/8/16/24` (= ofN t.p, t.b, t.form, sc) ∧ P mem.
  `AfterM C v P mem` = Frm ∧ (∀ st, v = .ok st → Cur C st mem) ∧ P mem. `callView R c`: a0 = ofN c, and R on sp, s0–s11
  (`KeepR`). `codeOf (.ok _) = 0`, `codeOf (.error c) = c`. `FrameProp C P`: P depends only on bytes sp1..sp1+191
  (use it to carry frame words like sp+64..88 across calls; `fun _ => True` when not needed).
- `childOf C j t sc st'` is the caller's walk of the call (`childOf_eq`: = decWalk … CallSite childFuel …).
  TopCall: build it from `Ssz.Proofs.Reference.CallSite.DecodeRel.DecCall` constructors (vec, contPart, fixedField,
  varField, elemFixed, elemNested) at the caller's entry state.
- Write mode needs `WriteCallF` for the call; `writeCallF_nil g.ent hw hcall (hn : st'.writes = [])` gives it from
  `write_call` when the caller has made no store yet (group D). Otherwise it is reference request RC2.
- After the call the routine tests `bnez a0`: use `CallErrPos` (request RC3) for `c ≠ 0 ∧ c < 2^64` on a refusal.
- Helpers (SelfCallSetup.lean): Good.childSetup (ChildSetup from CallM), Good.frmKeep, Good.frameIn/frameTop/topFrame/
  topStack, Good.encRO, Good.curSl. PathD0.lean: Cur.congr, StoresW, Good.slotStore (store to sp1+k, k+8 ≤ 32, keeps
  Frm and Cur given StoresW), Good.store8 (8-byte walk store), split16, Good.partStore (16-byte PartRef store).

### Reference requests (hypotheses of my lemmas)
- RC1 `HoldsOfResult` (SelfCallDefs): entry m a → writes m a = true → result m a 0 m'' → decWalk (D m a) m (endAddr m a)
  (valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a) ⟨pos m a, next m a, []⟩ = .ok st → HoldsStores m'' st.writes.
  (Converse of decodeValue_link_entry's store part; with child_walk_stores it gives Cur.holds after a call.)
- RC2 `write_call_fresh : entry m a → writes m a = true → TopCall m a j t sc st' → WriteCallF m a j t sc st'`
  (write_call plus: every byte of the caller's earlier stores st'.writes is writable for the caller and not writable
  for the child with the chosen room). Needed for calls after a store (groups C, E, F).
- RC3 `CallErrPos`: entry m a → TopCall m a j t sc st' → decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st'
  = .error c → c ≠ 0 ∧ c < 2^64.

### Contract finding D1 (hypothesis `PartBase`, PathD1.lean)
- entry does not require `slot.b ≤ cursor.next` for a variable-size value in place. WRITE_PARTREF stores
  `next − b` mod 2^64 (`sub a6, s8, s5`); the walk and the reference store `u64Bytes (next − b)` (Nat, truncated).
  Counterexample: write mode, PLACE slot of a variable-size container, slot.b = cursor.next + 8, rest as usual:
  the routine writes 2^64 − 8, the reference image has offset 0; `result` fails. Same macro in groups B and E.
