# Handoff: ssz_decode_value (x86-64)

Build: scratch `agent-x86_64/dv/b.sh <Module>` (short name = module under SszProofs.X86_64.ssz_decode_value;
errors only; log dv/last.log). One build at a time. Folder: lean/Proofs/SszProofs/X86_64/ssz_decode_value/.
Listing tools: dv/dump.txt (image decoder sweep, `reprStr`), dv/list.txt (objdump text, relative decimal
offsets; offsets agree), dv/gendv.py (writes Code.lean), dv/Dump.lean.

## Milestone 1 (DONE): code facts
- Code.lean (builds, 164 s): `dv := decode_value` (text 0x590, 2137 bytes, 538 instructions), `abbrev i<off>`
  and `i<off>_l : listed dv off [i<off>] = true` for every instruction, `starts`, `member`, `size_eq`,
  `offset_eq`, `call_target` (via MerkleRec.pcOf_jump). Use the generic MerkleRecPiece (`pcOf`, `one_run`,
  `block_piece`, `one_piece`, `Piece`) and MerkleRecCall (`call_piece`).
- Status codes of the refusal blocks checked against Layout/Status.lean (all equal).

## Frame
- ENTER 112 = 6 pushes + `sub $0x78` (120): frame 176 bytes with the return address. R = entry RSP.
  Saved rbx R-8, rbp R-16, r12 R-24, r13 R-32, r14 R-40, r15 R-48; rsp after ENTER = SP = R - 168.
- Locals (rsp+): child slot 0..31 (p 0, b 8, form 0x10, scope 0x18), cursor.pos at entry 0x20,
  cursor.next at entry 0x28, value start p 0x30, form 0x38, kind 0x40, case locals 0x48, 0x50, 0x58, 0x60, 0x68.
- Registers: rbx ctx, r12 node, r13 cursor, r14 p, r15 b, rbp scope.
- LEAVE 112 at 2122: add $0x78, 6 pops, ret at 2136.

## Path map (decimal offsets; walk = Reference/DecodeWalk.lean)
| offsets | what | walk |
|---|---|---|
| 0..14 | ENTER | |
| 14..74 | args, save cursor (0x20, 0x28), slot p/b/scope/form, form 0x38, kind 0x40 | |
| 77 | `je 113` form = 0 (place) | decStep `s.form ≠ formPlace` split |
| 79..95 | not place: cursor.next := p + value_fixed (store 87); container -> 824 | st0 next := s.p + valueFixed |
| 101..108 | not place, not container: r15 := p, r14 := p+8, -> 381 | decPart (s.p+8) s.p |
| 113..121 | label 10: ssz_size = 0 -> 381 | decPart s.p s.b |
| 127..141 | container -> 824 (40); vector (7) -> 244 (20) | decFields / vector |
| 143..146 | leaf: scope != ssz_size -> 2001 SCOPE | decLeaf |
| 152..164 | pos + ssz_size > end -> 2008 TRUNCATED (label10_nowrap) | decLeaf |
| 170..185 | boolean (2): byte > 1 -> 2015 NOT_A_BIT | decLeaf |
| 187..211 | bit vector (5), length%8 != 0, last byte >> (len%8) != 0 -> 2022 PADDING_BITS | decLeaf |
| 217..239 | label 15: cursor.pos := pos+size; COPY_IN (write: rep movsb 237) -> 1967 | decLeaf store |
| 244..280 | label 20: scope != ssz_size -> SCOPE; locals elem node 0x48, count 0x50, ptr 0x58 | vector |
| 285..379 | label 21 loop: count 0 -> 1967; DE_CHILD place (p=ptr, b=r15, scope=elem ssz) call 346; ptr += mem_size; dec count | decFixedEntries (DecCall.vec) |
| 381..390 | label 30: kind != container -> 486 | decPart |
| 392..481 | container part: c = cursor.next (0x48), DE_CHILD nested (c, c, scope) call 436, PartRef (c-b, 1) if write (461..477) -> 1967 | decPart container (DecCall.contPart) |
| 486..582 | label 31 ByteList: scope > length -> 2029 LIMIT; pos+scope > end -> TRUNCATED; pos store 521; PartRef 529..545; COPY_IN 549..565; next := c + round8(scope) 567..578 | decPart ByteList |
| 587..591 | label 33: kind != BitList -> 1342 (50) | |
| 597..618 | BitList: pos+scope > end -> TRUNCATED; scope = 0 -> 2036 EMPTY_ENCODING | decBitList |
| 624..654 | last byte 0: loop 34 (635..654) over [pos, pos+scope): all zero -> 2043 NO_DELIMITER, a non-zero -> 2050 TRAILING_ZEROS | decBitList |
| 659..680 | label 35: d = bsr, bits = d + 8(scope-1) > length -> LIMIT | |
| 686..758 | 0x48 bits, pos store 691, 0x50 data bytes, PartRef 717..733, COPY_IN 742..758 | |
| 760..794 | d != 0 and write: and byte at c+data-1 with ~(1<<d) (794, read-modify-write) | delimiter store |
| 799..819 | label 36: next := c + round8(data) -> 1967 | |
| 824..868 | label 40 container: field ptr 0x48, end 0x68, enc start 0x58, first var 0x60 = 0 | decFields |
| 877..938 | label 41 loop: ptr >= end -> 1021; var field: record first (903..911), label 45 pos+4 > end -> TRUNCATED, pos store 934, -> 1010 | decFixedPass var |
| 940..1004 | label 42 fixed field: DE_CHILD place (v+mem_offset, v, ssz_size) call 996 | decFixedPass fixed (DecCall.fixedField) |
| 1010..1016 | label 43 ptr += 32 -> 877 | |
| 1021..1049 | label 44: read = pos - start; no var: scope != read -> SCOPE else -> 1967 | decFields `[]` |
| 1054..1074 | label 46: u32 at start + first.ssz_offset != read -> 2071 FIRST_OFFSET | |
| 1079..1170 | label 47 span check loop, NEXT_END 1079..1122 (93 at 1084, 95 at 1119, 96 at 1125); start u32; stop < start -> 2092 PAST_SCOPE (last) / 2099 UNORDERED; 48 at 1160 | checkSpans |
| 1172..1337 | label 49/491 bodies: NEXT_END 1182..1225; span = stop - start; DE_CHILD place (v+mem_offset, v, span) call 1304; next var -> loop or 1967 | decBodies (DecCall.varField) |
| 1342..1366 | label 50: elem node 0x48; elem ssz_size = 0 -> 1601 | decElems |
| 1372..1469 | fixed elems: scope 0 -> 1569 (55); div 1386; rem != 0 -> 2057 SCOPE_UNDIVIDED; count > length -> LIMIT; count 0x50; c 0x58; PartRef 1423..1439; next := c + round8(mem*count) 1443..1469 (W3, mul_nowrap) | |
| 1473..1567 | label 52 loop: DE_CHILD place (ptr, b, elem ssz) call 1534; ptr += mem_size | decFixedEntries (DecCall.elemFixed) |
| 1569..1596 | label 55: PartRef (next - b, 0) -> 1967 | empty |
| 1601..1664 | label 60 vector: count = length (0x50), 4*len (W2, table4_nowrap) > scope -> 2064 SCOPE_TOO_SMALL; pos+4len > end -> TRUNCATED; u32 first != 4 len -> FIRST_OFFSET; -> 1764 | decVarEntries table |
| 1666..1758 | label 62 list: scope 0 -> 1569; scope < 4 -> SCOPE_TOO_SMALL; pos+4 > end -> TRUNCATED (offset4_nowrap); o < 4 -> 2078 BELOW_TABLE; o&3 -> 2085 UNALIGNED; o > scope -> PAST_SCOPE; o/4 > length -> LIMIT; pos+o > end -> TRUNCATED | |
| 1764..1809 | label 64/65/66 offsets loop (checkOffsets): next < this -> UNORDERED; last > scope -> PAST_SCOPE | checkOffsets |
| 1815..1852 | label 67: table 0x58, PartRef (next - b, count) 1824..1840, pos := table + 4 count, k 0x60 = 0 | |
| 1861..1965 | label 68/69 loop: stop = next offset or scope; DE_CHILD nested (next, next, stop - this) call 1946; k++ | decNestedEntries (DecCall.elemNested) |
| 1967..1994 | label 288: form = nested (1) and write: store next - p at p (1994) | decFinish |
| 1997..1999 | label 289: eax := 0 -> 2122 | |
| 2001..2099 | refusals 201..215 (mov $code, eax; jmp 2104) | `.error code` |
| 2104..2118 | label 280: restore cursor.pos, cursor.next from 0x20, 0x28 | rollback |
| 2122..2136 | LEAVE 112, ret | |

Every DE_CHILD: `test rax; jne 2104` after the call (child refusal: its code, cursor restored to this frame's entry).
Refusal codes: 2001 SCOPE 2, 2008 TRUNCATED 5, 2015 NOT_A_BIT 16, 2022 PADDING_BITS 15, 2029 LIMIT 17,
2036 EMPTY_ENCODING 12, 2043 NO_DELIMITER 13, 2050 TRAILING_ZEROS 14, 2057 SCOPE_UNDIVIDED 4,
2064 SCOPE_TOO_SMALL 3, 2071 FIRST_OFFSET 7, 2078 OFFSET_BELOW_TABLE 11, 2085 OFFSET_UNALIGNED 10,
2092 OFFSET_PAST_SCOPE 9, 2099 OFFSET_UNORDERED 8.

## Milestone 2 (DONE, all build): the induction statement and the closing argument
Files (lean/Proofs/SszProofs/X86_64/ssz_decode_value/):
- Spec.lean: `args`, `walk m a` (@[irreducible]; `walk_eq`), `InStores ws p := ∃ w ∈ ws, Within w.1 w.2.size p`,
  `writableW m a p := Within a.cursor 16 p ∨ (writes m a = true ∧ ∃ st, walk m a = .ok st ∧ InStores st.writes p)`,
  `resultW` (@[irreducible]: match walk: ok st -> status = OK ∧ u64At m' cursor = st.pos ∧ u64At m' (cursor+8) = st.next
  ∧ (writes -> HoldsStores m' st.writes); error c -> status = c), `rank m a := decRank (D m a) (nodeIndex m a) (slotRef m a)`,
  `boundW m a := decStack .x86_64 (levelsOf ..) (extra ..)` (= rank * 176, `boundW_eq`),
  `specW := {spec with writable := writableW, result := resultW, stackBound := fun _ => boundW}`,
  `machine` (contract machine, bound 4224), `machineW` (bound boundW), `IH SB m a` (EqualAt specW at every entry of
  smaller rank), `Setup e m a` (entry, Admissible with writableW, e.bound = boundW), `Allowed`, `CallOk c := c = "ssz_decode_value"`.
  WHY writableW: a child changes only bytes of its own stores (and cursor), so the caller's earlier stores survive
  (`Stores.holds_append`). WHY resultW: stores compose by list append; `decodeValue_link_entry` gives the contract result.
- Lift.lean: `InRegion` (@[irreducible] valueRegion), `writable_iff`, `StoresIn` (REFERENCE REQUEST R1, a hypothesis),
  `writableW_sub`, `admissible_sub`, `result_of_W` (via DecodeEntry3.decodeValue_link_entry), generic `equalAt_change`,
  `equalAt_lift`, `equal_lift : StoresIn -> specW.Equal SB machineW -> spec.Equal SB machine`.
- Entry.lean: `SP e = R - 168`, `DPiece e m a := Piece e e.bound (Allowed m a) CallOk`, `frames_pos`, `boundW_ge` (176 <= boundW),
  Setup.{rdi,rsi,rdx,rcx,big,room,stack_iff,rsp_sub (k<=168),readable_not_stack,writable_not_stack,stack_frame,
  stack_not_code,keep0_M1,keep0_text,depth_le,depth_sp (=176)}.
- Final.lean: `enter_listed`, `leave_listed`, `Exit e g` (at 2122: live, text, df, rip, rsp = SP, Saved), Setup.slot_addr,
  Setup.post (7 steps to the ret at 2136, RAX and memory kept, callee-saved restored), Setup.return_read.
- Head.lean: `AtE e u` (offset 14 after ENTER: regs as entry, rsp = SP, mem = M1 e), Setup.{textApart_stack, stack_sub, pc0,
  enter_piece, enter} (7 steps).
- Equal.lean: `Out e m a t` (res : resultW m a (rax).toNat t.mem.read; keep : off writableW and stack unchanged;
  roll : rax != 0 -> cursor bytes as at entry), `BodyOK SB := ∀ e m a, Setup e m a → IH SB m a →
  ∃ tr t n, DPiece e m a e.cpu t tr n ∧ Exit e t ∧ Out e m a t ∧ n + 8 ≤ SB m a`, `equalAt_of_body`,
  `equalW_of_body` (strong induction on rank), **`equal_of_body (hR : StoresIn) (hB : BodyOK SB) : spec.Equal .x86_64 SB machine`**.
- Stores.lean: `lastStore_append`, `lastStore_none`, `lastStore_some`, `lastStore_cover`, `StoresFit`,
  `holds_append` (HoldsStores M ws, StoresFit ws, M' = M off InStores vs, HoldsStores M' vs -> HoldsStores M' (ws ++ vs)).
So: `Ssz.X86_64.ssz_decode_value.equal` := equal_of_body R1 (BodyOK SB) once BodyOK is proved for a concrete SB.

## Reference requests
- R1 `StoresIn` (Lift.lean): ∀ m a, entry m a → writes m a = true → ∀ st, walk m a = .ok st →
  ∀ p, InStores st.writes p → InRegion m a p   (InRegion = valueRegion). Probably from AccOk / write_inside / stores_in_image.
- R2 child walk with stores (needed at every call site): for `he : entry m a`, `hs : ChildSetup m m' a sl t sc st'`,
  `h : TopCall m a j t sc st'`, any room:
  (∀ c, walk m' (childArgs m a j sl room) = .error c ↔ decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' = .error c) ∧
  (∀ r, walk m' (childArgs m a j sl room) = .ok r →
     decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' = .ok ⟨r.pos, r.next, st'.writes ++ r.writes⟩).
  (CallSiteDecodeRef.walk_same gives only pos/next; this needs the stores too: fuel irrelevance, writes prefix,
  memory frame m -> m' with DescSame.)
- R3 (can be derived from R1 + WriteRegion Fits): StoresFit of the walk's stores in write mode.
- R4 (provable here, structural): decWalk from ⟨p, n, w⟩ = (decWalk from ⟨p, n, []⟩) with w prepended to writes.
- served: Ssz.Proofs.Reference.DecodeRequests.stores_in_region (R1; walk m a unfolded by walk_eq, InRegion by unfold)
- served: Ssz.Proofs.Reference.DecodeRequests.child_walk_stores (R2; stores equal up to lastStore at every address, not as lists)
- served: Ssz.Proofs.Reference.DecodeRequests.child_walk_prefix (R2 at the caller's memory: exact list, shiftR st'.writes)
- served: Ssz.Proofs.Reference.DecodeRequests.stores_fit (R3; stores of positive size) and Ssz.Proofs.Reference.DecodeRequests.lastStore_lt
- served: Ssz.Proofs.Reference.DecodeRequests.walk_prefix (R4) and Ssz.Proofs.Reference.DecodeRequests.walk_prefix_cases

## Open (next steps, in order)
1. Step bound SB: not chosen. Proposal: a cost function mirroring the walk (K per call + loop turns + bytes copied +
   sum of child costs); or K * 2^rank * (scope + fixed size + 1). Every path lemma must return n <= its share.
2. Head block 14..77 (loads of ctx/node/slot/cursor, locals 0x20..0x40): needs node-record loads (template
   ssz_encode_value/NodeJ.lean, Head.lean) and slot/cursor reads (slotAt/cursorPos vs u64At).
3. A frame-memory invariant for the body: memory = M1 e with frame stores, off-stack = entry memory updated by
   (cursor words) and (write mode) the walk stores so far (HoldsStores of the stores list, InStores footprint).
4. Refusal exit 2104..2118 (restore cursor) + 289 (xor) -> Exit with Out; leaf (label 10/15, copy via rep movsb:
   template ssz_level_leaf/Copy.lean generic copy_run); then 288 (nested size store); then loops/calls
   (call template: MerkleRec.call_piece + IH via LocalCall; child entry from CallSiteDecodeMeasure.measure_call /
   CallSiteDecodeWrite2.write_call with ChildSetup; IH needs rank child < rank: DecodeBounds.call_frames).
## Traps (this run)
- `have h := x` with NO type on a term whose type unfolds to `valueRegion`/`if` on memory numbers times out in whnf
  (even `have h0 := h` with h : valueRegion m a p). Give the type, or use the @[irreducible] InRegion + writable_iff.
- `exact (Nat.le_refl _)` where the two sides differ (boundW vs 4224) makes whnf evaluate boundW: timeout, not error.
- Matchers of two different `match` expressions on the same walk are not syntactically equal: case on the walk
  (`generalize hW : walk m a = W`, `cases W`) before `exact` (result_of_W).
- Shared names: `pushMem_outside`, `textApart_nat` are in `Ssz.X86_64` (not ssz_hash_pair); `pushMem_slot` is in
  `ssz_hash_pair`. `rfl` on `pcOf dv link 0` hits max recursion (the 2137-byte routine): use `unfold pcOf; rw [Nat.add_zero]`.
- Code.lean takes ~3 minutes to build; do not touch it.
- Other agents edit the reference layer; a broken reference file blocks Lift (imports DecodeEntry3). Spec imports
  only DecodeWalkLink and CallSiteDecodeBounds.

## Milestone 3 (started): first path
- Refuse.lean (builds, no sorry): `Fr e a u` (body state: live, text, df, rsp = SP, r13 = cursor, Saved, locals
  0x20/0x28 = (M1 e) words at cursor / cursor + 8), `KeepM e m a M` (off stack and off cursor = m),
  Setup.{cursor_fits, cursor_readable, cursor_not_stack, stack_local (SP + d word is stack), cursor_byte, off_cursor,
  cur_textApart, cur8, local_after_store, restore_bytes, restore_off},
  **Setup.refuse**: from 2104 with Fr, KeepM, rax = nv c (c < 2^64), walk m a = .error c: 4 steps to Exit ∧ Out.
  Pattern for single instructions: `movLoad_step u live ..`, `one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk)
  dv member off i<off> i<off>_l ...`, access via `rw [show accessOf i2104 u = _ from accessOf_load u 5 .rcx .rsp 0x20]`
  (rw does not see through the `i<off>` abbrev), then `generalize hs : X86.step i u = s1 at p st`.
- Axioms.lean: all [propext, Classical.choice, Quot.sound]. CheckX86_64 imports ssz_decode_value.Axioms and prints
  equal_of_body, equal_lift, Setup.enter, Setup.post, Setup.refuse, holds_append; scope.json "progress" updated.
- Every refusal path must reach 2104 in measure mode: in write mode the walk accepts (DecodeEntry3.walk_of_write),
  so a refusal branch there is a contradiction; derive `writes m a = false` before calling `refuse`.
