# ARM64 encode / serialize handoff (run 2026-12-03 late)
Build: scratchpad/agent-arm64/enc/b.sh <Folder.Module> (log enc/build.log). One build at a time.
Decoded words: enc/dump.out (offsets 0..1492: encode 0..916, serialize_size 928..1180, serialize 1184..1492).

## DONE
- ssz_value_level/Example.lean: `Ssz.ARM64.ssz_value_level.Example.nonvacuous` (built). Boolean descriptor at 0x200000,
  Ctx 0x200200, slot 0x200280, sha 0x200300, level 0x200500, zero table 0x210000 via ZeroTable.withTable on the data
  function and zeroTable_of_bits; m := if 0x200000 <= p < 0x200600 then dataByte p else mem.read8 p.
- ssz_child_level/Example.lean: `Ssz.ARM64.ssz_child_level.Example.nonvacuous` (built). Container{Boolean} as x86 witness,
  stack 128 at 0x2FFF80..0x300000 rw. Both appended to CheckARM64 (imports + 2 print lines).
- NOTE Contract.dataApart changed by the other agent to `writable p -> ¬image` (examples already adapted).
- ssz_encode_value/Code.lean: i0..i916, plain_at (built).
- ssz_encode_value/Exec.lean: exec lemmas for ldrb/strb post-index, strb off, sturb, ldurb, sub imm, str w32 reg offset,
  ands imm, movz32, lslv32, orr32 (built).
- ssz_encode_value/Step.lean: Plain (o<920, o%4=0) + all step lemmas of value_level/Step over ssz_value_level.Ctx (built).
- ssz_encode_value/Step2.lean: bev (n-byte event), step_subi, step_movz32, step_lslv32, step_orr32, step_ands,
  step_tbz_taken/next, linked_writeB/W, Reg2Out, step_ldrb_post, ctx_store8, step_strb_post, step_strb_off, step_sturb,
  step_ldurb, ctx_store32, step_str_w_reg (built).
- ssz_encode_value/Copy.lean: CopyCode c (copyCode112/228/292/692), byteTr, byte_loop (induction), copyTr, copy_out:
  COPY_OUT from c to c+40 with cursor K, X19 = X, n bytes src -> O, wr = ctx.write; outputs read64 K = O + n, copied bytes,
  others unchanged, regs other than 1,2,9..12 kept (built, no sorry).
- ssz_encode_value/Head.lean: enter_code (0,144), leave_code (892,144), step_ld (encode Plain), proTr, ProOut, pro (28..52)
  (built).

- ssz_encode_value/Test.lean: TestOut, test, test_eq, test_ne, test_hi (cmp imm + b.cond as one segment) (built).
- ssz_encode_value/Disp.lean: to40_top, to30_top, place_head, to30_place, place_sized (dispatch 56..92) (built).
- ssz_encode_value/Leaf.lean: at96, bytes_out (104..152 -> 888), label20 (156..180 -> 664) (built).
- ssz_encode_value/Part.lean: label30 (184..200), at204 (-> 420), at212, at272, label33 (400..416 -> 664),
  label60 (664..680: -> 792 | -> 736 | -> 684) (built).
- ssz_encode_value/Copies.lean: CurOk, SrcOk, CopyPost, copy_at, bytelist_out (220..268 -> 888), packed_out (684..732 -> 888)
  (built).
- ssz_encode_value/Delim.lean: delimByte (the model's byte for 376..392) and delimByte_eq: = old ||| 1<<<r for r<8
  (decide +kernel table over Fin 256 x Fin 8, 2.5 s) (built).
- All files above: no sorry. Not yet in CheckARM64 (no final encode theorem yet).

## NEXT (encode machine side)
1. Bits.lean: 280..328 (add, lsr #3, mov, copy_at 292 -> 332), then 332..396: ldr x11 (ctx.write, step_ld RdOk),
   ldr x9 [x21] (cursor, step_ldr), ands x10 (step_ands), b.ne 344; r=0: 348 add, 352 str (cursor+1), 356 cbz x11,
   360 movz32, 364 strb_off (byte 1), 368 b; r!=0: 372 cbz x11, 376 ldurb, 380 movz32, 384 lslv32, 388 orr32, 392 sturb
   (value = delimByte, use delimByte_eq), 396 b. All end at 888.
2. Calls: SER_CHILD stores (str x,[sp,#96/104/112] via value_level step_str with base .sp? need sp-base step:
   child_level/Step.lean step_str_sp), movs, add x2,sp,#96 (step_addi rn=.sp), BL via LocalCall.local_call with the IH
   EqualAt of the bounded spec. Loops: 736..788 (composite elems), 792..884 (var elems, offset table, str w32 reg),
   420..660 (container passes, tbz flags bit 0, str w32 [x27,x13]).
3. Tail: 888 movz x0 #0, leave_walk 892 (leave_code).
4. Contract side: bounded spec (stackBound = encStack (encMeasure m a)), shrink env, equalAt_mono like X86_64/MerkleRecBound;
   equal_of_induction with μ = encMeasure; KeepWalk.lean (other agent; had a sorry at 23:37) for permissions across calls.

## Coordinator 2026-12-04: recursive edge closed in reference
Use CallSiteEncodeChild{Rel,Kids,Read,Main,Slot,Call}.lean: `encBody D m i s` (elems e count a | fields v | leaf),
`EncCall D m child i s out j t pre` constructors elemFixed (elemSlot, elemPre), elemVar (nestSlot, nestPre),
fieldFixed (fieldSlot, fixedPre), fieldVar (fieldSlot, varPre): loop invariant names call k directly.
CallSiteEncodeChildCall.lean: `encode_call_child (he : entry m a) (hs : ChildSetup m m' a j t sl pre.size)
(hc : ParentCall m a j t pre)` and wrappers encode_call_elem_fixed / _elem_var / _field_fixed / _field_var: give cb
(pre.size + cb.size <= parent length, cb.size < 2^32, walk state after = pre ++ cb, fewer levels) and CallFacts
(callee entry at call memory, result in caller terms, callee bytes inside caller's). Bounds: CallSiteEncodeLevels.

## Facts (encode)
- ENTER 48 (frame 144) at 0..24; LEAVE at 892..916 (RET 916). mov x0,#0 at 888.
- Regs: x19 ctx, x20 node, x21 cursor, x22 p, x23 b, x24 kind; x25 elem node / field base, x26 count, x27 cur ptr,
  x28 index / table start. Child slot at sp+96 (p), +104 (b), +112 (form). BLs at 536, 652, 772, 868 (target 0).
- COPY_OUT instances (ldr x9,[x21] .. ; 98 = start+40): 112..152, 228..268, 292..332, 692..732.
- Labels: 10=80, 20=156, 30=184, 31=212, 32=272, 34=372, 33=400, 40=420, 41=444, 42=480, 43=540, 45=548, 46=552,
  47=596, 48=656, 60=664, 65=736, 70=792, 71=808, 72=836, 90=888.
- Model: plain ldr/str have no alignment check (only SP alignment), so unaligned `str w12,[x27,x13]` is fine.
- Contract stack = 12*144; recursion needs spec with bound 144*levels (CallSiteEncodeLevels.encStack, encMeasure,
  encStack_call, enc_stack); x86 did the same with `withBound`, `shrink`, `equalAt_mono` (X86_64/MerkleRecBound.lean).
- Reference: EncodeCall.encode_call (still has hcb, hroom at 2026-12-03 23:40), encodeValue_iff_walk, fields_eq,
  elems_composite, elems_var, fixedPass, varPass (EncodeComposesBytes/Passes: holes = headZ).

## Dispatch map (ARM64 offsets)
56 cbz x9 ->80; 60/64 cmp x24,#9 b.eq ->420; 68 mov x23,x22; 72 add x22,#8; 76 b ->184.
80 ldr x10,[x20,#24]; 84 cbz x10 ->184; 88/92 eq 9 ->420; 96/100 eq 7 ->156; 104 mov x1,x22; 108 mov x2,x10; COPY 112; 152 b ->888.
156 ldr x11,[x20,#16]; 160..168 NODE x25; 172 ldr x26,[x20,#8]; 176 mov x27,x22; 180 b ->664.
184 ldr x11,[x22]; 188 add x27,x23,x11; 192 ldr x26,[x22,#8]; 196/200 ne 9 ->212; 204 mov x22,x27; 208 b ->420.
212/216 ne 4 ->272; 220 mov x1,x27; 224 mov x2,x26; COPY 228; 268 b ->888.
272/276 ne 6 ->400; 280 add x2,x26,#7; 284 lsr #3; 288 mov x1,x27; COPY 292; 332 ldr x11 write; 336 ldr x9,[x21];
  340 ands x10,x26,#7; 344 b.ne ->372; 348..368 push byte 1 (if write) ->888; 372..396 or bit into last byte ->888.
400 ldr x11,[x20,#16]; 404..412 NODE x25; 416 b ->664.
664 ldr x10,[x25,#24]; 668 cbz ->792; 672 ldr x11,[x25]; 676/680 hi 2 ->736; 684 madd x2,x26,x10,xzr; 688 mov x1,x27; COPY 692; 732 b ->888.
Cond lemmas: ssz_value_level.Mid eq_iff ne_iff hi_iff (subFlags).

## Plan
1. Step.lean: step lemmas over ssz_value_level.Ctx with encode Plain (o < 920, o%4=0), plus new forms.
2. Copy.lean: one COPY_OUT lemma for any start offset.
3. Blocks, loops, calls; then contract side.

## Run 2026-12-04 (second agent)
- Bits.lean: CurS (cursor + ctx.write facts at s), bitsTr, bits_tail (332..396 -> 888), bitlist_out (280..396 -> 888,
  needs hfit: count.toNat + 7 < 2^64). mone_last.
- SerArgs.lean (new): SerCode o p b n form (serCode504/620/740/836), serTr, SlotW, AtSer, slot_store, ser_args
  (the 8 words before each BL). Uses ssz_child_level.Step.step_str_sp.
- Shared tools to use (other agent, in MerkleRecBase/MerkleRecCall): Inner, Good (+append, of_callee), DWalk.permInv,
  local_call_walk, withStack, equalAt_lift (lift EqualAt from a smaller stack grant), MerkleRec.step_lcall
  (BL + callee as one Seg with Ctx kept; needs F only on Kept regs 18..29; W must hold callee writable and callee
  stack), MerkleRec.callee_adm (callee Admissible from caller's).
- Coordinator 2026-12-04: CallSiteEncodeChildLen.lean: call_len_pos (0 < encodedLength, needed for ChildSetup.slOut),
  call_pre_cb_pos, fixed_size (fixed child encodes to sszSize bytes: use for step bound child count), nest_pre_size,
  var_pre_size.
- Design decided: W := writable m a ∨ (stack e p ∧ ¬Within S0 96 p) (callee stack and our locals in W, saved regs
  not); F must exclude 30 for step_lcall (only Kept regs); induction with spec' := withStack spec (encStack ∘
  encMeasure) ["ssz_encode_value"], lift by equalAt_lift. Output invariant needs hole sets (machine does not write
  the 4-byte offset holes until patched).

## Milestone 2026-12-04 (machine side of every path done, all built, no sorry)
Files added (import chain Bits <- SerArgs <- Loop65 <- Loop70 <- Cont <- Cont2 <- Tail <- Call):
- Bits: CurS, bits_tail, bitlist_out (280..396 -> 888).
- SerArgs: SerCode, serTr, SlotW, AtSer, step_str_sp (encode copy), slot_store, ser_args.
- Loop65: KeptR, CallRes, bl536/652/772/868, comp_exit (736 -> 888), CompStep, comp_iter (736..788 -> 736,
  call as oracle `call : ∀ u, Ctx u → AtSer … → ∃ f evs, Seg u f (mkEvent sha (.bl blX) u :: evs) ∧ Ctx f ∧ CallRes ∧ Q`).
- Loop70: cs_iff, var_head (792..804 -> 808), var_test (808/812 -> 888 | 816), offTr, var_off (816..832 -> 836),
  VarStep, var_call (836..884 -> 808, oracle at 868).
- Cont: cont_head (420..440 -> 444), test28, p1_test (-> 548 | 452), p2_test (-> 888 | 560), p2_init (548),
  recAt, flag_test (452/560 + ldr flags + tbz: -> o+12 if bit0 set else d).
- Cont2: next28/next540 (-> 444)/next656 (-> 552), p1_hole (464..476 -> 540), FieldCode (fieldCode480/596),
  nodeTr, fieldP, fieldN, AtSerK, not_kept, field_child (480..536 / 596..652 incl. BL oracle -> o+60).
- Tail: S0, tail (888 + LEAVE + RET: Walk to s0.x30, Returned facts; needs F 18 = true, F 0 = false, frame
  [S0,S0+96) outside W), off2Tr, p2_off (572..592 -> 596).
- Call: ser_call = MerkleRec.step_lcall at an encode word (gives the oracle from EqualAt + Admissible + hW).
NEXT: (1) Entry: enter_seg at 0 from e.state (EnterReady), Ctx (enterState s0 144) F W with F = {18, 29} and
  W p := writable m a p ∨ (stack e p ∧ ¬Within (S0) 96 p); then pro (28..52) and dispatch (Disp/Leaf/Part).
  (2) Bounded spec: spec' := withStack EncodeValue.spec (fun m a => encStack (encMeasure m a)) ["ssz_encode_value"];
  IH gives EqualAt spec' at child env; callee_adm (MerkleRec) with k = 144, Bc = encStack(child levels) and
  encStack_call; then equalAt_lift to the contract.
  (3) Reference side per call: ChildSetup (CallSiteEncode.lean) at the call memory (slot = 3 writes at S0+96..),
  encode_call_* wrappers, call_len_pos for slOut. Loop invariants against elemPre / nestPre / fixedPre / varPre with
  output agreement except unpatched holes.
  (4) Good (footprint) for own events; steps bound (fixed_size gives child size >= 1 -> child count <= length).

## Milestone 2026-12-04 b (built, no sorry)
- Bound.lean: argList, machine (offset 0), levelStack (@[irreducible]! a reducible one made whnf evaluate the
  levels and time out), bspec := withStack spec levelStack ["ssz_encode_value"], bmachine, shrink_adm (generic B),
  equal_of_step: `spec.Equal .arm64 stB machine` from the induction step for bspec (EqualAt at entries of smaller
  encMeasure). So `equal` = equal_of_step stB step; what is left is `step`.
- Entry.lean: F18 (Ctx fixes X18 only), f18_kept, Wset e W0 := W0 ∨ (stack e ∧ ¬Within (S0) 96), enter (ENTER
  0..24 -> 28 with Ctx at enterState s0 144).
- Coordinator reference lemmas (namespace Ssz.Proofs.Reference.CallSite.EncodeChild):
  CallSiteEncodeChildReads2.lean (entry-only, InReads m a x n): ref_top_reads, ref_place_reads, part_byteList_reads,
  part_bitList_reads, elems_basic_reads, elems_comp_reads, elems_var_reads (header >= 8, body readable,
  walkFrom (k+1) = walkFrom k + u64At), fields_reads; helpers elems_kind, elem_node, field_node, entry_parts.
  CallSiteEncodeChildFields.lean: fields_count_entry, pass1_offset_entry ((fixedPre … k).size = fs[k].sszOffset),
  pass1_hole_entry (patch lands on the hole). CallSiteEncodeChildLen.lean: call_len_pos, call_pre_cb_pos, fixed_size.
## How `step` goes (plan)
1. s0 := e.state; EnterReady from Admissible (stackPerm, spAligned, room 144 ≤ levelStack since 1 ≤ levels).
2. Ctx (enterState s0 144) F18 (Wset e W0) with W0 = writable m a (as BitVec predicate); pro (28..52) with RdOk
   from readable bytes (slot 32, node 72) apart from Wset (dataApart/stackApart).
3. Case on encBody / dispatch (Disp, Leaf, Part, Copies, Bits): leaf paths end at 888 with CopyPost / bits facts;
   elems: label20/label33 -> label60 (664) -> packed_out | comp loop (Loop65) | var loop (Loop70);
   fields: label 40 (Cont, Cont2, Tail.p2_off).
4. Each BL: oracle from ser_call with callee EqualAt from the IH (encMeasure smaller: encode_call_* gives levels
   + 1 ≤ parent), Admissible from MerkleRec.callee_adm (k = 144, Bc = levelStack child; encStack_call;
   L = slot bytes S0+96..+24; hR from CallFacts readable ⊆ parent readable ∨ slot; hW from CallFacts writable),
   entry from encode_call_* with ChildSetup at the BL memory (slot = AtSer.mem writes; cursor HoldsU64 from the
   loop invariant; shared/span agree because Wset is apart from them).
5. Loop invariants: cursor = out + pre_k.size; in write mode memory at out + i equals pre_k[i] except unpatched
   holes; Good for events; steps.
6. tail -> Walk; exec_unique -> EqualAt; Guarantees: result via encodeValue_iff_walk, writes/reads via Good,
   unchanged via Ctx.same on Wset, stack via stackUse_le and Good.of_callee, steps via the chosen bound.

## Run 2026-12-04 (third agent): top-level plumbing + leaf path (all built, no sorry)
Import chain: Entry <- Done <- DoneEq <- Foot <- Rd <- Pro <- Cur <- CopyDone <- PLeaf.
- Done: wb m a (= encStep .. (encWalk .. fuelC) i s empty), stepBound m a := 128*(2*encMeasure*encodedLength+1),
  Done e m a u evs (Seg/Ctx from T0 = enterState e.state 144, pc 888, Good (R=readable,W=writable,names,levelStack),
  cur HoldsU64, out HoldsBytes, len evs+15 <= stepBound), lv_pos, stack144, enc_walk, len_eq.
- DoneEq: Adm e m a (bspec admissible), in_frame, ready, low0, good_enter, good_tail, walk_eq,
  **equalAt_of_done** (he) (adm) (∃ u evs, Done e m a u evs) : EqualAt bspec stepBound bmachine e m a.
  => step := fun e m a he adm IH => equalAt_of_done he adm (body); body is what is left.
- Foot: ok_pev ok_rd ok_wr ok_bev, byteTr_ok, copyTr_ok (OwnOk for events; use good_of_own).
- Rd: T0, WS, RdV (shared|slot|span), rdv_not_w, rdv_cursor, read8_T0', rd64_T0, rdok, rd_val0, rd_fp, rd3.
- Pro: GoodE, At e m a u evs (seg/ctx/good/x19..x21), At.ext, x0..x3_T0, node_of, node_bytes, node_rdv, ofNat_add,
  low0', **pro_at** (ENTER+prologue -> 56 with x22/x23/x9 slot fields, x24 kind).
- Cur: Kc Xc Oc wrc, out_T0, wr_T0, wr_ne (wrc≠0 ↔ writes), curS, out_bytes, srcOk.
- CopyDone: holdsU64_of, val8, done_copy (At + Seg + CopyPost + wb = bytesAt -> Done), cur_w, ctxw_fp, copy_fp.
- PLeaf: nd, leaf_mem, node_some, place_span, lt64, nd_lt, nfld, steps_ge (256 len + 128 <= stepBound),
  wb_leaf, **leaf_done** (form place, ssz_size≠0, not container/vector) -> ∃ u evs, Done.
Step-count plan: own constant ≤ 113 plus 256*L per byte of encoding; child call ≤ 128(2(L-1)len_c+1)+~20 ≤ 256 L len_c
  when len_c ≥ 1 (fixed child); var children carry 4 offset bytes each.
- Part30 (built): cw, J40/J60/JBits (continuations as Props), span_rdv, allValid, slotValid, partRef_rdv, wb_part,
  body_part, wb_bytes, nodes_T0, naddr, CopyPost.mem_eq, **part_done** (label 30 + ByteList copy; other kinds forwarded).
- Body (built): good_pevs, slot_lt, **body** (he A j40 jb j60 : ∃ u evs, Done) — all of the dispatch.
- PBits: bits_done : JBits e m a (BitList path). shl1, md_size, bit_fit (count+7<2^64), wb_bits, not_k, out_pos,
  bitsTr_ok, bitsTr_length.
- CallAt (built, no sorry): IHyp m a, slA e (= T0.sp + 0x60), name0, apart_of_sep, keep_T0, T0_sp, slot_stack,
  args_at, adm_at, **call_at** (one child call at a BL from IH: Seg/Ctx/CallRes/GoodE/steps ≤ 128(2(L-1)cb+1)/
  walk = pre ++ cb/room/cursor/bytes/unchanged). TRAP: `by simp [argList]` for argList length made kernel deep
  recursion; use `Nat.le_of_ble_eq_true rfl`.
Remaining for `step`: J60 (packed copy 684, composite loop 736 via comp_iter+call_at, var loop 792 via Loop70+call_at),
  J40 (container passes via Cont/Cont2/Tail.p2_off + call_at); then step := equalAt_of_done he adm (body he A j40 (bits_done he A) j60).
- J40/J60/JComp/JVar now also take `u.mem = (T0 e).mem`; J60/JComp/JVar take `c < 2^64`.
- PElems (built): JComp, JVar defs, elem_lt, efld, erec, wb_packed, **elems_done : JComp → JVar → J60** (packed copy done).
- LoopH (built): holds_append, holds_congr, u64_congr, tgt_bl, slot_byte, slotW0, slot_ser, ser_same, serTr_ok.
- CallAt: call_at now also outputs `encodeValue (descriptorAt m a.desc) m j t = .ok cb`.
- PComp/PComp2/PComp3 (built): ePre, CInv, ePre_succ, old_bytes, cur_ser, comp_step, comp_all, wb_comp,
  **comp_jc : JComp e m a** (composite loop with child calls, from IHyp).
Remaining: JVar (Loop70: var_head, var_test, var_off, var_call; invariant must carry unpatched offset holes),
  J40 (container passes), then the `step`/`equal` assembly.
- OutH (built): OutH (output with holes), outH_holds/congr/append/patch, patch_get, w32_out, w32_byte.
- PVar..PVar5 (built): nB, nP, VInv, nB_size, nP_eq, nB_succ, nP_size, out_i, outH_call, shl2, rd_cur, wb_var,
  table_le, within_out, var_step, var_all, **var_jv : JVar e m a**.
Remaining: J40 (container passes) and the step/equal assembly:
  step e m a he adm ih := equalAt_of_done he adm (body he A j40 (bits_done he A) (elems_done he A (comp_jc he A ih) (var_jv he A ih)))
- Container (in progress): Fld (built: fsl, lsb0, fsl_len, fsl_get, frec, fields_T0, rec_eq), Cont1 (built: fP vB vP,
  rr Rs H1 H2, outH_ext, outH_mono, Rs_succ, Rs_le, fP_succ, vB_succ, vB_zero, vP_eq, wb_fields, fixed_le),
  Cont3 (built: F25, P1, fP_le, recAt_eq, fval, fvar_lsb), Cont4 (p1_step; fixed branch text in enc/fixed.txt),
  Cont5 (p1_all, p1_done, P2, vB_ge), Cont6 (p2_step; var branch text in enc/p2var.txt), Cont7 (p2_all, p2_exit,
  cont_j40), Equal (step, equal). TRAP: write `(fsl m a)[k]'hk` (get_elem_tactic on fsl times out).
