# encode/serialize RISC-V handoff (run 2026-12-03 late)

Build: scratchpad/agent-riscv64/bl.sh <Module after SszProofs.RISCV64.> (log bl.log). One build at a time.
Register: scratchpad/agent-riscv64/reg.py "imports,comma" "theorems,comma" (appends to Axioms.lean and CheckRISCV64.lean).

## Task 1 DONE
- ssz_value_level/Example.lean: nonvacuous (Boolean node, PLACE slot, true zero table at B+0x10000 via zeroTable_of_bits).
- ssz_child_level/Example.lean: nonvacuous (container with one Boolean field; level = valueLevel by decide +kernel).
- Registered in Axioms.lean, CheckRISCV64.lean (lake build CheckRISCV64 passes, standard axioms), scope.json `also`.

## Findings sent to coordinator
- Stack: uniform bound 1728 fails for the recursive callee (its region at sp-144 goes below the caller's). Plan: induction on B with 144*levels <= B <= 1728 (`EncAt` in ssz_encode_value/Spec.lean). Coordinator agrees; contract gets a levels <= 12 entry conjunct (reference agent).
- Misaligned sw blocker: FIXED in assembly (STORE32 bytes) at 23:15; listings regenerated. Offsets now: serialize_size 0x330, serialize 0x400, zeroTable 0x1c60, sha 0x2480.

## ssz_encode_value/Spec.lean BUILT
- args, bound 1728, machineB B, AdmB, levels (CallSiteMeasure.levelsOf), stepsFor len lv = 256*(len+1)*3^lv, stepBound,
  pubRead (desc, ctx 64, slot 32, cursor 16, slotSpan), TraceAt, EncAt B m a := EqualAt ∧ TraceAt, EncAll, levelsOf_same.

## ssz_serialize_size (plan: equal_of (hE : EncAll) then plug encode)
- BUILT: Facts (args, bound 1872, Adm, Q, Tr, nOff/rootI/fOff/scr/nd/nScr/nSsz, ReadOk, ldOk, read_low, Facts),
  Ops2 (VL2.pureP, auipcR, sltiuR), Pre (Pub, pubOf, Good, RQ, q1, q2, RunG, imgS/addrEqS macros, desc_facts, rd_*, enterRun,
  InFrame, away_frame), Head (0x330->0x36a, viewC), Ctx (0x36e->0x3d2: Wc = enter ++ scrW ++ slotW, viewJ; nscr_ge, away_scr,
  st_scr, st_loc), Fin (jmp, Seg.reauth, finSmall from 0x3e2, finOk from 0x3d6).
- Traps: `rw [← BitVec.ofNat_add]` fails on literals: use addrEqS. Load values: v.trans (congrArg (BitVec.ofNat 64) V.x).
  Chains: openers = elements - 1. RunG.ofQ step bound `(by decide)` not le_refl. Give (base := base) on first q of a chain.
- NEXT: Call.lean (callee adm for encode machineB 1728 at jal 0x3d2, call memory mc, StackSetup via CallSite.EncodeTop),
  Main.lean (whole run, equal_of with hypothesis EncAll, public_trace_of).
- BUILT also: CallMem (WL, mcOf, read64_entry, CallFacts, mc_outside, scrN/slotN normal forms, WL_eq, mc_u64),
  CallWords (WordFacts/wordFacts, ap_ss/ap_kk/ap_sk, w_nodes w_fields w_write w_sha w_sha0..2 w_zero w_p w_b w_form w_cur).
- Coordinator: MachineL.Admissible.dataApart will be weakened to writable-only (zero table lives in the image). Callee adm
  needs only the writable part then. Trap: macro hygiene breaks rcases `rfl`/names inside macros; use simp with
  List.forall_mem_cons and `refine ⟨_, ?_, ?_, rfl⟩ <;> decide`.
- NEXT: Setup.lean: StackSetup m (mcOf ..) type value scratch size 8 sl c (sl = (P.sp - 144).toNat, c = sl + 32),
  then serializeSize_call; ZeroTable at image (zeroTable_of_bytes + Loaded); callee Admissible (bound 1728).
- MachineL.dataApart is now writable-only (repair agent did it). Use `g.adm.dataApart p (hw : writable ..)`.
- BUILT: Setup.lean (apart_of_bytes, slN, loc_stack, zero table in image: zt_mem/zt_size/zt_bytes/zt_holds/zt_image,
  no_lt, fo_lt, stk_iff, mc_eq, loc_apart, within_sub, `setup : StackSetup m (mcOf ..) type value scratch size 8 (slN P) (slN P + 32)`).
- Plan for Main (serialize_size): callee adm (encode machineB 1728, sp' = P.sp-144, args [sc+96, ndP, slN, slN+32]);
  eq from hE : EncAll at mc with levels bound (levelsOf_same + DescriptorValid root levels ≤ 12, nodeIndex_nodeAddr);
  LocalCallL.call; callee result via serializeSize_call (HoldsU64 c bytes.size); finOk (sz = ofN size, s4 restored);
  Guarantees: result via EncodeComposes.serializeSize_iff_walk + encodeComposes; reads via encodeTop_call part 3;
  stepBound m a := 100 + stepsFor (lenTop m a) (lvTop m a) (lenTop: encodeValue size at root/topSlot).
- BUILT: Callee.lean (calleeA, CalleeFacts, `callee`: entry/result/reads/writes at mc via encodeTop_call),
  CallAdm.lean (jalOp, jal_* generic in rel (concrete rfl times out), argRegs4, nd_lt, nodeAddr_eq, `callee_adm` bound 1728),
  ToCall.lean (tk_ltu, okRun 0x330->0x3d2 (64), smallRun 0x330->0x3e2 (24), known0, st0). No sorry.
- NEXT: Whole.lean (runOk: call via LocalCallL.call with eq from EncAll, finOk; runSmall via finSmall), Main.lean (equal_of).
- BUILT: Fin (finSmall/finOk now also give "other registers unchanged"), Small.lean (aligned_ret, Ends, saved_regs,
  runSmall), Ok.lean so far (lenTop, lvTop, callee_name, sep_of, lv_eq, mc_slot). NEXT in Ok.lean: runOk, then Main.
## MILESTONE: ssz_serialize_size.equal_of BUILT (no sorry)
- Main.lean: stepBound m a = 83 + stepsFor (lenTop m a) (lvTop m a); machine (MachineL, bound 1872);
  `equal_of (hE : ssz_encode_value.EncAll) : spec.Equal .riscv64 stepBound machine`. All Guarantees fields.
- Ok.lean runOk (call via LocalCallL.call, callee_adm, CF) and Small.lean runSmall.
- Not yet: public_trace (needs TraceAt from EncAll, RunG accesses are uniform already for okRun/smallRun),
  non-vacuity example, registration (Axioms/Check/scope).

## Encode plan (next run) — reference lemmas landed (coordinator 2026-12-04)
- Use Reference/CallSiteEncodeChild{Rel,Kids,Read,Main,Slot,Call}.lean: encBody, EncCall (elemFixed/elemVar/fieldFixed/fieldVar
  with elemPre/nestPre/fixedPre/varPre), encode_call_child + wrappers encode_call_elem_fixed/_var, encode_call_field_fixed/_var
  (child encoding cb, pre.size + cb.size ≤ parent length, walk state pre ++ cb, fewer levels, CallFacts).
  Recursion bounds: CallSiteEncodeLevels.lean (encMeasure, encStack l = 144 l, encStack_call, enc_stack).
- Statement: EncAll in ssz_encode_value/Spec.lean (bound-indexed). Check whether the reference's step bound differs from stepsFor;
  if so change stepsFor (serialize_size Main uses it only through stepBound/EncAll; adjust the `83 +` sum).
- Machine side needed: memory invariant St with abstract memory (callee changes memory): pc, Auth, regs, cursor value,
  output bytes written (write mode), entry bytes elsewhere; loops: COPY_OUT byte loop (write mode), elements (fixed/var),
  container passes 1 and 2; STORE32 4 sb; bitlist delimiter; LEAVE. Each call: LocalCallL.call with IH (EncAt (B-144)).
- serialize (ssz_serialize/): same as serialize_size plus header + write pass: reuse serialize_size files as template
  (Facts..Fin) with listing at 0x400; call-site lemmas EncodeTop.serialize_measure / serialize_write.

## Run 2026-12-04 (encode machine proof) — progress
- Build: enc.sh <Module> (log enc.log; bl.log belongs to the other agent).
- Spec.lean pubRead narrowed: ctx 24, slot 24, cursor 8 (callers write only those words; slot word 3 and cursor word 2
  on a caller's stack are garbage, so the recursion and serialize_size need this).
- BUILT ssz_encode_value/Run.lean: namespace E: St (pc, auth, known view R, memory predicate M), Run (Seg + St),
  trans/refl/mono/cast; per-instruction: plain (generic), pure, control, addi li add mv sub orR andi slli srli sll mul,
  brT brF jump, ld lbu sd sdZ sb (stores take hm : ∀ mem, M mem → M' (write ..)).
- BUILT Base.lean: Call (base sp B m a), Good C e m' (base sp ref ent adm agree hB), Q, RunG (∃ A n cs, n ≤ c,
  cs all "ssz_encode_value", ∀ e m' Good → E.Run ∧ Q) + trans le mono ofRun cases; Good.desc same sameBytes u64 idx
  sref outEq ctxW wrEq slotAgree spanEq encEq lenEq rd (pub → readable m').
- BUILT Inv.lean: Inv C e m' W H mem (fr, le, cur, ob (write mode bytes of W outside holes H), rest);
  read64_of, Inv.pub/pub64/cur64, Good.notStack/curW/outW/pubApart/outLen/curFit/curByte/outCur/outByte/stackSlot,
  Inv.stStack (8 stack bytes off the frame slots), Inv.stCur (W→W', H→H'), Inv.stOut (sb byte i of W, H minus i).
- Plan: views in reference (C.m) values so A is uniform; m'-walk = m-walk needs a prefix frame lemma (TraceAt only).
- BUILT Acc.lean (Q and permission per access kind: qRead canR qCurR/W canRCur/WCur curAl outIn qOut qOutR canWOut
  canROut qStack canR/WStack; back/back' for backward offsets), G.lean (each instruction as a RunG block; end offset N'
  with autoParam `N + k = N'` by omega: give (N' := ..) on the LAST block of a chain), Copy.lean (CopyAt N = listed
  facts of COPY_OUT at N; copy_loop; copy_out: RunG N R (Inv W H) (N+0x26) R' (Inv (W ++ bytesAt src len) H)
  (copySteps wr len), needs R 0/9/19/11/12, R 28 = none, R' ⊆ R minus 5 6 7 11 12 28; ctx_facts ctx_pub wr_val cur_al).
- TRAPS: (1) addrEq (omega) on a large literal like 0xffff...f0 makes the KERNEL recurse deeply: use back'/dec forms.
  (2) a RunG.trans chain deeper than ~6 makes the kernel recurse deeply: split into `have S1 := ...; have S2 := ...`
  (S2's first block needs (C := C) (R := ..) (M := ..)). (3) view weakening: split_ifs + simp_all [Nat.add_assoc].
- BUILT Ref.lean (PubNc, span_nc inSpan_pub desc_nc slot_nc node_nc field_nc node_eq ctx_tables; obtain on entry needs
  `id he`; file needs maxHeartbeats 2000000), Head.lean (view0 view1 mem0, inv_enter, enterG: RunG 0 → 0x18, 12 steps),
  Ldp.lean (G.ldp: load of a PubNc u64), Disp.lean (coreL, view2, headG: 0x18 → 0x30, 8 steps; node_al slot_al).
- Reference lemmas available (coordinator): CallSiteEncodeChildReads(2).lean (InSpan facts per body), ChildFields
  (pass1_offset, pass1_hole, fields_count), ChildLen (call_len_pos, fixed_size, nest_pre_size, var_pre_size).
- NEXT: Slot.lean (SER_CHILD stores, SlotM), Call.lean (jal + callee via LocalCallL.call, IH, TraceAt by classical
  witness run), STORE32, bodies, LEAVE, assembly.
## MILESTONE: recursive call block BUILT (no sorry)
- RunG changed: its footprint clause now takes a start state (∀ s, Placed → St → ∀ x ∈ A, Q); ofRun unchanged.
- G.ld/sd/sdZ alignment hypotheses are now under Good.
- Slot.lean: Call.spc, CallAt N rp rb rn fm rel (listed SER_CHILD), SlotM, callView, slotG (N → N+16, 8 steps),
  stSlot/qSlot/cwSlot/off3.
- CallSet.lean: Call.sl, apart_of, near32, u64_word, Good.slFacts/keep/cbig/setup (ChildSetup, needs 0 < len via
  call_len_pos)/callFacts (child_walk at C.m + transport to m', encode_call at m').
- CallAdm.lean: jal_mem/pc/reg, argRegs4, Good.imgByte/calleeStack/calleeAdm. CallEnd.lean: Good.calleeLen/calleeW/
  afterCall (Inv (W ++ cb) H)/calleeQ. CallRun.lean: IHyp C, callee_name, KeepReg, Good.caEq/nodeLt/oneCall,
  bytes_of_read64, read64_of_u64, callMemFacts, callAgree (two call memories agree on child's pubRead).
- CallG.lean: cbLen, callG: RunG (N) R (SlotM W H t.p t.b (ofN t.form)) (N+4) R' (Inv (encWalk .. j t W) H)
  (1 + stepsFor (cbLen C j t) (levelsOf D j)); uniform trace by classical witness + IH TraceAt.
- NEXT: STORE32 (Store32.lean), loops (65 fixed elems, 70 var elems, 40 pass1/pass2), part dispatch, bitlist delim,
  LEAVE, Main (EncAll by induction on levels, equal, public_trace), step bound arithmetic.
- BUILT Ser.lean (keepV, keepV_of, keepV_sub, serG = slotG ++ callG: RunG N R (Inv W H) (N+20) (keepV R)
  (Inv (encWalk .. j t W) H) (9 + stepsFor ..)), Elems65.lean (elem_lt, nodeAddr_al, elemPre_succ, call65, view65,
  steps65, loop65: whole label 65 loop 0x28a → 0x310 by induction), Store32.lean (patch_in/out, byte_u32, Inv.patch,
  St32At, store32: Inv (patchOffset W at_ v) H → holes minus [at_, at_+4)).
- View weakening into a regsOf list: `unfold viewX coreL; wk` works on upd/keepV chains.
- BUILT Elems70.lean (nestBefore_succ, nestPre_eq, nestBefore_ge, call72, st72, view70, holes70, W70, step70,
  ofN_sub_add, ofN_shl2, geu_false/true, iter70w, iter70m), Elems70b.lean (view60 = core + 23 ne, 24 c, 25 a;
  W70_zero, steps70, loop70, body70: RunG 0x2ac view60 (Inv empty ⊥) 0x310 view70 c (Inv (W70 c) ⊥)).
- NEXT: Elems60.lean (0x24a dispatch: basic copy at 0x262 via copy_out, comp → loop65 at 0x28a, var → body70),
  then fields passes (label 40), part (label 30), vector (20), leaf (10), bitlist delimiter, LEAVE, Main.
- BUILT Elems60.lean (Wfin C := encStep .. i s empty; fin_ok: encodeValue = .ok Wfin; len_fin; viewEnd = core;
  copy60; steps60; regsOf_cases; body60: RunG 0x24a view60 (Inv empty ⊥) 0x310 viewEnd (Inv Wfin ⊥) (steps60),
  hypotheses hb : encBody = .elems e0 c a, c < 2^64). Label 60 is DONE (basic, comp, var).
- NEXT: fields (label 40: Fields1 pass 1, Fields2 pass 2), part (30), vector (20), leaf (10), head dispatch, LEAVE.
  Fields facts: pass1_offset(_entry), pass1_hole(_entry), fields_count(_entry), fields_reads, field_node.
- BUILT Fields1.lean (fsOf FW fld fa0 holes1 viewP1 fld_eq fld_rec fieldAddr_k ofN_shl5 andi1), Fields1b.lean
  (fixedPre_succ, viewP1a, call1b6, fields_facts, p1pre 0x17a→0x18e), Fields1c.lean (P1, step1, P1_le, iterP1: one
  field of pass 1, var and fixed). TRAPS: never project `href.1.1.2...` (whnf timeout): `obtain ⟨hdv, hsv, -, -⟩ :=
  entry_parts href`; type ascriptions mixing D/descriptorAt/fsOf forms can time out: use Nat.lt_of_le_of_lt etc.;
  `rw [..] at S` on a big RunG can time out: shape values instead; `simp (config := {decide := true})` lookups must
  be followed by rfl when the value is not literally equal.
- NEXT: pass 2 (Fields2a: p2pre + fixed iteration; Fields2b: var iteration write/measure with STORE32 at 0x1fe,
  call at 0x232), Fields.lean (setup 0x162..0x178, loops, 0x1ce transition, exit).
- BUILT Fields2a (P2, holes2, step2, varBefore_succ, call232, st1fe, foldl_take_le, P2_le, P2_ge, p2pre),
  Fields2b (iterP2fix), Fields2c (viewP2t as list view, varPre_eq, p2tail 0x21a→0x1d0), Fields2d (iterP2var write and
  measure). iterP1/iterP2fix/iterP2var now take {n} (hn : (fsOf C).length = n) (views with n: big terms like
  (fsOf C).length inside views/values cause whnf timeouts).
- IN PROGRESS Fields.lean: view40, stepsP1/P2, steps40, loopP1, loopP2 (with n), body40 (setup 0x162..0x178).
- REMAINING machine parts: Dispatch from 0x30 (form/ssz/kind branches), Part body 0x96 (container → body40 with
  v = b + partOffset r; bytelist copy at 0xb6; bitlist copy at 0xec + delimiter 0x112..0x14c (needs Inv lemma for
  W.set! / push byte); elems 0x14e → body60), Vector 0x7c → body60, Leaf 0x50 copy at 0x54, li a0 + LEAVE
  (FrameMacros.leave → Done), Main (master run, EqualAt, TraceAt, EncAll by induction on levels), step bound arith.
- BUILT Fields.lean (view40, stepsP1/P2, steps40, loopP1/loopP2 with {n} (hn : (fsOf C).length = n),
  body40: RunG 0x162 (view40 v) (Inv empty ⊥) 0x310 viewEnd (Inv Wfin ⊥) (steps40 C v)). Label 40 DONE.
- WRITTEN Leave.lean (listed_leave, aligned_ret, Ends, saved_regs, finish: from 0x310 St (viewEnd, Inv) to Done
  with fetch 0x310 :: leaveAcc C.base 0x312 C.sp, 14 steps, a0 = 0, Ends e t, t.mem = s.mem) — build pending
  (whole chain was rebuilding because an upstream file changed).
- WRITTEN Delim.lean (setb_size, setb_get, Inv.stSet, Inv.resize) — not built yet.
- Bitlist count bound: MerkleWalkBits.bitList_level_le + partLevel_bitList_length + CallSiteEncodeChildReads.part_level
  give count ≤ n.length ≤ 2^64 - 8 (BitLengthFits).
- NEXT: Part.lean (0x96: offset/count, container → body40 (v = b + off), bytelist copy 0xb6, bitlist copy 0xec +
  delimiter, elems 0x14e → body60), Body.lean (0x30 dispatch incl. vector 0x7c → body60 and leaf 0x50 copy 0x54:
  leaf bytes InSpan via packed_in since valueLevel = packedLevel p ssz), Main.lean, step arithmetic.
- 2026-12-04 BUILT Leave.lean (finish), Delim.lean (delim_byte, andi7, push_get, push_last, viewD = core + 24 cnt,
  delimSteps, delimG: RunG 0x112 viewD (Inv W ⊥) 0x310 viewEnd (Inv (markDelimiter W cnt) ⊥) (delimSteps w cnt)),
  PartFacts.lean (part_walk, part_al, bit_count, leaf_facts), Part.lean (viewPart = core + 20 r, 21 b, 22 kind;
  stepsPart; copyB6, copyEC, srl3, kind_word, elem_word, keepEnd, keepD; partG: RunG 0x96 → 0x310 Wfin),
  Body.lean (tk_eq, nt_eq, ssz_word, len_word, stepsBody, copy54; bodyG: RunG 0x30 view2 (Inv empty ⊥) 0x310
  viewEnd (Inv Wfin ⊥) (stepsBody C), needs IH hBl hBb href). ALL machine blocks DONE.
- TRAP: chains `((A.trans B).trans C)`: n trans need n-1 opening parens; brF/ldp/li at chain end need (N' := ..).
- NEXT: Main.lean: enterG + headG + bodyG + finish → EncAt; EncAll by induction; step bound arithmetic.
- 2026-12-04 BUILT Main.lean (levels_pos, levels_le, known0, finQ, wholeG, doneG, encAt, encAll, equal,
  public_trace) on top of Steps.lean, which still has ONE sorry: steps_ok (href) : 34 + stepsBody C ≤ stepBound.
  Everything else in ssz_encode_value is sorry free.
- NEXT: prove steps_ok (Steps.lean). Plan: per child cost K + stepsFor(s_j, l_j) with l_j + 1 ≤ lv; fixed children
  s_j ≥ 1 (fixed_size); var children own 4 offset bytes; sum of child sizes + offsets ≤ len; then
  ≤ 256 * 3^lv * (len + 1).
- 2026-12-04 WRITTEN Steps.lean in full (U C = 256*3^(levels-1); sum_le/sum_tele/sum_add/sum_mul/sum_const;
  bound_U, U_ge, child_le, child_fix, child_var; comp_le, var_le, steps60_le (BUILT); P2_ge', P2_zero, P2_fin,
  fields_le, steps40_le, copy_le, stepsPart_le, stepsBody_le, steps_ok (last build blocked: upstream Reference
  CallSiteEncodeLevels / FrameContractCodec broken by a DecodeValue contract change, not ours). levels_pos moved
  from Main to Steps. Main.lean BUILT earlier against the sorry version; rebuild after upstream fix.
- WRITTEN ssz_serialize_size/Equal.lean: equal := equal_of ssz_encode_value.encAll (not built yet).
- Registration TODO after builds: reg.py "SszProofs.RISCV64.ssz_encode_value.Main,SszProofs.RISCV64.ssz_serialize_size.Equal"
  "Ssz.RISCV64.ssz_encode_value.equal,Ssz.RISCV64.ssz_encode_value.public_trace,Ssz.RISCV64.ssz_encode_value.encAll,Ssz.RISCV64.ssz_serialize_size.equal";
  scope.json entries for ssz_encode_value (status proved) and ssz_serialize_size (equal proved; public_trace open).
- serialize_size public_trace plan: Pub equal for both runs (readable bytes); small case from smallRun (uniform A);
  ok case needs runOk refactor exposing A1 ++ fetch :: callee trace ++ finAcc; callee trace equal by
  EncAt.2 (TraceAt) at base, spc P, mcOf agreeing on callee pubRead (scr/slot words same values, other bytes = m).
- ssz_serialize: folder has only Listed/Static; whole proof from the serialize_size template still to do.
