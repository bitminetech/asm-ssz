# ARM64 ssz_decode_value handoff
Build one module: scratchpad/agent-arm64/dec/b.sh ssz_decode_value.<Module> (log dec/build.log). One build at a time.
Listing: dec/list.txt (pretty, with branch targets), dec/d2.out (raw repr), dec/dump.lean (generator), dec/gen.py (Code files).
Text offset 1504, 2036 bytes, RET at 3536, no relocations. Frame ENTER 96 = 192 bytes. All six BLs target 1504.

## Files (lean/Proofs/SszProofs/ARM64/ssz_decode_value/), import chain, all built, no sorry
Code (i1504..i2524, plain_words, plain_at) <- Code2 (i2528..i3536) <- Step (copy of encode Step, Plain := 1504 <= o < 3540,
o%4=0; exec lemmas from ssz_encode_value.Exec opened by name) <- Step2 (copy of encode Step2).
Bound (independent): argList, machine (offset 1504), rank m a = decRank (D) (nodeIndex) (slotRef), levelStack
  (@[irreducible], = rank*192 by levelStack_eq), bspec = withStack spec levelStack ["ssz_decode_value"], bmachine,
  levelStack_le (<= 4608 via dv_stack_spec), shrink_adm, Step stB (the induction step as a Prop),
  **equal_of_step stB (step : Step stB) : spec.Equal .arm64 stB machine**.
Frame (Step2+Bound+MerkleRecGood): enter_code (1504,192), leave_code (3512,192), F18, S0 s0 = s0.sp - 192, Wset e W0,
  enter, step_stp, step_ldp (any two free regs), pairEv = MerkleRec.pairEv.
Tail: leave_tail (3512 -> ret, X0 kept), tail_ok (3380 movz, 3384 b, leave; X0 = 0), tail_err (3504 ldp sp+128,
  3508 stp [x21], leave; memory = cursor rewritten from the saved copy, X0 kept).
Done: wv m a (@[irreducible] walk verdict decWalk .. valueFuel .. <pos,next,[]>), result_ok, result_err
  (via DecodeEntry3.decodeValue_link_entry), Adm, rank_pos, stack192, in_frame, frame_k, within_frame, ready, low0,
  frame_pair, good_enter, good_leave, good_ok, cur_within, good_err, DoneOk (state at 3380), DoneErr (state at 3504,
  X0 = c, X21 = cursor, saved 16 bytes at S0+128 = m cursor bytes), Done = ok-end or err-end.
DoneEq: restore, frame_rd_u, cur_wr_u, equalAt_of_walk, **equalAt_of_done stB he adm (d : Done e m a stB) : EqualAt**.
Close: IHyp stB m a, Body stB (∀ e m a, entry → admissible → IHyp → Done), step_of_body,
  **equal_of_body stB (hb : Body stB) : spec.Equal .arm64 stB machine**.  => ALL that is left is `Body stB` + a stB.
SpSteps: step_str_sp, step_ldr_sp (copies of MerkleRecStep2), step_ld (RdOk load; RdOk from ssz_value_level.Lv).
Pro: copy16, proTr, ProOut, pro (1532..1576 -> 1580: regs, saved cursor at sp+128, p at sp+144, form at sp+152, same).
  NOT BUILT YET (written, no sorry): Pro.lean and Refuse.lean (refusals table, refusal_code, refuse, refuse_unordered).
  Their build was blocked at 03:00 2026-12-04 by an upstream break: Reference/DecodeEntry2Links.lean lines 40, 52
  (`hvf` now a conjunction after the ssz_deserialize / ssz_deserialize_size contracts changed at 02:57; another
  agent's edit). FIRST STEP next run: b.sh ssz_decode_value.Refuse (builds Pro too) and fix any errors.
  Everything up to Close and SpSteps built before that change; Done imports DecodeEntry3, so it rebuilds only
  after the reference side is repaired.

## Path map (offsets; asm label in brackets; walk = Reference/DecodeWalk.lean decStep and helpers)
Prologue 1504..1528 ENTER 96. 1532 x19=ctx, 1536 x20=node, 1540 x21=cursor, 1544 ldp x9,x10,[x3] (cursor 16 B),
  1548 stp x9,x10,[sp,#128] (cursor copy for rollback), 1552 x22=slot.p, 1556 x23=slot.b, 1560 x9=slot.form,
  1564 x25=slot.scope, 1568 str x22 [sp,#144], 1572 str x9 [sp,#152], 1576 x24=node.kind, 1580 cbz x9 -> 1616.
Form != PLACE (decStep `s.form ≠ formPlace`): 1584 x10=node.value_fixed, 1588 add, 1592 str cursor.next := p+vf (both
  modes), 1596/1600 kind==9 -> 2320 [40] (decFields at p); else 1604 x23=p, 1608 x22=p+8, 1612 b 1872 [30] (decPart at p+8, b=p).
Form PLACE: 1616 x10=ssz_size, 1620 cbz -> 1872 [30] (decPart at p, b); 1624/1628 kind 9 -> 2320 [40];
  1632/1636 kind 7 (vector) -> 1772 [20]; else leaf [10] decLeaf:
  1640/1644 scope != ssz -> 3388 SCOPE(2); 1648 x11=pos, 1652 x12=pos+ssz, 1656 x13=ctx.end, 1660/1664 hi -> 3396 TRUNCATED(5);
  1668/1672 kind != 2 (bool) -> 1692; 1676 ldrb, 1680/1684 > 1 -> 3404 NOT_A_BIT(16); 1688 b 1724.
  1692/1696 kind != 5 (bitvector) -> 1724; 1700 x14=length, 1704 ands #7, 1708 eq -> 1724; 1712 ldurb [x12,#-1],
  1716 lsrv w, 1720 cbnz -> 3412 PADDING_BITS(15).
  1724 str cursor.pos := x12; COPY_IN 1728..1764 (ldr ctx.write 1728, cbz 1732 -> 1768; byte loop 1748..1764); 1768 b 3344.
[20] fixed vector 1772/1776 scope != ssz -> 3388 SCOPE; 1780..1792 NODE x26=element; 1796 x27=length; 1800 x28=p;
  loop 1804 cbz x27 -> 3344; 1808 x24=elem.ssz; DE_CHILD 1812..1848 (slot p=x28,b=x23,form 0,scope x24; BL 1848);
  1852 cbnz x0 -> 3504; 1856 x10=elem.mem_size, 1860 x28+=, 1864 x27-=1, 1868 b 1804. (decFixedEntries)
[30] decPart, record x22 = PartRef, x23 = b: 1872/1876 kind != 9 -> 1956 [31];
  container: 1880 x26=cursor.next; DE_CHILD 1884..1920 (p=b=x26, form 1, scope x25; BL 1920); 1924 cbnz -> 3504;
  1928 x27=1; WRITE_PARTREF 1932..1948 (ctx.write; str next-b at x22, str 1 at x22+8); 1952 b 3344.
[31] ByteList 1956/1960 kind != 4 -> 2088 [33]; 1964 x10=length; 1968/1972 scope > length -> 3420 LIMIT(17);
  1976 x11=pos, 1980 x12=pos+scope, 1984 end, 1988/1992 hi -> 3396 TRUNCATED; 1996 str pos; 2000 x26=next;
  WRITE_PARTREF 2004..2020; COPY_IN 2024..2060 (dst x26, src x11, len x25); ROUND8 2064..2072; 2076 add; 2080 str next; 2084 b 3344.
[33] BitList 2088/2092 kind != 6 -> 2808 [50]; 2096..2112 pos+scope > end -> 3396 TRUNCATED; 2116 cbz scope -> 3428
  EMPTY_ENCODING(12); 2120 ldurb last; 2124 cbnz -> 2152 [35]; zero scan [34] 2128..2148: x15=pos; 2132/2136 hs -> 3436
  NO_DELIMITER(13); 2140 ldrb post; 2144 cbz -> 2132; 2148 b 3444 TRAILING_ZEROS(14).
  [35] 2152 clz w, 2156 movz32 31, 2160 sub w (x24 = d), 2164 sub, 2168 add lsl 3 (x26 = bits); 2172 length; 2176/2180 hi
  -> 3420 LIMIT; 2184 str pos; 2188 add 7, 2192 lsr 3 (UBFM; x27 = data); 2196 x28=next; WRITE_PARTREF 2200..2216;
  COPY_IN 2220..2256; 2260 cbz x24 -> 2296; 2264 ctx.write, 2268 cbz -> 2296; 2272..2292 clear bit d of last byte
  (ldurb, movz32 1, lslv32, bic32, sturb); [36] 2296..2312 ROUND8, next := x28 + round8(data); 2316 b 3344.
[40] decFields 2320 x10=element(first field), 2324 ctx.fields, 2328 x26 = fields + 32*el; 2332 x27=length;
  2336 end of fields, 2340 str [sp,#184]; 2344 pos, 2348 str [sp,#168] (encStart); 2352 str xzr [sp,#176]; 2356 x28=x26.
  [41] pass 1 (decFixedPass): 2360..2368 x28 >= end -> 2500 [44]; 2372 flags, 2376 tbz bit0 -> 2420 [42];
  variable: 2380 ldr [sp,#176], 2384 cbnz -> 2392; 2388 str x28 first var field; [45] 2392..2408 pos+4 > end -> 3396
  TRUNCATED; 2412 str pos; 2416 b 2492.
  [42] fixed: 2420 mem_offset, 2424 x10=p+mo, 2428 field node, 2432..2440 NODE x24, 2444 x27=ssz; DE_CHILD 2448..2484
  (p=x10, b=x22, form 0, scope x27; BL 2484); 2488 cbnz -> 3504. [43] 2492 x28 += 32, 2496 b 2360.
  [44] 2500 pos, 2504 encStart, 2508 x12 = read; 2512 x13 = first var; 2516 cbnz -> 2532; 2520/2524 scope != read
  -> 3388 SCOPE; 2528 b 3344.
  [46] 2532 ssz_offset, 2536 ldr w [x11,x14] (offset of first var field), 2540/2544 != read -> 3468 FIRST_OFFSET(7).
  [47] spans (checkSpans): 2548 x28=x13; NEXT_END 2552..2604 (x9 = next var field or 0, x10 = its offset or scope;
  scan 2556..2580 with tbnz 2572); 2608..2616 start offset; 2620/2624 x10 >= start -> 2636; 2628 cbz x9 -> 3492
  OFFSET_PAST_SCOPE(9); 2632 b 3500 OFFSET_UNORDERED(8). [48] 2636 cbz x9 -> 2648; 2640 x28=x9; 2644 b 2552.
  [49] bodies (decBodies): 2648 x28 = first var; [491] NEXT_END 2652..2704; 2708 str x9 [sp,#160]; 2712..2724
  x27 = end - start; 2728..2748 p+mo, NODE x24; DE_CHILD 2752..2788 (p=x10, b=x22, form 0, scope x27; BL 2788);
  2792 cbnz -> 3504; 2796 x28 = [sp,#160]; 2800 cbnz -> 2652; 2804 b 3344.
[50] decElems 2808..2820 NODE x26=element; 2824 x10=elem.ssz; 2828 cbz -> 3004 [60].
  fixed elems: 2832 cbz scope -> 2976 [55]; 2836 udiv x27, 2840 msub, 2844 cbnz rem -> 3452 SCOPE_UNDIVIDED(4);
  2848 length, 2852/2856 count > length -> 3420 LIMIT; 2860 x28=next; WRITE_PARTREF 2864..2880; 2884 elem.mem_size,
  2888 madd (mul) x11 = mem*count, 2892/2896 ROUND8, 2900 add, 2904 str next.
  [52] loop 2908 cbz x27 -> 3344; 2912 x24=elem.ssz; DE_CHILD 2916..2952 (p=x28, b=x23, form 0; BL 2952); 2956 cbnz
  -> 3504; 2960..2972 x28 += mem, x27 -= 1, b 2908.
  [55] 2976 x28 = next; WRITE_PARTREF 2980..2996 (count xzr); 3000 b 3344.
[60] var elems (decVarEntries): 3004/3008 kind != 7 -> 3064 [62]. vector: 3012 x27=length, 3016 lsl 2 (UBFM) x10;
  3020/3024 scope < x10 -> 3460 SCOPE_TOO_SMALL(3); 3028..3044 pos+x10 > end -> 3396 TRUNCATED; 3048 ldr w first,
  3052/3056 != x10 -> 3468 FIRST_OFFSET; 3060 b 3152.
  [62] list: 3064 cbz scope -> 2976 [55]; 3068/3072 scope < 4 -> 3460 SCOPE_TOO_SMALL; 3076..3092 pos+4 > end -> 3396
  TRUNCATED; 3096 ldr w o; 3100/3104 o < 4 -> 3476 OFFSET_BELOW_TABLE(11); 3108 tst #3, 3112 ne -> 3484
  OFFSET_UNALIGNED(10); 3116/3120 o > scope -> 3492 OFFSET_PAST_SCOPE; 3124 lsr 2 (UBFM) x27 = count; 3128..3136
  count > length -> 3420 LIMIT; 3140..3148 pos+o > end -> 3396 TRUNCATED.
  [64] 3152 x10=0; [65] checkOffsets loop 3156/3160 hs -> 3208 [67]; 3164 ldr w [x11,x10,lsl 2]; 3168 x13=x10+1;
  3172/3176 x13 >= count -> 3200 [66]; 3180 ldr w next; 3184/3188 next < cur -> 3500 OFFSET_UNORDERED; 3192/3196 x10=x13,
  b 3156. [66] 3200/3204 scope < last -> 3492 OFFSET_PAST_SCOPE.
  [67] 3208 x28=next; WRITE_PARTREF 3212..3228; 3232 x12 = t + 4 count, 3236 str pos; 3240 str t [sp,#168]; 3244 x24=0.
  [68] nested loop (decNestedEntries) 3248/3252 hs -> 3344; 3256 t, 3260 ldr w start; 3264 k+1; 3268 x14=scope;
  3272/3276 k+1 >= count -> 3284; 3280 ldr w next offset; [69] 3284 span; 3288 x28 = next; DE_CHILD 3292..3328 (p=b=x28,
  form 1, scope span; BL 3328); 3332 cbnz -> 3504; 3336 k+1; 3340 b 3248.
[288] success (decFinish) 3344 ldr form [sp,#152]; 3348/3352 form != 1 -> 3380; 3356 ctx.write, 3360 cbz -> 3380;
  3364 x11 = p [sp,#144]; 3368 next; 3372 sub; 3376 str size at p. [289] 3380 movz x0 0; 3384 b 3512.
Refusals: 3388 SCOPE 2, 3396 TRUNCATED 5, 3404 NOT_A_BIT 16, 3412 PADDING_BITS 15, 3420 LIMIT 17, 3428 EMPTY_ENCODING 12,
  3436 NO_DELIMITER 13, 3444 TRAILING_ZEROS 14, 3452 SCOPE_UNDIVIDED 4, 3460 SCOPE_TOO_SMALL 3, 3468 FIRST_OFFSET 7,
  3476 OFFSET_BELOW_TABLE 11, 3484 OFFSET_UNALIGNED 10, 3492 OFFSET_PAST_SCOPE 9 (each movz x0 + b 3504),
  3500 OFFSET_UNORDERED 8 (falls into 3504). Child refusal: cbnz x0 -> 3504 with the child's code.
[280] 3504 ldp x9,x10,[sp,#128]; 3508 stp x9,x10,[x21] (cursor restored). [299] LEAVE 3512..3532, RET 3536.
BLs: 1848 [20], 1920 [30 container], 2484 [42], 2788 [49], 2952 [52], 3328 [68].
Instruction forms beyond encode Step/Step2: ldp/stp (Frame), cbnz (cbz true), tbnz (tbz true), ldr w32 at reg offset
  (UXTX 0 and lsl 2), ldr w32 offset, clz w, sub w, add lsl 3/5, UBFM lsr 3/lsr 2/lsl 2, udiv, msub, madd xzr (mul),
  bic w, and imm #-8, ands xzr (tst), lsrv w, str xzr.

## What is proved (run 1, 2026-12-04)
- Closing argument: `equal_of_body stB (hb : Body stB) : spec.Equal .arm64 stB machine` (Close.lean). Body stB :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → Done e m a stB. IHyp is the strong induction
  hypothesis on `rank` (EqualAt bspec at every admissible entry of smaller rank). So `equal` = equal_of_body stB body.
- Path lemmas done: entry/frame (Frame.enter), prologue (Pro.pro, 1532..1580), both exits incl. LEAVE/RET
  (Tail.tail_ok, Tail.tail_err), refusal exits (Refuse.refuse for the 14 `mov x0; b 280` pairs, refuse_unordered
  3500), the contract side of both ends (DoneEq.equalAt_of_done: result, writes, reads, unchanged, rollback via the
  saved copy, calls, stack, steps).

## OPEN: `Body stB` (exact statement in Close.lean) and the choice of `stB`
Plan (mirrors encode's Pro/At/Body/PLeaf/PComp/PVar files):
1. `At e m a u evs st`: Seg from T0 := enterState e.state 192 to u; Ctx T0 F18 (Wset e (writable m a)) u; Good evs
   (R = readable, W = writable, names, levelStack); X19 = ctx, X20 = node, X21 = cursor; saved cursor bytes at
   S0+128 (= m cursor bytes, for DoneErr.saved; Pro.ProOut.saved gives them from T0.mem, and T0.mem = m outside
   the frame by enter_outside + A.memory); [S0+144] = slot.p, [S0+152] = slot.form; cursor words = st.pos/st.next;
   write mode: HoldsStores u st.writes. Every later step must keep [S0+128,S0+160) unwritten (only child slot stores
   at S0+96..128 and pass locals at S0+160..192 are written; children write below S0).
2. Entry to `At`: Frame.enter + Pro.pro. Pro hypotheses: rc (cursor bytes readable: A.writePerm on cursor), wf
   (frame writable: A.stackPerm), region (S0+128..160 in Wset: stack ∧ not saved regs), RdOk for slot words (slot
   readable, apart from writable/stack: entry Apart + A.stackApart) and node kind word (sharedReads).
3. Dispatch 1580.. by `decStep` (DecodeWalkLink.decWalk_succ; valueFuel D = (4n+7)+1). Write the per-path result as
   continuations `J288 st'` (reach 3344 with decStep's pre-finish state st') and `JErr c` (reach 3504, X0 = c).
4. Label 288 (3344..3376) + decFinish (DecodeWalkLink.finish_ok): nested form in write mode stores next - p at p
   (value region; covered by WriteRegion third part via the walk's stores) -> DoneOk.
5. JErr -> DoneErr: Refuse.refuse gives X0; X21 unchanged; saved bytes unchanged.
6. Leaf [10] (1640..1768): decLeaf; COPY_IN byte loop 1748..1764 (copy encode Copy.lean byte_loop pattern: ldrb post,
   strb post, sub, b; Step2 has step_ldrb_post/step_strb_post/step_subi). Bool ldrb 1676; BitVector ldurb+lsrv
   (need step for `dataProc2 W LSRV` and `cbz W true` (cbnz 32-bit)).
7. [20]/[52] fixed loops, [30] container recursion, [42]/[49] container fields, [68] nested entries: calls via
   MerkleRec.step_lcall (BL + callee from EqualAt via IHyp) and MerkleRec.callee_adm (k = 192, Bc = levelStack child,
   192 + levelStack child ≤ levelStack parent from CallSiteDecodeBounds.call_frames + stack_call: rank child + 1 ≤
   rank parent). Child entry: CallSiteDecodeChild.child_entry_core / ChildSetup; result: CallSiteDecodeResult.
   child_result, child_readable; write mode: CallSiteDecodeWrite.child_vr, CallSiteDecodeWrite2.write_call; measure:
   CallSiteDecodeMeasure.measure_call; DecCall constructors (CallSiteDecodeRel) name each call site (vec 20,
   contPart 30, fixedField 41, varField 49, elemFixed 52, elemNested 67). Template: encode CallAt.lean (call_at).
8. New instruction forms needed (no step lemma yet): cbnz (cbz true, W64 and W32), tbnz (tbz true), ldr W32 at reg
   offset (UXTX shift 0 and 2), ldr W32 at imm offset, clz W, sub W reg, add lsl 3/5, UBFM (lsr 3, lsr 2, lsl 2),
   udiv, msub, madd with xzr, bic W, and imm #-8, ands xzr imm (tst), lsrv W, str xzr. MerkleRecStep3/4/5 and
   ssz_get_generalized_index/Arith have exec lemmas for several (exec_cbnz, exec_lsl5, exec_csel_rr, lsrv, lslv,
   tbz); copy them with this Plain.
9. stB: not chosen yet. Own work per call is a constant plus per child, per offset (≤ 10 instr), per field
   (NEXT_END scans: each field visited ≤ 2 times per pass), per byte copied (4 instr) and per byte scanned
   (bitlist zero scan, 3 instr). Calls at one depth consume disjoint encoding bytes except scope-0 children (each
   costs the parent ≥ 4 table/offset bytes) and the label-30 container self call. Candidate:
   stB m a := 512 * rank m a * (endAddr m a - pos m a + nodesCount + 2); prove per path that own events + 16 + Σ
   child stB ≤ stB. Choose it before writing the loop invariants.

## Run 2 (2026-12-04, second agent)
- Pro.lean and Refuse.lean now BUILD (fixes: `simpa` for `+ 0#64` in canRead/canWrite_range, rewrite the step
  outputs `k3`/`spr4`/`sp9`/`sp10'` into the Seg facts before `trans`, `hN` for ProOut.x24).
- Step3.lean (built): the missing step lemmas. step_cbnz_taken/next and step_cbzw_taken/next (any width; the test
  is on `t.readReg w rt`), step_tbnz_taken/next (any bit), step_ldrb_off (1676), step_ldrw_off (3048, 3096),
  step_ldrw_reg (UXTX shift n: 2536 ... 3164), step_cmpi32 (1680; flags `flags32 x imm`, with `hi32_iff`),
  step_tst (3108; `tstFlags`), step_sub32 (2160), step_clz32 (2152), step_lsrv32 (1716), step_bic32 (2288),
  step_andi (2072 ...), step_lslb (UBFM (64-k) (63-k) = lsl k: 3016 is k = 2), step_udiv (2836), step_msub (2840).
  Already present elsewhere: lsr (Step.step_lsr, 2192 and 3124), madd with xzr (Step.step_madd, ra = .xzr),
  str xzr (Step.step_str / SpSteps.step_str_sp take rt : Reg), tbz bit 0 (Step2), movz32/lslv32 (Step2).
- Paths.lean (built): **stB m a := 2 ^ (72 * (rank m a + 1))** (rank only, as RISC-V does; stB_ge, stB_big,
  stB_child: a child's bound ≤ 2^(72 rank)). kid, st0, wv_eq (wv = decStep .. (kid m a) .. (st0 m a)), nd.
  Core e m a u evs (seg/ctx/good/x19..x21/saved/slotP/slotForm), CurAt m a u st (cursor words + stores),
  PartRegs (x22 = r, x23 = b, x24 = kind, x25 = scope). Labels as continuations: J1580, J20 (1772), J30 (1872,
  PartAt), J31 (1956), J50 (2808), J40 (2320, FieldsAt), J288 (3344, decStep = decFinish s (.ok st),
  evs.length + 32 ≤ stB). Entry labels carry evs.length ≤ 64.
  Groups: PathPro (ENTER + prologue -> J1580 -> Done), PathA (J20 J30 J40 J288 -> J1580: dispatch + leaf),
  PathB (J50 J288 -> J31), PathC (IHyp J288 -> J20), PathD (IHyp J31 J288 -> J30), PathE (IHyp J288 -> J50),
  PathF (IHyp J288 -> J40), PathG (J288). `Paths stB` bundles them.
  **body_of_paths (P : Paths stB) : Body stB** and **equal_of_paths (P : Paths stB) : spec.Equal .arm64 stB machine**
  are proved.

- ProAt.lean (built): T0, WS, RdV (shared | slot | encoding), rdv_readable/cursor/not_writable/not_stack/not_w,
  cur_not_stack, read8_T0', rd64_T0, rdok, rd_val0, slot_rdv, node_of, node_bytes, node_rdv, ofNat_add, sp_T0,
  x0_T0..x3_T0, al_T0, cur_rd_T0, fr_wr_T0, fr_ws, cur_T0, cur_not_fr.
- ProDone.lean (built): good_pro, cur_byte, **path_pro stB : PathPro stB** (proved for every stB).

- J1580 now carries evs.length ≤ 16 (prologue is 12 events); J20 also carries X10 = ofNat ssz_size (1772 compares
  x25 with x10).
- Exit.lean (built): good_pev1, good_pev2, done_here (Core at 3504, X0 = c), done_err (table refusal, needs
  evs.length + 18 ≤ stB), done_unordered (3500). Use these for every refusal of every group.
- Disp.lean (built): eq_iff', ne_iff', hi_iff' (flags on BitVec), ofNat_eq_iff, u64_lt, **Core.ext** (extend Core over
  a stretch keeping X19..X21 and the frame bytes [S0+128, S0+160)), good_rd, good_cur (cursor word access),
  node_word (RdOk + value + Good of one node word load; c + 8 ≤ 72).
- DispA.lean (built): JLeaf (state at 1640, X10 = ssz), CurAt.mem_eq, kind_lt, keep_regs, partRegs_keep,
  **disp_place** (form place: 1580..1636 to J30 / J40 / J20 / JLeaf).
- DispN.lean (built): NestFit (hypothesis, see Reference requests), cur_next, **disp_nested** (form ≠ place:
  1580..1612 to J40 / J30), **path_a_of (fit : NestFit) (leaf : ∀ e m a, entry → adm → J288 → JLeaf) : PathA stB**.
  So group (a) is proved except the leaf continuation JLeaf (1640..1768: SCOPE/TRUNCATED/NOT_A_BIT/PADDING checks,
  cursor.pos store, COPY_IN byte loop in write mode, b 3344) and NestFit.

- Leaf.lean (built): step_leaf (decStep of a leaf call = decFinish s (decLeaf ..)), JLeaf2 (state at 1668: scope =
  ssz, pos + ssz ≤ end, X11 = pos, X12 = pos + ssz), cur_pos_val (cursor word pos from CurAt), cur_rd (cursor read
  permission at any Ctx state), ssz_lt (ssz < 2^62 from NodeBounds), **leaf_head (hB : ∀ m a, 256 ≤ stB m a) he A
  (j2 : JLeaf2 stB e m a) : JLeaf stB e m a** (1640..1664 with the SCOPE and TRUNCATED refusals).

## OPEN after run 2 (exact list)
1. Group (a): `JLeaf2 → JLeaf`'s rest, i.e. prove `∀ e m a, entry → adm → J288 stB e m a → JLeaf2 stB e m a`
   (1668..1768): bool check (1676 step_ldrb_off, 1680 step_cmpi32 + hi32_iff, NOT_A_BIT 3404 code 16), bitvector
   padding (1700 node_word c=8, 1704 step_ands, 1708 EQ, 1712 step_ldurb off -1, 1716 step_lsrv32, 1720
   step_cbnz_taken/next with w = W32, PADDING 3412 code 15), 1724 str cursor.pos (step_str, address x21 + 0),
   1728 ctx.write (rdok x := ctx + 16; value ctxWrite ∈ {0,1} from CtxFor), 1732 cbz to 1768 (read mode),
   COPY_IN loop 1748..1764 (copy encode Copy.lean byte_loop; Step2 step_ldrb_post/step_strb_post/step_subi;
   writes land in valueRegion = Within p (inPlace) since form is place and ssz ≠ 0, so inPlace = memSize; need
   ssz ≤ memSize for a fixed leaf, a reference fact), 1768 b 3344 -> J288 with
   st = {st0 with pos := pos + ssz}.store (p, bytesAt m pos ssz); HoldsStores of that one store in write mode.
   Bytes: byteAt m a = ⟨m (addr a)⟩ (UInt8). Then PathA stB := path_a_of fit (fun e m a he adm j288 =>
   leaf_head hB he adm (<that lemma>)). Needs stB ≥ 256 (stB_big).
2. NestFit (reference request below), used by path_a_of.
3. Groups (b) PathB, (c) PathC, (d) PathD, (e) PathE, (f) PathF, PathG (label 288): not started.
4. Final: equal := equal_of_paths ⟨path_pro stB, <a>, <b>, <c>, <d>, <e>, <f>, <g>⟩ with stB the def in Paths.

## Traps (run 2)
- `rw [r.other _ (by decide)]` picks the FIRST `readReg64 (.gpr ?j)` occurrence; when two registers of the same
  state appear, name the register: `r5.other 12#5 (by decide)`.
- `obtain ⟨..⟩ := he` consumes `he`; take what else you need from `he` before.
- A `rw` that ends on `BitVec.ofNat 64 0 = 0#64` closes the goal; a trailing `; rfl` then fails with "no goals".
- `Ssz.ARM64.Contract.u64At_congr` (Projection.lean) and `u64At_read64 _ u.mem (fun _ => rfl) x` (Bridge) turn
  cursor words of `fun p => u.mem.read8 p` into read64 values.
- Structure-instance syntax with a field named `pc := pc` failed to parse in Exit.lean; anonymous constructors work.

## Reference requests
- NestFit (DispN.lean): `∀ m a, entry m a → (slotRef m a).form ≠ formPlace → (slotRef m a).p + (nd m a).valueFixed
  < 2 ^ 64`. Read mode: MeasureOk (sszSize = 0 for a non place slot by entry conjunct 9) gives p < 2^62 and
  NodeBounds gives valueFixed < 2^62. Write mode: WriteOk gives the reference's final next < 2^64; the walk's next only
  grows from p + valueFixed (DecodeBounds2Grow); needs the link wv/reference (DecodeEntry3.decodeValue_link_entry).
- For PathG (label 288, nested size store in write mode): needs `p ≤ st.next < 2^64` for the final walk state of a
  nested slot, and that the 8 bytes at p are in the value region (the size store is one of the reference's writes).
- served: Ssz.Proofs.Reference.DecodeRequests.nest_fit (NestFit with nodeRec; module SszProofs.Reference.DecodeRequests)
- served: Ssz.Proofs.Reference.DecodeRequests.size_store_288 (hyp. decStep .. (kid) .. st0 = decFinish s (.ok st), as in J288)
- served: Ssz.Proofs.Reference.DecodeRequests.size_store_region (the 8 bytes at slot.p are in valueRegion, write mode)
- served: Ssz.Proofs.Reference.DecodeRequests.reference_nonplace_next (same bounds for reference m a = .ok r)

## Traps (this run)
- `rw [x, ...]` fails when the register is already `.gpr n#5` (Frame/Tail outputs use `.gpr`, not `x n`).
- Copied step files must not redeclare names already in this folder (step_stp lives in Frame).
- RdOk/rd_val/rd_perm are in ssz_value_level (Lv.lean): import SszProofs.ARM64.ssz_value_level.Lv.
- `enter` pc: `rw [pc7, ready.pc]; simp only [pc_next]` (a `congr 1` after one rewrite timed out in whnf).
- Builds stall when the reference agent edits Reference files (whole upstream rebuild, 5 to 15 min).

## Path E run (2026-12-04, group e agent)
- Own build script: pe/b.sh <Module> (log pe/build.log), so dec/build.log of other agents is untouched.
- PathEDefs.lean (built): peWalk (walk = decFinish s (decElems ..)), en (element node), PEAt (part, walk, seq, PartRegs,
  X26 = element node address, CurAt), continuations PE55 (2976), PE2860 (2860), PE3152 (3152), PE3208 (3208);
  pe_pos, pe_walk, pe_seq (kind Vector or List, via part_seq + callOk_of_entry), pe_allValid, pe_elem.
- PathE1.lean (built): Core.reg / Core.flag / Core.jump (Core over one RegOut / FlagOut / JumpOut step), PEAt.keep,
  pe_free, pe_udiv, pe_msub, pe_ess_lt, pe_scope_lt (scope < 2^32 at label 50), pe_naddr; PEVar (3004).
- PathE2.lean (built): **pe_head (hB : ∀ m a, 2^72 ≤ stB m a) he A (PE55) (PE2860) (PEVar) : J50 stB e m a**
  (2808..2856: element node, cbz to 60, empty part to 55, SCOPE_UNDIVIDED, LIMIT).

## Path F run (2026-12-04, group F agent)
- Own build script: scratchpad/pathf/b.sh <Module> (log scratchpad/pathf/build.log).
- PathF0.lean (built): fsl, fa (field record address), fsl_len, fsl_get, fcount (container records in the field table),
  fa_ge (>= desc + 48 + 32k), fa_fit, frec (field record word: RdOk/value/Good), fields_T0 (ctx.fields word),
  loc_ws/loc_wr/loc_rd/good_loc (frame words S0+96..192).
- PathF1.lean (built): Cb (= 2^(72 rank), child bound), StoreOut, fv (word at S0+176), J41 (state at 2360 after k fields),
  frame_out, cur_frame (CurAt survives stores off the stack), fa_shift, fa_base, **head40 : J41 -> J40** (2320..2356).
- FINDING (assembly vs contract, edge case): pass 1 (2360..2368) and NEXT_END (2556..2564, 2656..2664) compare the record
  pointer with the end pointer fields + 32 (element + length), computed mod 2^64 at 2336. The entry allows a descriptor
  that ends exactly at 2^64 (DescriptorValid: Fits d size = d + size <= 2^64). If the container's last record ends at
  2^64, the end pointer is 0, `cmp x28, x10; b.cs` exits pass 1 at once and the call answers as if the container had no
  fields (wrong verdict). Carried as hypothesis FEnd: fa m a (nd m a).length < 2^64. Fix options: entry requires
  a.desc + size < 2^64, or the loop counts fields (as encode does).

## Paths A B run (2026-12-04, group A/B agent)
- Build: dec/ab/b.sh <Module> (own log dec/ab/build.log).
- LeafA1 (built): `CopyIn c d n` (COPY_IN words; copyIn1728 / copyIn2024 / copyIn2220), `cbyte_loop`, `copy_in` (macro, generic Ctx).
- LeafA2 (built): own_bev, cbyteTr_own, good_cin. LeafA3 (built): ctxw, wv_ne_iff, vr_facts, enc_byte, enc_rdv,
  **copy_dec** (COPY_IN from Core to Core at c + 40; dst bytes = encoding bytes in write mode, others kept).
- LeafA4 (built): ssz_le_mem, inPlace_eq, leaf_vr, cur_pos, cur_keep, leafSt, **leaf_ok** (1724..1768 -> J288).
- LeafA5 (built): lsr_val, w32_val, leaf_walk, leaf_bits (1700..1720), **leaf_rest : JLeaf2** (1668..1720).
- PathA (built): **path_a_fit (fit : NestFit) : PathA stB**. PathA2: `path_a : PathA stB` with nest_fit from
  Reference/DecodeRequests (build status below).

## Paths C D G run (2026-12-04, group C/D/G agent)
- Own build script: scratchpad/agent-cdg/b.sh <Module> (log scratchpad/agent-cdg/build.log).
- **SELF CALL for groups D, E, F (built):** SelfCall.lean + SelfCall2.lean.
  `self_call (en : ErrNZ) (cs : CallStores) he A (ih : IHyp stB m a) core pc ho code tgt x0 x1 x2 x3 wp wb wf ws
  tp tb tf tsc cur hpos hnext (h : TopCall m a j t sc st') : ∃ f evs', CallOut e m a o u f (bl :: evs') (kid m a j t sc st')`
  (stB = the def of Paths). At the BL (pc = base + o, `instrAt o = some (.bl off)`, `u.pc + off = base + 1504`):
  `Core e m a u evs`; X0 = ctx, X1 = ofNat ((D m a).nodeAddr j), X2 = S0 e.state + 96#64, X3 = cursor; slot words
  `u.mem.read64 (S0+96 [+8/+16/+24]#64)` = ofNat t.p / t.b / t.form / sc, each < 2^64; `CurAt m a u st'` with
  st'.pos, st'.next < 2^64. `CallOut` fields: seg, ctx (Ctx at T0, F18, WS), pc (= o + 4), sp, kept (X18..X29),
  good, len (evs.length ≤ 1 + 2^(72 rank m a)), frame (bytes [S0, S0+192) kept), res: match kid with
  `.error c => (X0).toNat = c ∧ c ≠ 0` | `.ok st'' => X0 = 0#64 ∧ CurAt m a f st''`.
  Other lemmas: child_setup (ChildSetup from Core + slot words), child_pkg (both modes), child_rank, call_adm,
  dec_lcall (copy of MerkleRec.step_lcall for the ssz_value_level Ctx; MerkleRec.step_lcall takes MerkleRec.Ctx),
  keep_T0, s0_nat, sl_nat, slot_stack', keep_val, acc_le, name1504.
- Two reference facts carried as hypotheses (definitions in SelfCall.lean; see Reference requests below):
  `ErrNZ`, `CallStores`.
- Reference requests (group C/D/G):
  * ErrNZ: `∀ D m en F i s sc st c, decWalk D m en F i s sc st = .error c → c ≠ 0` (codes are Status constants,
    noCode = 2^64). Needed for every `cbnz x0` after a call.
  * CallStores (write mode, stores after a child call): `∀ m a, entry m a → writes m a = true → ∀ j t sc st' v N st'',
    TopCall m a j t sc st' → AccOk (D m a) m (endAddr m a) (pos m a) v N (childFuel (D m a)) j t sc st' →
    kid m a j t sc st' = .ok st'' → ∀ m1 m2, HoldsStores m1 st'.writes →
    (∃ r, decodeValue (D m a) m j t sc st'.pos st'.next (endAddr m a) = .ok r ∧ ∀ w ∈ r.writes, HoldsWritten m2 w.1 w.2) →
    (∀ p : Address, valueRegion m a p → ¬RegionOf (D m a) j t st' N p.toNat → m2 p = m1 p) →
    HoldsStores m2 st''.writes`. Needs: the child's stores realize its reference images (images -> stores), the
    caller's earlier stores lie outside RegionOf except where the child stores again, and in the value region.

## Path E run, part 2 (group e agent)
- PathE3.lean (built): cc_iff', cs_iff', ne_tst, pe_u32 (read32 = u32At), pe_addr4, pe_e63, **pe_word** (u32 of the
  encoding at any state: canRead 4, value, Good of the 4-byte `bev`), pe_var_err (varTable refusal = walk verdict),
  pe_cur (load cursor.pos), pe_end (load ctx.end), pe_shl2, pe_vlen, **pe_vec** (3012..3060: SCOPE_TOO_SMALL,
  TRUNCATED, FIRST_OFFSET, else PE3152 with count = length).
- PathE4.lean: pe_and3, pe_ne_tst, pe_lsr2, **pe_list** (3064..3148: scope 0 -> PE55, SCOPE_TOO_SMALL, TRUNCATED,
  OFFSET_BELOW_TABLE, OFFSET_UNALIGNED, OFFSET_PAST_SCOPE, LIMIT, TRUNCATED, else PE3152 with count = o/4),
  **pe_var : PEVar** (3004 split).
- PathE5.lean: chkF/chk_eq/chk_succ/chk_err (checkOffsets fold), pe_tab_fit (accepted table: t + 4 count <= end,
  4 count <= scope), pe_reg4, pe_chk_err, ChkAt (3156 at turn k), pe_chk_exit, pe_chk_turn, pe_chk_loop (induction
  on count - k), **pe_chk : PE3152** from PE3208 (OFFSET_UNORDERED 3188, OFFSET_PAST_SCOPE 3204).
- PathE6.lean: copy of group B's partref_dec generalized to any count register `rn : Reg` (2996 stores xzr):
  PECode, peCode2864/2980/3212, **pe_partref**, pe_holds_snoc, pe_pr_get, pe_pr_size (prefix pe_, no clash).
- PathE7.lean: PartBase (request below), pe_fin, pe_base, pe_stores (write mode: stored addresses < 2^64, bytes in
  valueRegion, from DecodeRequests.stores_nat/stores_in_region), pe_next_val, pe_curN, pe_cur_store (CurAt after one
  16-byte store), **pe55 : PE55**.
- PathE8.lean: **path_e_of (pb : PartBase) (hB : ∀ m a, 2^72 <= stB m a) (h2860) (h3208) : PathE stB**.
- FINDING / Reference request `PartBase` (affects groups B, D, E: every WRITE_PARTREF, 1932, 2004, 2200, 2864, 2980,
  3212): the assembly stores `next - b` mod 2^64 (sub x16, x28, x23); the walk and the reference store the truncated
  Nat `next - b` (partRefWrite, DecodeValue.lean lines 48/53). For a nested or top slot b = slot.p <= next. For a place
  slot of a variable-size node the entry only gives slot.p + 16 <= next, nothing on slot.b. Write mode, place slot,
  slot.b > cursor.next: the reference writes offset 0, the assembly writes 2^64 - (b - next) -> contract result fails.
  Proposed entry conjunct (or a proof from an existing one): `(slotRef m a).form = formPlace -> n.sszSize = 0 ->
  writes m a = true -> (slotRef m a).b <= next m a`. Carried as `PartBase` (PathE7.lean).
- OPEN in group E: PE2860 (2860..2972) and PE3208 (3208..3340). Plan for each:
  PE2860: 2860 pe_curN (x28 = c = stp.next); 2864 pe_partref peCode2864 (rc 28, rn x27, cnt = count); 2884 element
  memSize word (node_bytes he el hEl 32); 2888 madd xzr (mem*count, mul_nowrap); 2892/2896 ROUND8 (toNat_m8 in PathB1
  or copy); 2900 add; 2904 str cursor.next (new: CurAt after a write64 at cursor+8 with stores kept; stores lie in
  valueRegion, apart from cursor, via pe_stores: in write mode WriteOk makes wv = .ok stf, and every state's writes are
  a prefix of stf.writes - a lemma "writes of the walk only grow" is needed, or use StoreOut of PathF1).
  Loop 2908 (turn k): x27 = count - k, x28 = c + k*mem, CurAt st_k, hpre = decFixedEntries .. k .. (elemStart ..) =
  .ok st_k; slot words at S0+96 (str_sp, as group C/F); self_call (SelfCall2) with TopCall = DecCall.elemFixed r b stp
  pe.part .. k hkl st_k hpre; 2956 cbnz -> done_here with the child's code (CallOut.res); 2960..2972 next turn.
  Events: CallOut.len <= 1 + 2^(72 rank) per call, count < 2^32 -> fits stB = 2^(72(rank+1)); PE2860 must then be
  proved for the concrete stB (self_call is stated for it).
  PE3208: 3208 x28 = next; 3212 pe_partref peCode3212 (cnt = count); 3232 x12 = t + 4 count (add lsl 2), 3236 str
  cursor.pos; 3240 str t at sp+168 (frame local, frame_out); 3244 x24 = 0; loop 3248 (turn k, nestedStep fold,
  DecCall.elemNested): 3260/3280 ldr w via pe_word + pe_reg4, span = stop - start (3284 sub), slot (p = b = next,
  form 1, scope span), self_call, cbnz, k+1.
- Path F, files and state (group F agent, later in run):
  PathF2 (built): pass_succ, pass_err, sum_succ, wv_fields, ffacts (field node < nodesCount, variable iff ssz 0,
    ssz_offset = sum of fw before), fw_eq, fv_succ, fv_spec, fv_lt.
  PathF3 (built): cs_iffF, PSx/PS (pass-1 facts: walk prefix ok, pos = stf.pos + sum fw (take k), pos <= end, X22 = v,
    X25 = scope, X28 = fa k, words S0+184 = fa L, S0+168 = stf.pos, S0+176 = fv k, CurAt, StoreOut), PSx.keep, J44,
    CallR + **CallF** (the self-call oracle used by group F: the SelfCall.CallOut facts plus StoreOut of the result;
    replace by SelfCall.self_call when it exists), ld_loc/st_loc (frame word load/store), exit41.
  PathF4 (built): cur_wr, cur_ws, cur_pos_store, fl_lt (L <= 2^59), bud (budget: 1024 + 4 L (Cb+64) + 16 L^2 <= stB,
    from hB : 2^72 * Cb <= stB, true for Paths.stB by stB_ge), end_word, e63, head41 (2360..2376).
  PathF5 (built): **iter_var** (variable field, 2360..2496 incl. TRUNCATED refusal).
  PathF6 (written, build pending at hand-over): fix_child (fixed child consumes ssz_size, pos <= end: call_ok +
    DecodeBounds2.fixed_acc + DecodeEntry2.acc_pos), nodes_T0, node_rec.
  PathF7 (written): fix_setup (2360..2480, slot at S0+96, X0..X3). PathF8 (written): **iter_fix** (BL 2484 via CallF,
    cbnz 2488 refusal via done_here), pass1_loop, **pass1 : J44 -> J41**. PathF9 (written): J46 (2532), pass_all,
    filter_nil, **path44 : J46 -> J288 -> J44** (SCOPE refusal, no-variable-field acceptance).
  Reference request (Path F): StoreOut of a child's result state (CallR.res): every byte the walk has stored is
    off the stack and off the cursor (it lies in the value region). Needed so frame and cursor stores keep
    HoldsStores; SelfCall.CallOut does not give it.
  OPEN for Path F: J46 -> (2532..2544 FIRST_OFFSET, read u32 at encStart + f0.ssz_offset: in bounds since
    f0.ssz_offset + 4 <= read by ffacts and PS.pos) -> J47 spans loop (2548..2644: NEXT_END scan 2552..2604, check
    2608..2632 with OFFSET_PAST_SCOPE 3492 / OFFSET_UNORDERED 3500, reference checkSpans/varSpans) -> J49 bodies
    loop (2648..2804, BL 2788 via CallF with DecCall.varField, scope = stop - start) -> J288. Then
    path_f_of (hB) (fend) (callF) : PathF stB := head40 (pass1 (path44 j46 j288)).
- PathA2 BUILT: **path_a : PathA stB** (NestFit discharged by DecodeRequests.nest_fit). Axiom check still to run.
- Contract finding B1 (`BaseLe`, PathB2.lean): WRITE_PARTREF stores `cursor.next − slot.b` as a u64 (sub x16, x26, x23 at
  2012 / 2208, and the other WRITE_PARTREF sites), the walk and the reference store `u64Bytes (next − s.b)` with natural
  subtraction (DecodeValue.lean lines 48, 53; DecodeWalk partRefWrite). For a variable-size value in place in write mode the
  entry does not state `slot.b ≤ cursor.next`. Counterexample: write mode, form PLACE, ByteList node, slot.b = cursor.next + 8,
  every other entry part as usual (reference accepts): the reference writes offset 0, the routine writes 2^64 − 8; the
  contract's HoldsWritten fails. Proposed entry part: `writes m a = true → (slotRef m a).form = formPlace →
  nodeOf.sszSize = 0 → (slotRef m a).b ≤ next m a`. Carried as hypothesis `BaseLe` of path_b_of.
- PathB1..B7 written (B1 partref_dec, B2 part facts + walk_ok_facts via stores_in_region/stores_fit/walk_bounds_entry,
  B3 bl_tail, B4 bytelist, B5 **path_b_of (bl : BaseLe) (bits : ... → JBits) : PathB stB**, B6 JDelim + byte_rd,
  B7 zscan + bits_head : JDelim → JBits). NOT YET BUILT at 04:35: upstream Reference/CallSiteDecodeAlign.lean (imported by
  CallSiteDecodeMeasure, so by Paths) fails to elaborate (another agent mid edit).
