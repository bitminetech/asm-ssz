# Handoff: Ssz.X86_64.ssz_build_proof.equal (x86-64)
Folder: lean/Proofs/SszProofs/X86_64/ssz_build_proof/. Scratch: agent-x86_64/bp/ (b.sh <Module> builds, log bp/last.log;
bp.txt = decoded listing (offset len op), gen.py + blocks.txt generate Code.lean blocks).

## Facts
- Entry conjunct `type + size < 2^64` already in Contract/ssz_build_proof.lean entry (last conjunct). fieldsOffset ≤ size
  should give type + fieldsOffset < 2^64 (check DescriptorValid). No DescriptorEnd.lean lemma file exists yet.
- No alignment helper in ssz_hash_tree_root/ (its Edge is a hypothesis of equal_of_edge on the shared machine).
  Plan: own machine in Entry.lean: shared Admissible ∧ bound = 4240 ∧ link.base % 8 = 0.
- Frame: ENTER 128: RSP = R - 184 (R entry rsp). Callee entry RSP R - 192; callee bound b ≤ 4048 (= bS at 12 levels).
- Slots: [SP+0..0x18] slot p,b,form; [SP+0x20] range lo, [SP+0x28] range depth; [SP+0x30] child index; [SP+0x38] pass;
  [SP+0x40] q; [SP+0x48] step; [SP+0x50] bits left t; [SP+0x58] tree depth; [SP+0x60] value; [SP+0x68] branch;
  [SP+0x70] scratch; [SP+0x78] root node addr. Regs: rbx ctx = scratch+0x60, rbp D, r12 level, r13 work, r14 used, r15 gindex.
- Status codes: 80 BUFFER_TOO_SMALL=1 (772), 81 ROOT=0x1d (779), 82 NOT_A_GINDEX=0x18 (786), 83 MIXIN=0x19 (793),
  84 PACKED=0x1a (800), 85 GAP=0x1b (807), 79 ok (768), 99 LEAVE at 812, ret 829.
- Callee step bounds: value_level 64; child_level 110 + 5*idx (idx = q ≤ index); subtree sbS = subS (lvS) (lvS ≤ 12).

## Done (all build, no sorry)
- Code.lean: all blocks by name (see bp/blocks.txt), l_* listed, *_target jumps, call targets, zero_addr.
- Entry.lean: `machine` (shared machine ∧ link.base % 8 = 0), Setup (entry, adm, bound 4240, base8), reg facts,
  stack facts, keep0_*, u64_off, scratch_fits, type_end (entry's last conjunct), depth_le/sp, sp_add.
- Blocks0.lean: argB/sizeB facts, access, rsp, straight. Blocks1.lean: ctxB (SETUP_CTX over rcx + bsr + pass store)
  facts/access/rsp/straight (needs r15 ≠ 0).
- Head.lean: ArgSlots, Hd (state after head), desc_facts, fields_fit (type+fieldsOffset<2^64 from entry: Edge fact 2
  DISCHARGED), index_lt, enter_piece, saved_store', rd_over', dsp, `head`: e.cpu → Hd at 786/779/772/88, ≤ 23 steps.
- Final.lean: `At e j g` (frame state), movE_piece, jmp_piece, post (LEAVE→ret), return_read, refuse (mov+jmp→812).
- Ctx.lean: CtxW, CtxBytes, transfer, Inv (keep/saved/slots/ctx/bsize), dOf, At30 (label 30 state, pass P,
  head words for P=1), ctxMem, ctx_words, ctx_keep, Big, scr_big, scr_w, desc_r, zero_nv, ctxM_eq.
- CtxRun.lean: ctx_writable, branch_word, not_ctx_of_readable, `ctx_part`: Hd 88 → At30 0 (18 steps).
  NOTE Inv field `rd : ∀ p, readable m a p → M.read p = m p` (replaces a bsize word; branch size word follows by u64).
- CallSetup.lean: code_same, inv_text, zero_word (needs Big), zero_code, `bp_setup` (Inv → BuildProofCall.Setup
  m M.read a), `zero_aligned` (Inv → ctxZero % 8 = 0 from Setup.base8). Imports htr CallV (apart_of, zero_table, u64_of_read).
- Blocks2.lean: slotB (slotB_eq with htr shlD; cmpMem_step raw form), workB facts/access/rsp/straight (workW).
- Slot.lean: AtV (state at the value_level call, 241; slot words at SP+0/8/16 via BitVec.ofNat forms), topFormV,
  inv_store (frame store below 96 keeps Inv), off_store, frame_store, stk, `slot_part`: At30 P → AtV P (14 steps).
- CheckX86_64: imports ssz_build_proof.Slot; prints head, ctx_part, slot_part, bp_setup, zero_aligned, refuse, post
  (all [propext, Classical.choice, Quot.sound]). scope.json entry: status missing + machine + progress text.

## Done in session 2 (all build, no sorry)
- Entry.lean: `machine` is now `Aligned.alignedMachine bp args (spec.stackBound .x86_64) readable writable`.
- Mod.lean: `ScrMod` (scratch from +160, stack below SP), `SameOff X M M'`, word/trans/mono; Setup.inv_frame
  (Inv kept off ScrMod), frame_word, branch_same, scrMod_frame/branch/not_readable/not_ctx.
- CallV.lean: cenvV (bound 8, rsp R-192), callV_step_eq, `call_value`: AtV P → ∃ tr f k ≤ 64, BPiece (1+k) ∧
  AfterV P f ∧ SameOff ScrMod. Callee writes only level (ValueLevel.writable = Within level 96, defeq) + its slot.
  AfterV has r12 = scratch+160, inv, pass, head, hold (HoldsLevel of topLv).
- LoopBase.lean: nodeAt k = branch+24+32(D-1-k), Written, `At31 P lv w i s used acc` (regs r12 lv, r13 w,
  r14 used, Inv, pass, head, LevelState (fun p => M.read p), used ≤ D, P=1 → acc.length = used ∧ Written),
  holds_same, state_same (LevelState over SameBytes of level 80 + work word 8), work_need_ge (72 ≤ workNeed),
  LevelState.work_ge, sameBytes_off, safe_w/safe_r, add0, Setup.scratch_word, scr_mod, store_scr,
  `work_part`: AfterV P → At31 P (scr+160) (scr+256) root topSlot 0 [] in 6 steps.

- Steps.lean: decR_step, xorRI_step, leaS2_step (lea scale 2), subRM_step; Setup.jcc_piece (any jcc between
  frame states: g.rip = pcAt (if c.eval u.flags then t else j+len), regs/mem/flags kept), Setup.cmpM_piece.
- Loop1.lean: refL (= valueLevel D m i s), `Cr` (At31 minus rip: the in-level state), At31.cr, Cr.at31, Cr.same,
  st_fit, lv_word, lv_fields (mode/count/depth/mixin/length of levelAt = refL's via walkOf_same), Setup.Cr_at,
  lv_w, `seg31`: At31 → (used = D ∧ 713) ∨ (used < D ∧ mixin = 0 ∧ 443) ∨ (used < D ∧ mixin ≠ 0 ∧ 299 ∧ rcx = D-used).
- Loop70.lean: `At70 P acc` (label 70 state), Cr.at70, `Ok768 acc` (frm : At e 768, inv, head, nodes),
  sizeE_facts, headB_facts/access/rsp/straight, Setup.inv_data (Inv kept off writable ∧ ¬readable ∧ ¬Ctx ∧ ¬stack),
  branch_data, store_branch.
- Seg70.lean: sizeE_access/rsp/straight, at70_frm, at_of, pass_cmp (cmpq $0,56(%rsp) piece with e/ne eval),
  `seg70_one`: At70 1 → Ok768 (2 steps), branch_size_word, d_lt (D < 64),
  `seg70_zero`: At70 0 → (branchSize < 24+32D ∧ At 772 ∧ Inv) ∨ (24+32D ≤ branchSize ∧ At30 1), ≤ 12 steps.
- Missing piece found: no lemma that the 4 stores (len,0,0,0) give rootAt = lengthWord len (EthLib uintBytes 32);
  needed for the left mixin node in pass 1 (lenB).

- Loop1: `CrReg` (rsp rbx rbp r15 r12 r13 r14); Cr.same takes `∀ g, CrReg g → regs equal` (rdi/rsi/r8 free).
- CallC.lean: cenvC (bound 104, rsp R-192), `AtC P lv w i s used acc q` (Cr, rip 680, rdi/rsi/rdx/rcx, index word
  at idxN = R-184+48, q < count, mode ≠ packed), `AfterC ... q M0 f` (regs, st0 at M0, SameOff ScrMod M0 f, same'
  off child level/walk bytes/stack below SP, hold of childLevel at w+8), `call_child`: AtC → k ≤ 110+5q, AfterC.
- Seg38.lean: `At38 ... q T` (Cr, rip 621, q at SP+64, T at SP+80, depth at SP+88), childB facts, Setup.written_same
  (Written kept where branch bytes agree; needs 24+32D ≤ branchSize), `cr_store` (Cr over a frame store k+8 ≤ 96,
  not the pass word; needs hbig : P = 1 → 24+32D ≤ branchSize).
- Leaf.lean: ld_piece, cmpR_piece, nv_eq_iff, `seg38`: At38 → (T ≤ depth ∧ Cr ∧ 713) ∨ (packed ∧ 800) ∨
  (count ≤ q ∧ 807) ∨ AtC (≤ 13 steps).
- Next.lean: nextB facts, `seg_next`: AtC u ∧ AfterC u.mem f → At31 (w+8) (w+104) (childSlot D m (levelAt u lv) q)
  used acc (7 steps), via nextState.
- CheckX86_64 imports ssz_build_proof.Next and prints the new theorems; scope.json progress updated.

## NEXT (in order)
1. Mixin turn (299..443/713/793): blocks mixB (dec rcx; rax = index >> (t-1); used+1; rdx = node addr), testA (bit0,
   ssz_subtree_root.testAl_e), jne33, passA/je35b (pass_cmp), lenB (4 stores into the node) + jmp35, testC/jne83
   (t-1 ≠ 0 → 793), passB/je70b, rightB + callS1 (subtree, range lo 0 depth L.depth at SP+0x20/0x28) + jmp70.
   Needs a byte lemma: 4 word stores (len, 0, 0, 0) at x give rootAt = lengthWord len. Use
   Reference/LevelWalk.lean `mixinBytes_eq` (mixinBytes len = lengthWord len for len < 2^64; mixinBytes is the per-byte
   form: byte t = if t < 8 then UInt8.ofNat (len / 256^t) else 0).
2. Label 35/36 tree loop: treeB (T, depth, q = 0, step = 0 to SP+0x50/0x58/0x40/0x48) → At36 invariant
   (step ≤ T, step ≤ depth, used = used0 + step, q = qLoop prefix, pass 1: acc = acc0 ++ treeLoop acc part);
   cmpT/jae38a, cmpD/jae38b → At38; turnB (+ leaS2_step, shrCl, andRId), passC/je36; sibB (xorRI, subRM, shlCl)
   + callS2 + jmp36. Reference: treeLoop / qLoop (qLoop_eq), q bound via MerkleWalkBounds (q_step_lt, sib_lo_lt).
3. Subtree call piece (CallS.lean): model CallC; MerkleTight.sub (bound bS ≤ 4048 at lvS ≤ 12; callee rsp R-192, so
   192 + 4048 ≤ 4240), RangeOut (range at SP+32), zero_aligned; result rootAt o = subtreeRoot D m fuel (refL) lo dp,
   WalkOf for the level (LevelState kept by state_same-like argument with result's workSize equality).
4. Level induction: run lemma on fuel f with levelsOf D i ≤ f (Measure.child_levels_lt, CallSiteBounds.levelsOf_pos,
   levelsOf_root_le ≤ 12 ≤ valueFuel): At31 → At70 with acc ++ rest where proofLevels ... = .ok rest, or refusal
   label with .error c. Pass 0 via check_eq.
5. Compose: head → ctx_part → slot_part → call_value → work_part → loop → seg70_zero → (At30 1) → ... → seg70_one
   → ok exit; stepBound; Guarantees; equal via result_iff_walk + passes/check_eq + write_pass_ok + walk_length.

## Plan (invariant design)
- At31 (offset 275), pass P: regs above; stack slots; Keep; call-site Setup m M.read a; CtxWords; LevelState m M a lv w i s;
  reference level = valueLevel D m i s (top: valueLevelWalk_eq; child: childLevelWalk_eq + ChildMain.child_slot);
  fuel f with levelsOf D i ≤ f (Measure.child_levels_lt); t = D - used.
- One induction for both passes on proofLevels D m f (valueLevel D m i s) index t (pass 0 = checkLevels via check_eq).
- Pass 1 nodes: written k < used at branch + 24 + 32*(D-1-k) = acc[k].
- stepBound: 2 * (passes) with per level 60 + 110 + 5*index, per turn 40 + subS-sum.
