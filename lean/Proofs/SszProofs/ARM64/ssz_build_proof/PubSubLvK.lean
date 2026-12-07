import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubCloseTwo
import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubSetupX
import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubFinX
import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubMain

/-!
`ssz_build_proof` public trace, the exit of `ssz_subtree_root`: level bytes kept by the closing loop
(`close_loop_lv`), by the zero path (`zero_path_k`) and by the end (`fin_part_k`). Each is a copy of
the one-run lemma of the same name without `_k` that also concludes `LvK`: the first 80 bytes of
`level` are as before.
-/

namespace Ssz.ARM64.ssz_subtree_root.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem close_head_k (he : SubtreeRoot.entry m a) {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    (so : SOut e m a s1) {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier}
    (C : CSt e m a s1 t j pend hc Fr) (hj : j < dp m a) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeHeadTr e.base (S0 e.state)) ∧
      COut e m a s1 u 1528 j pend hc Fr ∧
      u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j ∧ LvK a t.mem u.mem := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  have hd := dp_le he
  have R := regs_of so C.ctx
  have C0 : COut e m a s1 t 1516 j pend hc Fr := ⟨C.ctx, C.pc, C.x26, C.pw, C.inv, C.h⟩
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1516
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i1520
    (by rw [r1.pstate, C.x26, R.x22, cs_ofNat (by omega) (by omega)]; simpa using hj)
  obtain ⟨u, s3, c3, r3⟩ := step_lsrv (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i1524 (by decide)
    (by decide)
  refine ⟨u, ?_, cout_same he C0 c3 r3.pc (by rw [r3.mem, j2.mem, r1.mem])
    (by rw [r3.other _ (by decide), j2.regs, r1.regs]), ?_⟩
  · have h := s1'.trans (s2.trans s3)
    rw [hs1] at h
    simpa only [closeHeadTr, List.cons_append, List.nil_append] using h
  · refine ⟨?_, LvK.of_eq (by rw [r3.mem, j2.mem, r1.mem])⟩
    rw [r3.val, j2.regs, j2.regs, r1.regs, r1.regs, R.x25, C.x26, shr_ofNat (by omega)]

theorem close_inc_k (he : SubtreeRoot.entry m a) {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1616 j pend hc Fr) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeIncTr e.base (S0 e.state)) ∧
      CSt e m a s1 u (j + 1) pend hc Fr ∧ LvK a t.mem u.mem := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  obtain ⟨u1, s1', c1', r1⟩ := step_addi (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1616 (by decide)
    (by decide)
  obtain ⟨u, s2, c2, j2⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1516) c1' r1.pc (by decide) i1620
    (by decide)
  have mu : u.mem = t.mem := by rw [j2.mem, r1.mem]
  refine ⟨u, ?_, ⟨c2, j2.pc, by rw [j2.regs, r1.val, C.x26, add_imm (k := 1) _ (by decide)], by rw [mu]; exact C.pw,
    inv_of_same he C.inv (fun p _ => by rw [mu]) (by have w := C.inv.walk; rw [← mu] at w; exact w)
      (fun h => by have w := C.inv.lwz h; rw [← mu] at w; exact w), by rw [← C.h, mu]⟩, LvK.of_eq mu⟩
  have h := s1'.trans s2
  rw [hs1] at h
  simpa only [closeIncTr, List.cons_append, List.nil_append] using h

theorem close_hash_k (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1568 j pend hc Fr)
    {L R : Nat} (hl : Node m a L) (hr : Node m a R)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 L) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 R) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1616 j pend (hashPair (rootAt (fun p => t.mem.read8 p) L) (rootAt (fun p => t.mem.read8 p) R)) Fr ∧
      LvK a t.mem u.mem := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  obtain ⟨u1, s1', c1', r1⟩ := step_mov (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1568 (by decide)
    (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i1572 (by decide)
    (by decide)
  have m2 : u2.mem = t.mem := by rw [r2.mem, r1.mem]
  have C2 := cout_same (o' := 1576) he C c2 r2.pc m2 (by rw [r2.other _ (by decide), r1.other _ (by decide)])
  obtain ⟨g, evs, sg, HO, entH, admH, cwH, lvH⟩ := hash_call_x (ret := e.state.readReg64 (x 30)) he A hz c1 c2 r2.pc (by decide) i1576
    (by rw [r2.pc]; bv_omega) hl hr
    (by rw [r2.other _ (by decide), r1.val]; exact (regs_of so C.ctx).x19)
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h1])
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h2])
    (by rw [r2.val]; exact (regs_of so c1').x28) C2.inv
  obtain ⟨u, s3, c3, j3⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1616) HO.ctx HO.pc (by decide) i1580
    (by decide)
  refine ⟨u, _, s1'.trans (s2.trans (sg.trans s3)), ⟨c3, j3.pc, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [j3.regs, HO.regs 26#5 (Or.inr ⟨by decide, by decide⟩), C2.x26]
  · rw [j3.mem, pw_after he A HO.loc, ← C.pw, m2]
  · exact inv_of_same he HO.inv (fun p _ => by rw [j3.mem]) (by have w := HO.inv.walk; rw [← j3.mem] at w; exact w)
      (fun h => by have w := HO.inv.lwz h; rw [← j3.mem] at w; exact w)
  · rw [j3.mem, HO.res, m2]
  · intro i hi
    rw [j3.mem, lvH i hi, m2]

theorem close_set_k (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1528 j pend hc Fr)
    (hj : j < dp m a) (x10 : t.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j)
    (hb : (mm m a).testBit j = true) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1616 j true
        (if pend then hashPair (Fr j) hc else hashPair (Fr j) (EthLib.Serialization.Ssz.zeroSubtree j)) Fr ∧
      LvK a t.mem u.mem := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  have hd := dp_le he
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  obtain ⟨u1, s1', c1', j1⟩ := step_tbz_next (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1528
    (by rw [x10, bit_ofNat (by omega), hb])
  obtain ⟨u2, s2, c2, r2⟩ := step_addl (ret := e.state.readReg64 (x 30)) c1' j1.pc (by decide) i1532 (by decide)
    (by decide) (by decide)
  rw [slot_val (regs_of so c1') (by rw [j1.regs, C.x26])] at r2
  have sp2 : u2.sp = S0 e.state := c2.sp.trans hs1
  obtain ⟨u3, s3, c3, r3⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1536 (by decide)
    (by decide) (by rw [sp2]; exact al) (by rw [sp2]; exact frame_rd he A (kOf c2) (c := 104) (by omega))
  rw [sp2, r2.mem, j1.mem, C.pw] at r3
  rw [sp2] at s3
  have C3 : COut e m a s1 u3 1540 j pend hc Fr := cout_same he C c3 r3.pc (by rw [r3.mem, r2.mem, j1.mem])
    (by rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs])
  have x1 : u3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (slot a j) := by rw [r3.other _ (by decide), r2.val]
  have hjN : Node m a (slot a j) := Or.inl ⟨j, (show j ≤ dp m a by omega), rfl⟩
  have g0 : ∀ o, OwnOk e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) (Bnd m a) (pev e.base o (S0 e.state)) :=
    fun o => ownOk_pev d
  cases pend with
  | true =>
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_taken (ret := e.state.readReg64 (x 30)) (d := 1564) c3 r3.pc (by decide)
      i1540 (by decide) (by rw [r3.val]; simp)
    obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i1564 (by decide)
      (by decide)
    have C5 := cout_same (o' := 1568) he C3 c5 r5.pc (by rw [r5.mem, j4.mem]) (by rw [r5.other _ (by decide), j4.regs])
    obtain ⟨u, evs, sg, CO, LK⟩ := close_hash_k he A hz c1 so C5 hjN (Or.inr (Or.inl rfl))
      (by rw [r5.other _ (by decide), j4.regs, x1]) (by rw [r5.val]; exact (regs_of so c4).x28)
    rw [C5.inv.fr j (by omega), C5.h] at CO
    exact ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans sg)))), CO,
      LvK.trans (LvK.of_eq (by rw [r5.mem, j4.mem, r3.mem, r2.mem, j1.mem])) LK⟩
  | false =>
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_next (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1540
      (by rw [r3.val]; rfl)
    have z := zero_ptr he A (Ctx.trans c1 c4 fl18)
    have x19 : u4.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := (regs_of so c4).x19
    obtain ⟨u5, s5, c5, r5⟩ := step_ldr (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i1544 (by decide)
      (by decide) (by rw [x19]; exact z.1)
    rw [x19, z.2] at r5
    rw [x19] at s5
    obtain ⟨u6, s6, c6, r6⟩ := step_addl (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1548 (by decide)
      (by decide) (by decide)
    rw [r5.val, r5.other _ (by decide), j4.regs, C3.x26, add_shl5] at r6
    obtain ⟨u7, s7, c7, r7⟩ := step_movz (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i1552 (by decide)
      (by decide)
    have sp7 : u7.sp = S0 e.state := c7.sp.trans hs1
    obtain ⟨u8, s8, c8, p8, m8, o8, _⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i1556
      (by rw [sp7]; exact al) (by rw [sp7]; exact frame_wr he A (kOf c7) (c := 104) (by omega))
      (fun p hp => by rw [sp7] at hp; exact Or.inr (Or.inr (local_within (c := 104) (by omega) (by omega) hp)))
    rw [sp7, r7.val, r7.mem, r6.mem, r5.mem, j4.mem] at m8
    rw [sp7] at s8
    obtain ⟨u9, s9, c9, j9⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1568) c8 p8 (by decide) i1560
      (by decide)
    have m9 : u9.mem = u3.mem.write64 (S0 e.state + BitVec.ofNat 64 104) ((0x0001#16).zeroExtend 64) := by
      rw [j9.mem, m8]
    have I9 : Inv e m a u9 Fr := inv_local he A hz C3.inv (c := 104) (Or.inr (Or.inl rfl)) m9
    have C9 : COut e m a s1 u9 1568 j true hc Fr :=
      ⟨c9, j9.pc, by rw [j9.regs, o8, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
          j4.regs, C3.x26],
        by rw [m9, read64_write64_same]; rfl, I9, by
          rw [← C3.h]
          apply rootAt_congr
          intro i hi
          show u9.mem.read8 _ = u3.mem.read8 _
          rw [m9, read8_write64_out]
          intro hw
          obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
          have hsz : sz m a = workSize m a.work := rfl
          have hb : Ssz.Layout.Within a.work (sz m a) (addr (hN m a + i)) := by
            unfold Ssz.Layout.Within addr; rw [hlw] at hlws; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          exact notStack A (Or.inr (Or.inr (Or.inl hb))) (frame_within he A (c := 104) (k := 8) (by omega) hw)⟩
    obtain ⟨u, evs, sg, CO, LK⟩ := close_hash_k he A hz c1 so C9 hjN
      (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      (by rw [j9.regs, o8, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs, x1])
      (by rw [j9.regs, o8, r7.other _ (by decide), r6.val])
    rw [I9.fr j (by omega), zero_mem he A (Ctx.trans c1 c9 fl18) (by omega)] at CO
    have lv0 : LvK a t.mem u3.mem := LvK.of_eq (by rw [r3.mem, r2.mem, j1.mem])
    have lv1 : LvK a u3.mem u9.mem := by rw [m9]; exact lvk_frame he A (c := 104) (by omega) _ _
    exact ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      sg)))))))), CO, LvK.trans lv0 (LvK.trans lv1 LK)⟩

theorem close_clear_k (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1528 j pend hc Fr)
    (hj : j < dp m a) (x10 : t.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j)
    (hb : (mm m a).testBit j = false) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1616 j pend
        (if pend then hashPair hc (EthLib.Serialization.Ssz.zeroSubtree j) else hc) Fr ∧
      LvK a t.mem u.mem := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  have hd := dp_le he
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  have g0 : ∀ o, OwnOk e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) (Bnd m a) (pev e.base o (S0 e.state)) :=
    fun o => ownOk_pev d
  obtain ⟨u1, s1', c1', j1⟩ := step_tbz_taken (ret := e.state.readReg64 (x 30)) (d := 1584) C.ctx C.pc (by decide)
    i1528 (by decide) (by rw [x10, bit_ofNat (by omega), hb])
  have sp1 : u1.sp = S0 e.state := c1'.sp.trans hs1
  obtain ⟨u2, s2, c2, r2⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c1' j1.pc (by decide) i1584 (by decide)
    (by decide) (by rw [sp1]; exact al) (by rw [sp1]; exact frame_rd he A (kOf c1') (c := 104) (by omega))
  rw [sp1, j1.mem, C.pw] at r2
  rw [sp1] at s2
  have mt2 : u2.mem = t.mem := by rw [r2.mem, j1.mem]
  have C2 : COut e m a s1 u2 1588 j pend hc Fr := cout_same he C c2 r2.pc mt2
    (by rw [r2.other _ (by decide), j1.regs])
  cases pend with
  | false =>
    obtain ⟨u, s3, c3, j3⟩ := step_cbz_taken (ret := e.state.readReg64 (x 30)) (d := 1616) c2 r2.pc (by decide)
      i1588 (by decide) (by rw [r2.val]; rfl)
    exact ⟨u, _, s1'.trans (s2.trans s3), cout_same he C2 c3 j3.pc j3.mem (j3.regs _), LvK.of_eq (by rw [j3.mem, r2.mem, j1.mem])⟩
  | true =>
    obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1588
      (by rw [r2.val]; simp)
    obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := e.state.readReg64 (x 30)) c3 j3.pc (by decide) i1592 (by decide)
      (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i1596 (by decide)
      (by decide)
    have z := zero_ptr he A (Ctx.trans c1 c5 fl18)
    have x19 : u5.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := (regs_of so c5).x19
    obtain ⟨u6, s6, c6, r6⟩ := step_ldr (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1600 (by decide)
      (by decide) (by rw [x19]; exact z.1)
    rw [x19, z.2] at r6
    rw [x19] at s6
    obtain ⟨u7, s7, c7, r7⟩ := step_addl (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i1604 (by decide)
      (by decide) (by decide)
    rw [r6.val, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), j3.regs, C2.x26,
      add_shl5] at r7
    obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i1608 (by decide)
      (by decide)
    have m8 : u8.mem = u2.mem := by rw [r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, j3.mem]
    have C8 := cout_same (o' := 1612) he C2 c8 r8.pc m8
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
        r4.other _ (by decide), j3.regs])
    obtain ⟨g, evs, sg, HO, entH, admH, cwH, lvH⟩ := hash_call_x (ret := e.state.readReg64 (x 30)) he A hz c1 c8 r8.pc (by decide) i1612
      (by rw [r8.pc]; bv_omega) (L := hN m a) (R := ctxZero m a.ctx + 32 * j) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val]
          exact (regs_of so c3).x19)
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.val]
          exact (regs_of so c4).x28)
      (by rw [r8.other _ (by decide), r7.val])
      (by rw [r8.val]; exact (regs_of so c7).x28) C8.inv
    refine ⟨g, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans sg))))))),
      ⟨HO.ctx, HO.pc, ?_, ?_, HO.inv, ?_⟩, ?_⟩
    · rw [HO.regs 26#5 (Or.inr ⟨by decide, by decide⟩), C8.x26]
    · rw [pw_after he A HO.loc, ← C8.pw]
    · rw [HO.res, C8.h, zero_mem he A (Ctx.trans c1 c8 fl18) (by omega)]; rfl
    · intro i hi
      rw [lvH i hi, m8, mt2]


theorem close_turn_lv (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : CSt e m a s1 t j pend hc Fr) (hj : j < dp m a) :
    ∃ u p' h' evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧ CSt e m a s1 u (j + 1) p' h' Fr ∧
      LvK a t.mem u.mem := by
  obtain ⟨v, sh, D, x, LK1⟩ := close_head_k he c1 so C hj
  by_cases hb : (mm m a).testBit j
  · obtain ⟨w, ev, ss, O, LK2⟩ := close_set_k he A hz c1 so D hj x hb
    obtain ⟨u, si, E, LK3⟩ := close_inc_k he c1 O
    exact ⟨u, true, _, _, sh.trans (ss.trans si), E, LK1.trans (LK2.trans LK3)⟩
  · have hb' : (mm m a).testBit j = false := by simpa using hb
    obtain ⟨w, ev, ss, O, LK2⟩ := close_clear_k he A hz c1 so D hj x hb'
    obtain ⟨u, si, E, LK3⟩ := close_inc_k he c1 O
    exact ⟨u, pend, _, _, sh.trans (ss.trans si), E, LK1.trans (LK2.trans LK3)⟩

theorem close_loop_lv (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {Fr : Frontier} :
    ∀ n j pend hc t, dp m a - j = n → j ≤ dp m a → CSt e m a s1 t j pend hc Fr →
      ∃ u p' h' evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧ CSt e m a s1 u (dp m a) p' h' Fr ∧
        LvK a t.mem u.mem
  | 0, j, pend, hc, t, hn, hj, C => by
    have hjd : j = dp m a := by omega
    rw [← hjd]
    exact ⟨t, pend, hc, [], Seg.nil _, C, LvK.refl a t.mem⟩
  | n + 1, j, pend, hc, t, hn, hj, C => by
    obtain ⟨u1, p1, h1, ev1, s1', N, LK1⟩ := close_turn_lv he A hz c1 so C (by omega)
    obtain ⟨u, p', h', ev2, s2', M, LK2⟩ := close_loop_lv he A hz c1 so n (j + 1) p1 h1 u1 (by omega) (by omega) N
    exact ⟨u, p', h', _, s1'.trans s2', M, LK1.trans LK2⟩

theorem close_start_k (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {Fr : Frontier} {hv : ByteArray} (L : LSt e m a s1 t (mm m a) Fr hv) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeStartTr e.base (S0 e.state)) ∧
      CSt e m a s1 u 0 false hv Fr ∧ LvK a t.mem u.mem := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have mmL : mm m a < 2 ^ 64 := by
    have h1 := Ssz.Proofs.Reference.MerkleWalkBounds.subtreeLeaves_le (cnt m a) (lo m a) (dp m a)
    have h2 := cnt_lt m a
    show subtreeLeaves (cnt m a) (lo m a) (dp m a) < 2 ^ 64
    omega
  have R := regs_of so L.ctx
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) L.ctx L.pc (by decide) i1384
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1508) c1' r1.pc (by decide)
    i1388 (by decide) (by rw [r1.pstate, L.x26, R.x25, cs_ofNat mmL mmL]; simp)
  have sp2 : u2.sp = S0 e.state := c2.sp.trans hs1
  obtain ⟨u3, s3, c3, p3, m3, o3, _⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i1508
    (by rw [sp2]; exact al)
    (by rw [sp2]; exact frame_wr he A ((enter_keep _).trans (Ctx.trans c1 c2 fl18).keep) (c := 104) (by omega))
    (fun p hp => by rw [sp2] at hp; exact Or.inr (Or.inr (local_within (c := 104) (by omega) (by omega) hp)))
  rw [sp2, show u2.readReg64 .xzr = 0#64 from rfl, j2.mem, r1.mem] at m3
  rw [sp2] at s3
  obtain ⟨u, s4, c4, r4⟩ := step_movz (ret := e.state.readReg64 (x 30)) c3 p3 (by decide) i1512 (by decide)
    (by decide)
  have mu : u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 104) 0#64 := by rw [r4.mem, m3]
  refine ⟨u, ?_, ⟨c4, r4.pc, by rw [r4.val]; rfl, ?_, inv_local he A hz L.inv (c := 104) (Or.inr (Or.inl rfl)) mu, ?_⟩, ?_⟩
  · have h := s1'.trans (s2.trans (s3.trans s4))
    rw [hs1] at h
    simpa only [closeStartTr, List.cons_append, List.nil_append] using h
  · rw [mu, read64_write64_same]; rfl
  · rw [← L.h]
    apply rootAt_congr
    intro i hi
    show u.mem.read8 _ = t.mem.read8 _
    rw [mu, read8_write64_out]
    intro hw
    obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
    have hsz : sz m a = workSize m a.work := rfl
    have hb : Ssz.Layout.Within a.work (sz m a) (addr (hN m a + i)) := by
      unfold Ssz.Layout.Within addr; rw [hlw] at hlws; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact notStack A (Or.inr (Or.inr (Or.inl hb))) (frame_within he A (c := 104) (k := 8) (by omega) hw)
  · rw [mu]; exact lvk_frame he A (c := 104) (by omega) _ _

/-- A copy to `out` keeps the `level` bytes. -/
theorem lvk_out (he : SubtreeRoot.entry m a) (M : Arm64.Memory) (S : Nat) :
    LvK a M (copyMem M (BitVec.ofNat 64 S) (BitVec.ofNat 64 a.out)) := by
  have oF : a.out + 32 ≤ 2 ^ 64 := by have := he.2.2.2.2.2.2.2.2.2.1.2; unfold Fits at this; exact this
  have h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := level_fit he
  unfold Ssz.Layout.Apart at h13; unfold levelSize at h13
  intro i hi
  exact copy_out _ oF (by
    unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

theorem fin_part_k (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : CSt e m a s1 t (dp m a) pend hc Fr) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) t fin
        (finTrX e.base (S0 e.state) (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a (dp m a)))
          (BitVec.ofNat 64 a.out) pend) ∧
      FinOut e m a fin (if pend then hc else Fr (dp m a)) ∧ LvK a t.mem fin.mem := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  have hd := dp_le he
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have oF : a.out + 32 ≤ 2 ^ 64 := by have := he.2.2.2.2.2.2.2.2.2.1.2; unfold Fits at this; exact this
  have R := regs_of so C.ctx
  have g0 : ∀ o, OwnOk e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) (Bnd m a) (pev e.base o (S0 e.state)) :=
    fun o => ownOk_pev d
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1516
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1624) c1' r1.pc (by decide)
    i1520 (by decide) (by rw [r1.pstate, C.x26, R.x22, cs_ofNat (by omega) (by omega)]; simp)
  have sp2 : u2.sp = S0 e.state := c2.sp.trans hs1
  obtain ⟨u3, s3, c3, r3⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i1624 (by decide)
    (by decide) (by rw [sp2]; exact al) (by rw [sp2]; exact frame_rd he A (kOf c2) (c := 104) (by omega))
  rw [sp2, j2.mem, r1.mem, C.pw] at r3
  rw [sp2] at s3
  have m3 : u3.mem = t.mem := by rw [r3.mem, j2.mem, r1.mem]
  have wo : ∀ k, k < 32 → u3.mem.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true := fun k hk =>
    perm_wr A (kOf c3) (Or.inl (within_offset_nat oF hk))
  have reg : ∀ p, Within (BitVec.ofNat 64 a.out) 32 p → Wall e m a p := fun p hp =>
    Or.inl (Or.inl ((within_nat_iff oF p).mp hp))
  have x24 : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out := (regs_of so c3).x24
  have g4 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (finTr0 e.base (S0 e.state)) :=
    good_of_own fun ev hev => by
      simp only [finTr0, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · exact g0 _
      · exact g0 _
      · exact ownOk_frame he A (c := 104) (by omega)
      · exact g0 _
  have srcOk : ∀ {S : Nat}, a.work ≤ S → S + 32 ≤ a.work + sz m a →
      (∀ k, k < 32 → u3.mem.canRead (BitVec.ofNat 64 S + BitVec.ofNat 64 k) 1 = true) ∧
      (∀ p, Within (BitVec.ofNat 64 S) 32 p → stack e p ∨ image e p ∨ SubtreeRoot.readable m a p ∨
        SubtreeRoot.writable m a p) := by
    intro S h1 h2
    refine ⟨fun k hk => perm_rd A (kOf c3) (Or.inr (Or.inr (Or.inl ?_))), fun p hp => Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ?_))))⟩
    · have := within_offset_nat (a := S) (n := 32) (by omega) hk
      unfold Ssz.Layout.Within at this ⊢; omega
    · rw [within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega
  have gc : ∀ {S : Nat} (o : Nat), a.work ≤ S → S + 32 ≤ a.work + sz m a →
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        (copyTr e.base o (S0 e.state) (BitVec.ofNat 64 S) (BitVec.ofNat 64 a.out)) := fun o h1 h2 =>
    good_copy d (srcOk h1 h2).2 (fun p hp => Or.inr (Or.inr (Or.inl ((within_nat_iff oF p).mp hp))))
  cases pend with
  | true =>
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_taken (ret := e.state.readReg64 (x 30)) (d := 1656) c3 r3.pc (by decide)
      i1628 (by decide) (by rw [r3.val]; simp)
    have hN1 : a.work ≤ hN m a ∧ hN m a + 32 ≤ a.work + sz m a := by rw [hlw] at hlws; omega
    obtain ⟨u5, s5, c5, p5, m5, _⟩ := copy_seg (ret := e.state.readReg64 (x 30))
      (src := BitVec.ofNat 64 (hN m a)) (dst := BitVec.ofNat 64 a.out) c4 j4.pc (by decide) (by decide)
      (by decide) (by decide) i1656 i1660 i1664 i1668 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [j4.regs]; exact (regs_of so c3).x28) (by rw [j4.regs, x24])
      (by rw [j4.mem]; exact (srcOk hN1.1 hN1.2).1) (by rw [j4.mem]; exact wo) reg
    rw [j4.mem, m3] at m5
    obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A (Ctx.trans c1 c5 fl18) p5
    have hfm : fin.mem = copyMem t.mem (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 a.out) := by rw [finMem, m5]
    obtain ⟨o1, o2, o3, o4⟩ := fin_copy he A (Ctx.trans c1 C.ctx fl18) C.inv hN1.1 hN1.2 hfm
    refine ⟨fin, ?_, ⟨rt, x0, by rw [o1, C.h]; rfl, o2, o3, o4⟩, by rw [hfm]; exact lvk_out he _ _⟩
    have h := s1'.walk (s2.walk (s3.walk (s4.walk (s5.walk wT))))
    rw [hs1] at h
    simpa only [finTrX, finTr0, List.cons_append, List.nil_append, List.append_assoc] using h
  | false =>
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_next (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1628
      (by rw [r3.val]; rfl)
    obtain ⟨u5, s5, c5, r5⟩ := step_addl (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i1632 (by decide)
      (by decide) (by decide)
    have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (slot a (dp m a)) := by
      rw [r5.val, (regs_of so c4).x27, (regs_of so c4).x22, add_shl5]
      show _ = BitVec.ofNat 64 (subtreeSlotAt a.work (dp m a))
      unfold subtreeSlotAt; congr 1
    obtain ⟨f1, f2, f3, f4⟩ := slot_fit he (Nat.le_refl (dp m a))
    have hS1 : a.work ≤ slot a (dp m a) ∧ slot a (dp m a) + 32 ≤ a.work + sz m a := by omega
    obtain ⟨u6, s6, c6, p6, m6, _⟩ := copy_seg (ret := e.state.readReg64 (x 30))
      (src := BitVec.ofNat 64 (slot a (dp m a))) (dst := BitVec.ofNat 64 a.out) c5 r5.pc (by decide) (by decide)
      (by decide) (by decide) i1636 i1640 i1644 i1648 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) x10 (by rw [r5.other _ (by decide), j4.regs, x24])
      (by rw [r5.mem, j4.mem]; exact (srcOk hS1.1 hS1.2).1) (by rw [r5.mem, j4.mem]; exact wo) reg
    rw [r5.mem, j4.mem, m3] at m6
    obtain ⟨u7, s7, c7, j7⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1672) c6 p6 (by decide) i1652
      (by decide)
    obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A (Ctx.trans c1 c7 fl18) j7.pc
    have hfm : fin.mem = copyMem t.mem (BitVec.ofNat 64 (slot a (dp m a))) (BitVec.ofNat 64 a.out) := by
      rw [finMem, j7.mem, m6]
    obtain ⟨o1, o2, o3, o4⟩ := fin_copy he A (Ctx.trans c1 C.ctx fl18) C.inv hS1.1 hS1.2 hfm
    refine ⟨fin, ?_, ⟨rt, x0, by rw [o1, C.inv.fr _ (Nat.le_refl _)]; rfl, o2, o3, o4⟩, by rw [hfm]; exact lvk_out he _ _⟩
    have h := s1'.walk (s2.walk (s3.walk (s4.walk (s5.walk (s6.walk (s7.walk wT))))))
    rw [hs1] at h
    simpa only [finTrX, finTr0, List.cons_append, List.nil_append, List.append_assoc] using h

theorem zero_path_k (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : cnt m a ≤ lo m a) {u : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u) (ho : HeadOut e.base e.state u) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) u fin
      (zTr e.base (S0 e.state) (rC e.state) (BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a)) (BitVec.ofNat 64 a.out)) ∧
      LvK a u.mem fin.mem := by
  have r := room he A
  have hd := dp_le he
  obtain ⟨_, hW, hhN, hlw, hlws, _, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have sz72 : 72 ≤ workSize m a.work ∧ a.work + workSize m a.work < 2 ^ 64 := by
    rw [← hsz]; rw [hlw, hhN] at hlws; omega
  have zF := zero_fits he
  have cF := ctx_fits he
  have ft := fit A
  have kU : Keep e.state.mem u.mem := (enter_keep _).trans c.keep
  -- 1276: b.lo falls through
  have fails : ConditionHolds .CC u.pstate = false := by
    rw [ho.pstate, lo_val he A, cnt_val he A, cc_ofNat (lo_lt m a) (cnt_lt m a)]
    simp only [decide_eq_false_iff_not, Nat.not_lt]; exact hz
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c ho.pc (by decide) i1276 fails
  -- 1280: x10 := ctx.zero
  have okZ : RdOk (s0 e.state) (W0 e.state) (rC e.state + 40#64) := by
    rw [show rC e.state + 40#64 = rC e.state + BitVec.ofNat 64 40 from rfl, rC_add A 40]
    exact rdok_w0 he A (by omega) (ctx_rd he (k := 40) (by omega))
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1280 (by decide)
    (by decide) (by rw [j1.regs, ho.x19]) okZ
  rw [zero_val he A] at r2
  -- 1284: x10 += depth << 5
  obtain ⟨u3, s3, c3, r3⟩ := step_addl (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1284 (by decide)
    (by decide) (by decide)
  have x10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a) := by
    rw [r3.val, r2.val, r2.other _ (by decide), j1.regs, ho.x22, dp_val he A, add_shl5]
  have x24 : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out := by
    rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs, ho.x24]; exact reg4 A
  have m3 : u3.mem = (s0 e.state).mem := by rw [r3.mem, r2.mem, j1.mem, ho.mem]
  have k3 : Keep e.state.mem u3.mem := (enter_keep _).trans c3.keep
  have oF : a.out + 32 ≤ 2 ^ 64 := by have := he.2.2.2.2.2.2.2.2.2.1.2; unfold Fits at this; exact this
  have srcR : ∀ p, Ssz.Layout.Within (ctxZero m a.ctx + 32 * dp m a) 32 p → SubtreeRoot.readable m a p :=
    zero_rd he hd
  -- COPY32 out <- zero[depth]
  obtain ⟨u4, s4, c4, p4, m4, _⟩ := copy_seg (ret := e.state.readReg64 (x 30))
    (c3.widen (fun p h => w0_wall (Bnd m a) (SubtreeRoot.writable m a) h)) r3.pc
    (by decide) (by decide) (by decide) (by decide) i1288 i1292 i1296 i1300 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) x10 x24
    (fun k hk => perm_rd A k3 (Or.inl (srcR _ (within_offset_nat (by omega) hk))))
    (fun k hk => perm_wr A k3 (Or.inl (within_offset_nat oF hk)))
    (fun p hp => Or.inl (Or.inl ((within_nat_iff oF p).mp hp)))
  -- 1304: b 90f
  obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1672) c4 p4 (by decide) i1304 (by decide)
  obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A c5 j5.pc
  have hfm : fin.mem = copyMem u3.mem (BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a)) (BitVec.ofNat 64 a.out) := by
    rw [finMem, j5.mem, m4]
  refine ⟨fin, by simpa only [zTr, List.cons_append, List.nil_append, List.append_assoc] using s1.walk (s2.walk (s3.walk (s4.walk (s5.walk wT)))), ?_⟩
  rw [hfm]
  exact LvK.trans (LvK.of_eq (by rw [r3.mem, r2.mem, j1.mem])) (lvk_out he _ _)

end

end Ssz.ARM64.ssz_subtree_root.T
