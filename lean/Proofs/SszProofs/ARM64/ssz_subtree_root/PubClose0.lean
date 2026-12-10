import SszProofs.ARM64.ssz_subtree_root.PubCloseX2

/-!
`close_start`, `close_head` and `close_inc` of the closing loop with one more conclusion:
the first 80 bytes of `level` are kept (`LvK`), for the `level` equality of the two-run proof.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem close_start_lv (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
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
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) L.ctx L.pc (by decide) i1592
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1716) c1' r1.pc (by decide)
    i1596 (by decide) (by rw [r1.pstate, L.x26, R.x25, cs_ofNat mmL mmL]; simp)
  have sp2 : u2.sp = S0 e.state := c2.sp.trans hs1
  obtain ⟨u3, s3, c3, p3, m3, o3, _⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i1716
    (by rw [sp2]; exact al)
    (by rw [sp2]; exact frame_wr he A ((enter_keep _).trans (Ctx.trans c1 c2 fl18).keep) (c := 104) (by omega))
    (fun p hp => by rw [sp2] at hp; exact Or.inr (Or.inr (local_within (c := 104) (by omega) (by omega) hp)))
  rw [sp2, show u2.readReg64 .xzr = 0#64 from rfl, j2.mem, r1.mem] at m3
  rw [sp2] at s3
  obtain ⟨u, s4, c4, r4⟩ := step_movz (ret := e.state.readReg64 (x 30)) c3 p3 (by decide) i1720 (by decide)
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
  · rw [mu]; exact lvk_frame he A (c := 104) (by omega) t.mem _

theorem close_head_lv (he : SubtreeRoot.entry m a) {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    (so : SOut e m a s1) {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier}
    (C : CSt e m a s1 t j pend hc Fr) (hj : j < dp m a) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeHeadTr e.base (S0 e.state)) ∧
      COut e m a s1 u 1736 j pend hc Fr ∧
      u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j ∧ LvK a t.mem u.mem := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  have hd := dp_le he
  have R := regs_of so C.ctx
  have C0 : COut e m a s1 t 1724 j pend hc Fr := ⟨C.ctx, C.pc, C.x26, C.pw, C.inv, C.h⟩
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1724
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i1728
    (by rw [r1.pstate, C.x26, R.x22, cs_ofNat (by omega) (by omega)]; simpa using hj)
  obtain ⟨u, s3, c3, r3⟩ := step_lsrv (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i1732 (by decide)
    (by decide)
  refine ⟨u, ?_, cout_same he C0 c3 r3.pc (by rw [r3.mem, j2.mem, r1.mem])
    (by rw [r3.other _ (by decide), j2.regs, r1.regs]), ?_,
    LvK.of_eq (by rw [r3.mem, j2.mem, r1.mem])⟩
  · have h := s1'.trans (s2.trans s3)
    rw [hs1] at h
    simpa only [closeHeadTr, List.cons_append, List.nil_append] using h
  · rw [r3.val, j2.regs, j2.regs, r1.regs, r1.regs, R.x25, C.x26, shr_ofNat (by omega)]

theorem close_inc_lv (he : SubtreeRoot.entry m a) {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1824 j pend hc Fr) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (closeIncTr e.base (S0 e.state)) ∧
      CSt e m a s1 u (j + 1) pend hc Fr ∧ LvK a t.mem u.mem := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  obtain ⟨u1, s1', c1', r1⟩ := step_addi (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1824 (by decide)
    (by decide)
  obtain ⟨u, s2, c2, j2⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1724) c1' r1.pc (by decide) i1828
    (by decide)
  have mu : u.mem = t.mem := by rw [j2.mem, r1.mem]
  refine ⟨u, ?_, ⟨c2, j2.pc, by rw [j2.regs, r1.val, C.x26, add_imm (k := 1) _ (by decide)], by rw [mu]; exact C.pw,
    inv_of_same he C.inv (fun p _ => by rw [mu]) (by have w := C.inv.walk; rw [← mu] at w; exact w)
      (fun h => by have w := C.inv.lwz h; rw [← mu] at w; exact w), by rw [← C.h, mu]⟩, LvK.of_eq mu⟩
  · have h := s1'.trans s2
    rw [hs1] at h
    simpa only [closeIncTr, List.cons_append, List.nil_append] using h

end

end Ssz.ARM64.ssz_subtree_root
