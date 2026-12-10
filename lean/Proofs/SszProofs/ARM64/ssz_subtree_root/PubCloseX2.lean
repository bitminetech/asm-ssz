import SszProofs.ARM64.ssz_subtree_root.PubCloseX
import SszProofs.ARM64.ssz_subtree_root.PubTurnX
import SszProofs.ARM64.ssz_subtree_root.Close6

/-!
`close_set_x` and `close_clear_x`: the two branches of a closing turn of
`ssz_subtree_root` with exact event lists (`HashEv` when a hash call is made). Copies of
`close_set` and `close_clear` with the event list in the statement.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The own events of a set bit before the hash call's arguments. -/
def csPre (base S C : BitVec 64) : Bool → List Event
  | true => [pev base 1736 S, pev base 1740 S, aev base 1744 S false (S + 104#64), pev base 1748 S, pev base 1772 S]
  | false => [pev base 1736 S, pev base 1740 S, aev base 1744 S false (S + 104#64), pev base 1748 S,
      aev base 1752 S false (C + 40#64), pev base 1756 S, pev base 1760 S, aev base 1764 S true (S + 104#64),
      pev base 1768 S]

/-- The own events of a clear bit without a pending node. -/
def ccF (base S : BitVec 64) : List Event :=
  [pev base 1736 S, aev base 1792 S false (S + 104#64), pev base 1796 S]

/-- The own events of a clear bit with a pending node, before the hash call. -/
def ccT (base S C : BitVec 64) : List Event :=
  [pev base 1736 S, aev base 1792 S false (S + 104#64), pev base 1796 S, pev base 1800 S, pev base 1804 S,
    aev base 1808 S false (C + 40#64), pev base 1812 S, pev base 1816 S]

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem close_set_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1736 j pend hc Fr)
    (hj : j < dp m a) (x10 : t.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j)
    (hb : (mm m a).testBit j = true) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1824 j true
        (if pend then hashPair (Fr j) hc else hashPair (Fr j) (EthLib.Serialization.Ssz.zeroSubtree j)) Fr ∧
      HashEv e m a 1784 0xfffffffffffff908#64 (slot a j) (cond pend (hN m a) (ctxZero m a.ctx + 32 * j))
        (csPre e.base (S0 e.state) (BitVec.ofNat 64 a.ctx) pend ++
          [pev e.base 1776 (S0 e.state), pev e.base 1780 (S0 e.state)]) [pev e.base 1788 (S0 e.state)] evs ∧
      LvK a t.mem u.mem := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  have hd := dp_le he
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  obtain ⟨u1, s1', c1', j1⟩ := step_tbz_next (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1736
    (by rw [x10, bit_ofNat (by omega), hb])
  obtain ⟨u2, s2, c2, r2⟩ := step_addl (ret := e.state.readReg64 (x 30)) c1' j1.pc (by decide) i1740 (by decide)
    (by decide) (by decide)
  rw [slot_val (regs_of so c1') (by rw [j1.regs, C.x26])] at r2
  have sp2 : u2.sp = S0 e.state := c2.sp.trans hs1
  obtain ⟨u3, s3, c3, r3⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1744 (by decide)
    (by decide) (by rw [sp2]; exact al) (by rw [sp2]; exact frame_rd he A (kOf c2) (c := 104) (by omega))
  rw [sp2, r2.mem, j1.mem, C.pw] at r3
  rw [sp2] at s3
  have C3 : COut e m a s1 u3 1748 j pend hc Fr := cout_same he C c3 r3.pc (by rw [r3.mem, r2.mem, j1.mem])
    (by rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs])
  have x1 : u3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (slot a j) := by rw [r3.other _ (by decide), r2.val]
  have hjN : Node m a (slot a j) := Or.inl ⟨j, (show j ≤ dp m a by omega), rfl⟩
  have g0 : ∀ o, OwnOk e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) (Bnd m a) (pev e.base o (S0 e.state)) :=
    fun o => ownOk_pev d
  cases pend with
  | true =>
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_taken (ret := e.state.readReg64 (x 30)) (d := 1772) c3 r3.pc (by decide)
      i1748 (by decide) (by rw [r3.val]; simp)
    obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i1772 (by decide)
      (by decide)
    have C5 := cout_same (o' := 1776) he C3 c5 r5.pc (by rw [r5.mem, j4.mem]) (by rw [r5.other _ (by decide), j4.regs])
    obtain ⟨u, evs, sg, CO, HE, lvK⟩ := close_hash_x he A hz c1 so C5 hjN (Or.inr (Or.inl rfl))
      (by rw [r5.other _ (by decide), j4.regs, x1]) (by rw [r5.val]; exact (regs_of so c4).x28)
    rw [C5.inv.fr j (by omega), C5.h] at CO
    have m5 : u5.mem = t.mem := by rw [r5.mem, j4.mem, r3.mem, r2.mem, j1.mem]
    exact ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans sg)))), CO, HE.prepend _ (by simp only [hs1, csPre, List.cons_append, List.nil_append, List.append_assoc]),
      by rw [← m5]; exact lvK⟩
  | false =>
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_next (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1748
      (by rw [r3.val]; rfl)
    have z := zero_ptr he A (Ctx.trans c1 c4 fl18)
    have x19 : u4.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := (regs_of so c4).x19
    obtain ⟨u5, s5, c5, r5⟩ := step_ldr (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i1752 (by decide)
      (by decide) (by rw [x19]; exact z.1)
    rw [x19, z.2] at r5
    rw [x19] at s5
    obtain ⟨u6, s6, c6, r6⟩ := step_addl (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1756 (by decide)
      (by decide) (by decide)
    rw [r5.val, r5.other _ (by decide), j4.regs, C3.x26, add_shl5] at r6
    obtain ⟨u7, s7, c7, r7⟩ := step_movz (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i1760 (by decide)
      (by decide)
    have sp7 : u7.sp = S0 e.state := c7.sp.trans hs1
    obtain ⟨u8, s8, c8, p8, m8, o8, _⟩ := step_str_sp (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i1764
      (by rw [sp7]; exact al) (by rw [sp7]; exact frame_wr he A (kOf c7) (c := 104) (by omega))
      (fun p hp => by rw [sp7] at hp; exact Or.inr (Or.inr (local_within (c := 104) (by omega) (by omega) hp)))
    rw [sp7, r7.val, r7.mem, r6.mem, r5.mem, j4.mem] at m8
    rw [sp7] at s8
    obtain ⟨u9, s9, c9, j9⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1776) c8 p8 (by decide) i1768
      (by decide)
    have m9 : u9.mem = u3.mem.write64 (S0 e.state + BitVec.ofNat 64 104) ((0x0001#16).zeroExtend 64) := by
      rw [j9.mem, m8]
    have I9 : Inv e m a u9 Fr := inv_local he A hz C3.inv (c := 104) (Or.inr (Or.inl rfl)) m9
    have C9 : COut e m a s1 u9 1776 j true hc Fr :=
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
    obtain ⟨u, evs, sg, CO, HE, lvK⟩ := close_hash_x he A hz c1 so C9 hjN
      (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      (by rw [j9.regs, o8, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs, x1])
      (by rw [j9.regs, o8, r7.other _ (by decide), r6.val])
    rw [I9.fr j (by omega), zero_mem he A (Ctx.trans c1 c9 fl18) (by omega)] at CO
    exact ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      sg)))))))), CO, HE.prepend _ (by simp only [hs1, csPre, List.cons_append, List.nil_append, List.append_assoc]),
      LvK.trans (LvK.of_eq (show u3.mem = t.mem by rw [r3.mem, r2.mem, j1.mem]))
        (LvK.trans (by rw [m9]; exact lvk_frame he A (c := 104) (by omega) u3.mem _) lvK)⟩

theorem close_clear_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1736 j pend hc Fr)
    (hj : j < dp m a) (x10 : t.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j)
    (hb : (mm m a).testBit j = false) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1824 j pend
        (if pend then hashPair hc (EthLib.Serialization.Ssz.zeroSubtree j) else hc) Fr ∧
      (pend = false → evs = ccF e.base (S0 e.state)) ∧
      (pend = true → HashEv e m a 1820 0xfffffffffffff8e4#64 (hN m a) (ctxZero m a.ctx + 32 * j)
        (ccT e.base (S0 e.state) (BitVec.ofNat 64 a.ctx)) [] evs) ∧ LvK a t.mem u.mem := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  have hd := dp_le he
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  have g0 : ∀ o, OwnOk e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) (Bnd m a) (pev e.base o (S0 e.state)) :=
    fun o => ownOk_pev d
  obtain ⟨u1, s1', c1', j1⟩ := step_tbz_taken (ret := e.state.readReg64 (x 30)) (d := 1792) C.ctx C.pc (by decide)
    i1736 (by decide) (by rw [x10, bit_ofNat (by omega), hb])
  have sp1 : u1.sp = S0 e.state := c1'.sp.trans hs1
  obtain ⟨u2, s2, c2, r2⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c1' j1.pc (by decide) i1792 (by decide)
    (by decide) (by rw [sp1]; exact al) (by rw [sp1]; exact frame_rd he A (kOf c1') (c := 104) (by omega))
  rw [sp1, j1.mem, C.pw] at r2
  rw [sp1] at s2
  have C2 : COut e m a s1 u2 1796 j pend hc Fr := cout_same he C c2 r2.pc (by rw [r2.mem, j1.mem])
    (by rw [r2.other _ (by decide), j1.regs])
  cases pend with
  | false =>
    obtain ⟨u, s3, c3, j3⟩ := step_cbz_taken (ret := e.state.readReg64 (x 30)) (d := 1824) c2 r2.pc (by decide)
      i1796 (by decide) (by rw [r2.val]; rfl)
    exact ⟨u, _, s1'.trans (s2.trans s3), cout_same he C2 c3 j3.pc j3.mem (j3.regs _),
      fun _ => by simp only [hs1, ccF, List.cons_append, List.nil_append, List.append_assoc],
      fun h => absurd h (by decide),
      LvK.of_eq (show u.mem = t.mem by rw [j3.mem, r2.mem, j1.mem])⟩
  | true =>
    obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1796
      (by rw [r2.val]; simp)
    obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := e.state.readReg64 (x 30)) c3 j3.pc (by decide) i1800 (by decide)
      (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i1804 (by decide)
      (by decide)
    have z := zero_ptr he A (Ctx.trans c1 c5 fl18)
    have x19 : u5.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := (regs_of so c5).x19
    obtain ⟨u6, s6, c6, r6⟩ := step_ldr (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1808 (by decide)
      (by decide) (by rw [x19]; exact z.1)
    rw [x19, z.2] at r6
    rw [x19] at s6
    obtain ⟨u7, s7, c7, r7⟩ := step_addl (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i1812 (by decide)
      (by decide) (by decide)
    rw [r6.val, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), j3.regs, C2.x26,
      add_shl5] at r7
    obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i1816 (by decide)
      (by decide)
    have m8 : u8.mem = u2.mem := by rw [r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, j3.mem]
    have C8 := cout_same (o' := 1820) he C2 c8 r8.pc m8
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
        r4.other _ (by decide), j3.regs])
    obtain ⟨g, evs, sg, HO, entH, admH, cwH, lvH⟩ := hash_call_x (ret := e.state.readReg64 (x 30)) he A hz c1 c8 r8.pc (by decide) i1820
      (by rw [r8.pc]; bv_omega) (L := hN m a) (R := ctxZero m a.ctx + 32 * j) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val]
          exact (regs_of so c3).x19)
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.val]
          exact (regs_of so c4).x28)
      (by rw [r8.other _ (by decide), r7.val])
      (by rw [r8.val]; exact (regs_of so c7).x28) C8.inv
    refine ⟨g, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans sg))))))),
      ⟨HO.ctx, HO.pc, ?_, ?_, HO.inv, ?_⟩, fun h => absurd h (by decide),
      fun _ => ⟨u8, g, evs, ?_, Ctx.trans c1 c8 fl18, r8.pc, entH, admH, cwH⟩, ?_⟩
    · rw [HO.regs 26#5 (Or.inr ⟨by decide, by decide⟩), C8.x26]
    · rw [pw_after he A HO.loc, ← C8.pw]
    · rw [HO.res, C8.h, zero_mem he A (Ctx.trans c1 c8 fl18) (by omega)]; rfl
    · simp only [hs1, ccT, List.cons_append, List.nil_append, List.append_assoc, List.append_nil]
    · intro i hi; rw [lvH i hi, m8, r2.mem, j1.mem]

end

end Ssz.ARM64.ssz_subtree_root
