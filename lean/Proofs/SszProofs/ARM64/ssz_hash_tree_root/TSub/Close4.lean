import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Close3

/-!
The closing loop of `ssz_subtree_root`, bit `j` of `m` set (1528 to 1580):
`h` := hash(frontier[j], zero[j]) and `pending` := 1 when not pending, else
`h` := hash(frontier[j], h) (`close_set`).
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

theorem slot_val {t : State} (R : Regs e m a t) {j : Nat} (hj : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j) :
    t.readReg64 (.gpr 27#5) + t.readReg64 (.gpr 26#5) <<< 5 = BitVec.ofNat 64 (slot a j) := by
  rw [R.x27, hj, add_shl5]
  show _ = BitVec.ofNat 64 (subtreeSlotAt a.work j)
  unfold subtreeSlotAt; congr 1

theorem close_set (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1528 j pend hc Fr)
    (hj : j < dp m a) (x10 : t.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j)
    (hb : (mm m a).testBit j = true) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1616 j true
        (if pend then hashPair (Fr j) hc else hashPair (Fr j) (EthLib.Serialization.Ssz.zeroSubtree j)) Fr ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 6306 := by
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
    obtain ⟨u, evs, sg, CO, gH, lH⟩ := close_hash he A hz c1 so C5 hjN (Or.inr (Or.inl rfl))
      (by rw [r5.other _ (by decide), j4.regs, x1]) (by rw [r5.val]; exact (regs_of so c4).x28)
    rw [C5.inv.fr j (by omega), C5.h] at CO
    refine ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans sg)))), CO, ?_, ?_⟩
    · rw [hs1] at *
      have g1 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
          [pev e.base 1528 (S0 e.state), pev e.base (1528 + 4) (S0 e.state),
            aev e.base (1528 + 4 + 4) (S0 e.state) false (S0 e.state + 104#64), pev e.base (1528 + 4 + 4 + 4) (S0 e.state),
            pev e.base 1564 (S0 e.state)] :=
        good_of_own fun ev hev => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl
          · exact g0 _
          · exact g0 _
          · exact ownOk_frame he A (c := 104) (by omega)
          · exact g0 _
          · exact g0 _
      have := g1.append gH
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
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
    obtain ⟨u, evs, sg, CO, gH, lH⟩ := close_hash he A hz c1 so C9 hjN
      (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      (by rw [j9.regs, o8, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs, x1])
      (by rw [j9.regs, o8, r7.other _ (by decide), r6.val])
    rw [I9.fr j (by omega), zero_mem he A (Ctx.trans c1 c9 fl18) (by omega)] at CO
    refine ⟨u, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      sg)))))))), CO, ?_, ?_⟩
    · rw [hs1] at *
      have g1 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
          [pev e.base 1528 (S0 e.state), pev e.base (1528 + 4) (S0 e.state),
            aev e.base (1528 + 4 + 4) (S0 e.state) false (S0 e.state + 104#64), pev e.base (1528 + 4 + 4 + 4) (S0 e.state),
            aev e.base 1544 (S0 e.state) false (BitVec.ofNat 64 a.ctx + 40#64), pev e.base (1544 + 4) (S0 e.state),
            pev e.base (1544 + 4 + 4) (S0 e.state),
            aev e.base (1544 + 4 + 4 + 4) (S0 e.state) true (S0 e.state + 104#64),
            pev e.base (1544 + 4 + 4 + 4 + 4) (S0 e.state)] :=
        good_of_own fun ev hev => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact g0 _
          · exact g0 _
          · exact ownOk_frame he A (c := 104) (by omega)
          · exact g0 _
          · have cF := ctx_fits he
            exact ownOk_rd he A (N := a.ctx + 40) (by rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
              ← BitVec.ofNat_add]) (by omega) (ctx_rd he (k := 40) (by omega))
          · exact g0 _
          · exact g0 _
          · exact ownOk_frame he A (c := 104) (by omega)
          · exact g0 _
      have := g1.append gH
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

end

end Ssz.ARM64.ssz_subtree_root.T
