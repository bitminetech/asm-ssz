import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Close4

/-!
The closing loop of `ssz_subtree_root`, bit `j` of `m` clear (6232, 6288 to 6316):
`h` := hash(h, zero[j]) when pending, else nothing (`close_clear`).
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

theorem close_clear (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 6232 j pend hc Fr)
    (hj : j < dp m a) (x10 : t.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (mm m a) >>> j)
    (hb : (mm m a).testBit j = false) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 6320 j pend
        (if pend then hashPair hc (EthLib.Serialization.Ssz.zeroSubtree j) else hc) Fr ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 6302 := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  have hd := dp_le he
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  have g0 : ∀ o, OwnOk e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) (Bnd m a) (pev e.base o (S0 e.state)) :=
    fun o => ownOk_pev d
  obtain ⟨u1, s1', c1', j1⟩ := step_tbz_taken (ret := e.state.readReg64 (x 30)) (d := 6288) C.ctx C.pc (by decide)
    i6232 (by decide) (by rw [x10, bit_ofNat (by omega), hb])
  have sp1 : u1.sp = S0 e.state := c1'.sp.trans hs1
  obtain ⟨u2, s2, c2, r2⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c1' j1.pc (by decide) i6288 (by decide)
    (by decide) (by rw [sp1]; exact al) (by rw [sp1]; exact frame_rd he A (kOf c1') (c := 104) (by omega))
  rw [sp1, j1.mem, C.pw] at r2
  rw [sp1] at s2
  have C2 : COut e m a s1 u2 6292 j pend hc Fr := cout_same he C c2 r2.pc (by rw [r2.mem, j1.mem])
    (by rw [r2.other _ (by decide), j1.regs])
  cases pend with
  | false =>
    obtain ⟨u, s3, c3, j3⟩ := step_cbz_taken (ret := e.state.readReg64 (x 30)) (d := 6320) c2 r2.pc (by decide)
      i6292 (by decide) (by rw [r2.val]; rfl)
    refine ⟨u, _, s1'.trans (s2.trans s3), cout_same he C2 c3 j3.pc j3.mem (j3.regs _), ?_, by simp⟩
    rw [hs1] at *
    apply good_of_own
    intro ev hev
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact g0 _
    · exact ownOk_frame he A (c := 104) (by omega)
    · exact g0 _
  | true =>
    obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i6292
      (by rw [r2.val]; simp)
    obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := e.state.readReg64 (x 30)) c3 j3.pc (by decide) i6296 (by decide)
      (by decide)
    obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i6300 (by decide)
      (by decide)
    have z := zero_ptr he A (Ctx.trans c1 c5 fl18)
    have x19 : u5.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := (regs_of so c5).x19
    obtain ⟨u6, s6, c6, r6⟩ := step_ldr (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i6304 (by decide)
      (by decide) (by rw [x19]; exact z.1)
    rw [x19, z.2] at r6
    rw [x19] at s6
    obtain ⟨u7, s7, c7, r7⟩ := step_addl (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i6308 (by decide)
      (by decide) (by decide)
    rw [r6.val, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), j3.regs, C2.x26,
      add_shl5] at r7
    obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i6312 (by decide)
      (by decide)
    have m8 : u8.mem = u2.mem := by rw [r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, j3.mem]
    have C8 := cout_same (o' := 6316) he C2 c8 r8.pc m8
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
        r4.other _ (by decide), j3.regs])
    obtain ⟨g, evs, sg, HO⟩ := hash_call (ret := e.state.readReg64 (x 30)) he A hz c1 c8 r8.pc (by decide) i6316
      (by rw [r8.pc]; bv_omega) (L := hN m a) (R := ctxZero m a.ctx + 32 * j) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val]
          exact (regs_of so c3).x19)
      (by rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.val]
          exact (regs_of so c4).x28)
      (by rw [r8.other _ (by decide), r7.val])
      (by rw [r8.val]; exact (regs_of so c7).x28) C8.inv
    refine ⟨g, _, s1'.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans sg))))))),
      ⟨HO.ctx, HO.pc, ?_, ?_, HO.inv, ?_⟩, ?_, ?_⟩
    · rw [HO.regs 26#5 (Or.inr ⟨by decide, by decide⟩), C8.x26]
    · rw [pw_after he A HO.loc, ← C8.pw]
    · rw [HO.res, C8.h, zero_mem he A (Ctx.trans c1 c8 fl18) (by omega)]; rfl
    · rw [hs1] at *
      have g1 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
          [pev e.base 6232 (S0 e.state), aev e.base 6288 (S0 e.state) false (S0 e.state + 104#64),
            pev e.base (6288 + 4) (S0 e.state), pev e.base (6288 + 4 + 4) (S0 e.state),
            pev e.base (6288 + 4 + 4 + 4) (S0 e.state),
            aev e.base (6288 + 4 + 4 + 4 + 4) (S0 e.state) false (BitVec.ofNat 64 a.ctx + 40#64),
            pev e.base (6288 + 4 + 4 + 4 + 4 + 4) (S0 e.state), pev e.base (6288 + 4 + 4 + 4 + 4 + 4 + 4) (S0 e.state)] :=
        good_of_own fun ev hev => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact g0 _
          · exact ownOk_frame he A (c := 104) (by omega)
          · exact g0 _
          · exact g0 _
          · exact g0 _
          · have cF := ctx_fits he
            exact ownOk_rd he A (N := a.ctx + 40) (by rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
              ← BitVec.ofNat_add]) (by omega) (ctx_rd he (k := 40) (by omega))
          · exact g0 _
          · exact g0 _
      have := g1.append HO.good
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
    · have := HO.steps
      simp only [List.length_append, List.length_cons, List.length_nil]; omega

end

end Ssz.ARM64.ssz_subtree_root.T
