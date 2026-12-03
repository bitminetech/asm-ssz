import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Close6

/-!
The end of `ssz_subtree_root` after the closing loop (6220 exit, 6328 to 6372, then
6376 and LEAVE): `out` := `h` when pending, else frontier[depth] (`fin_part`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The facts of the end of the run. -/
structure FinOut (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (fin : State) (r : ByteArray) : Prop where
  rt : Returned e fin
  x0 : fin.readReg64 (x 0) = 0#64
  out : rootAt (fun p => fin.mem.read8 p) a.out = r
  walk : WalkOf m (valueLevel (SubtreeRoot.D m a) m a.node a.slot) (levelAt (fun p => fin.mem.read8 p) a.level)
  wsz : workSize (fun p => fin.mem.read8 p) a.work = workSize m a.work
  kept : ∀ p, ¬SubtreeRoot.writable m a p → ¬stack e p → fin.mem.read8 p = m p

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

/-- After a COPY32 into `out` from a node of the work area. -/
theorem fin_copy (he : SubtreeRoot.entry m a) (A : Adm e m a) {t f : State} {Fr : Frontier}
    (c0 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (I : Inv e m a t Fr) {src : Nat}
    (hs1 : a.work ≤ src) (hs2 : src + 32 ≤ a.work + sz m a)
    (hf : f.mem = copyMem t.mem (BitVec.ofNat 64 src) (BitVec.ofNat 64 a.out)) :
    rootAt (fun p => f.mem.read8 p) a.out = rootAt (fun p => t.mem.read8 p) src ∧
      WalkOf m (valueLevel (SubtreeRoot.D m a) m a.node a.slot) (levelAt (fun p => f.mem.read8 p) a.level) ∧
      workSize (fun p => f.mem.read8 p) a.work = workSize m a.work ∧
      ∀ p, ¬SubtreeRoot.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have oF : a.out + 32 ≤ 2 ^ 64 := by have := he.2.2.2.2.2.2.2.2.2.1.2; unfold Fits at this; exact this
  have h11 := he.2.2.2.2.2.2.2.2.2.2.1
  have h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := level_fit he
  unfold Ssz.Layout.Apart at h11 h13; unfold levelSize at h13
  have out : ∀ p, ¬Ssz.Layout.Within a.out 32 p → f.mem.read8 p = t.mem.read8 p := fun p hp => by
    rw [hf]; exact copy_out _ oF hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf]; exact rootAt_copy _ (by omega) oF (by unfold Ssz.Layout.Apart; omega)
  · rw [levelAt_same (m₁ := fun p => t.mem.read8 p) (fun i hi => out _ (by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    exact I.walk
  · rw [← I.wsz]
    apply u64At_same
    intro i hi
    exact out _ (by unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · intro p hw hs
    rw [out p (fun h => hw (Or.inl h))]
    have hnw : ¬Wall e m a p := by
      rintro (h | ⟨h1, h2⟩ | h)
      · exact hw h
      · exact hs (by rw [stack_iff A]; have := S0_toNat (room he A).1; omega)
      · exact hs (local_stack he A h)
    rw [c0.same p hnw, m0_byte he A hs]

def finTr0 (base S : BitVec 64) : List Event :=
  [pev base 6220 S, pev base 6224 S, aev base 6328 S false (S + 104#64), pev base 6332 S]

theorem fin_part (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : CSt e m a s1 t (dp m a) pend hc Fr) :
    ∃ fin evs, Walk e.base e.sha (e.state.readReg64 (x 30)) t fin evs ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 20 ∧
      FinOut e m a fin (if pend then hc else Fr (dp m a)) := by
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
  obtain ⟨u1, s1', c1', r1⟩ := step_cmp (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i6220
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 6328) c1' r1.pc (by decide)
    i6224 (by decide) (by rw [r1.pstate, C.x26, R.x22, cs_ofNat (by omega) (by omega)]; simp)
  have sp2 : u2.sp = S0 e.state := c2.sp.trans hs1
  obtain ⟨u3, s3, c3, r3⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i6328 (by decide)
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
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_taken (ret := e.state.readReg64 (x 30)) (d := 6360) c3 r3.pc (by decide)
      i6332 (by decide) (by rw [r3.val]; simp)
    have hN1 : a.work ≤ hN m a ∧ hN m a + 32 ≤ a.work + sz m a := by rw [hlw] at hlws; omega
    obtain ⟨u5, s5, c5, p5, m5, _⟩ := copy_seg (ret := e.state.readReg64 (x 30))
      (src := BitVec.ofNat 64 (hN m a)) (dst := BitVec.ofNat 64 a.out) c4 j4.pc (by decide) (by decide)
      (by decide) (by decide) i6360 i6364 i6368 i6372 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [j4.regs]; exact (regs_of so c3).x28) (by rw [j4.regs, x24])
      (by rw [j4.mem]; exact (srcOk hN1.1 hN1.2).1) (by rw [j4.mem]; exact wo) reg
    rw [j4.mem, m3] at m5
    obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A (Ctx.trans c1 c5 fl18) p5
    have hfm : fin.mem = copyMem t.mem (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 a.out) := by rw [finMem, m5]
    obtain ⟨o1, o2, o3, o4⟩ := fin_copy he A (Ctx.trans c1 C.ctx fl18) C.inv hN1.1 hN1.2 hfm
    refine ⟨fin, _, s1'.walk (s2.walk (s3.walk (s4.walk (s5.walk wT)))), ?_, ?_,
      ⟨rt, x0, by rw [o1, C.h]; rfl, o2, o3, o4⟩⟩
    · rw [hs1] at *
      have := g4.append ((gc 6360 hN1.1 hN1.2).append (good_tail he A))
      simpa only [finTr0, List.cons_append, List.nil_append, List.append_assoc] using this
    · simp only [List.length_append, copyTr, tailTr_length, List.length_cons, List.length_nil]; omega
  | false =>
    obtain ⟨u4, s4, c4, j4⟩ := step_cbnz_next (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i6332
      (by rw [r3.val]; rfl)
    obtain ⟨u5, s5, c5, r5⟩ := step_addl (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i6336 (by decide)
      (by decide) (by decide)
    have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (slot a (dp m a)) := by
      rw [r5.val, (regs_of so c4).x27, (regs_of so c4).x22, add_shl5]
      show _ = BitVec.ofNat 64 (subtreeSlotAt a.work (dp m a))
      unfold subtreeSlotAt; congr 1
    obtain ⟨f1, f2, f3, f4⟩ := slot_fit he (Nat.le_refl (dp m a))
    have hS1 : a.work ≤ slot a (dp m a) ∧ slot a (dp m a) + 32 ≤ a.work + sz m a := by omega
    obtain ⟨u6, s6, c6, p6, m6, _⟩ := copy_seg (ret := e.state.readReg64 (x 30))
      (src := BitVec.ofNat 64 (slot a (dp m a))) (dst := BitVec.ofNat 64 a.out) c5 r5.pc (by decide) (by decide)
      (by decide) (by decide) i6340 i6344 i6348 i6352 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) x10 (by rw [r5.other _ (by decide), j4.regs, x24])
      (by rw [r5.mem, j4.mem]; exact (srcOk hS1.1 hS1.2).1) (by rw [r5.mem, j4.mem]; exact wo) reg
    rw [r5.mem, j4.mem, m3] at m6
    obtain ⟨u7, s7, c7, j7⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 6376) c6 p6 (by decide) i6356
      (by decide)
    obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A (Ctx.trans c1 c7 fl18) j7.pc
    have hfm : fin.mem = copyMem t.mem (BitVec.ofNat 64 (slot a (dp m a))) (BitVec.ofNat 64 a.out) := by
      rw [finMem, j7.mem, m6]
    obtain ⟨o1, o2, o3, o4⟩ := fin_copy he A (Ctx.trans c1 C.ctx fl18) C.inv hS1.1 hS1.2 hfm
    refine ⟨fin, _, s1'.walk (s2.walk (s3.walk (s4.walk (s5.walk (s6.walk (s7.walk wT)))))), ?_, ?_,
      ⟨rt, x0, by rw [o1, C.inv.fr _ (Nat.le_refl _)]; rfl, o2, o3, o4⟩⟩
    · rw [hs1] at *
      have g5 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
          [pev e.base 6336 (S0 e.state)] := good_of_own fun ev hev => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev; subst hev; exact g0 _
      have g7 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
          [pev e.base 6356 (S0 e.state)] := good_of_own fun ev hev => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev; subst hev; exact g0 _
      have := g4.append (g5.append ((gc 6340 hS1.1 hS1.2).append (g7.append (good_tail he A))))
      simpa only [finTr0, List.cons_append, List.nil_append, List.append_assoc] using this
    · simp only [List.length_append, copyTr, tailTr_length, List.length_cons, List.length_nil]; omega

end

end Ssz.ARM64.ssz_subtree_root.T
