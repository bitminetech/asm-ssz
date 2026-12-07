import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubMergeX
/-!
`merge_end_x` and `store_part_x`: `merge_end` and `store_part` that also give the memory
after them, for the `level` bytes in the two-run proof (`lvk_copy`). Copies with one more
conclusion.
-/

namespace Ssz.ARM64.ssz_subtree_root.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

/-- The copy of `h` into a frontier slot keeps the `level` bytes. -/
theorem lvk_copy (he : SubtreeRoot.entry m a) {j : Nat} (hj : j ≤ dp m a) (M : Arm64.Memory) :
    LvK a M (copyMem M (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j))) := by
  obtain ⟨s1, s2, s3, s4⟩ := slot_fit he hj
  have hF := level_fit he
  have h12 := he.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Ssz.Layout.Apart at h12; unfold levelSize at h12
  have hsz : sz m a = workSize m a.work := rfl
  intro i hi
  exact copy_out _ (by omega) (by
    unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

theorem merge_end_x (he : SubtreeRoot.entry m a) (A : Adm e m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1)
    {k j : Nat} {Fr : Frontier} {hc : ByteArray} (M : MSt e m a s1 t k j Fr hc)
    (hj : j < 64) (hb : k.testBit j = false) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (mergeEndTr e.base (S0 e.state)) ∧
      MEnd e m a s1 u k j Fr hc ∧ u.mem = t.mem := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have sp0 : t.sp = S0 e.state := M.ctx.sp.trans hs1
  obtain ⟨u1, s1', c1', r1⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) M.ctx M.pc (by decide) i1428 (by decide)
    (by decide) (by rw [sp0]; exact al)
    (by rw [sp0]; exact frame_rd he A ((enter_keep _).trans (Ctx.trans c1 M.ctx fl18).keep) (c := 120) (by omega))
  rw [sp0, M.j] at r1
  rw [sp0] at s1'
  obtain ⟨u2, s2, c2, r2⟩ := step_lsrv (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i1432 (by decide)
    (by decide)
  rw [r1.val, r1.other _ (by decide), M.x26, shr_ofNat hj] at r2
  obtain ⟨u, s3, c3, j3⟩ := step_tbz_taken (ret := e.state.readReg64 (x 30)) (d := 1476) c2 r2.pc (by decide) i1436
    (by decide) (by rw [r2.val, bit_ofNat hj, hb])
  have mu : u.mem = t.mem := by rw [j3.mem, r2.mem, r1.mem]
  refine ⟨u, ?_, ⟨c3, j3.pc, ?_, by rw [mu]; exact M.j, inv_of_same he M.inv (fun p _ => by rw [mu])
    (by have w := M.inv.walk; rw [← mu] at w; exact w) (fun h => by have w := M.inv.lwz h; rw [← mu] at w; exact w),
    by rw [← M.h, mu]⟩, mu⟩
  · have h := s1'.trans (s2.trans s3)
    rw [hs1] at h
    simpa only [mergeEndTr, List.cons_append, List.nil_append] using h
  · rw [j3.regs, r2.other _ (by decide), r1.other _ (by decide), M.x26]

theorem store_part_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {k j : Nat} {Fr : Frontier} {hf : ByteArray} (M : MEnd e m a s1 t k j Fr hf) (hj : j ≤ dp m a) (hk : k + 1 < 2 ^ 64) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u
        (storeTr e.base (S0 e.state) (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j))) ∧
      LSt e m a s1 u (k + 1) (setSlot Fr j hf) hf ∧
      u.mem = copyMem t.mem (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j)) := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  have sp0 : t.sp = S0 e.state := M.ctx.sp.trans hs1
  obtain ⟨f1, f2, f3, f4⟩ := slot_fit he hj
  have hd := dp_le he
  have hsz : sz m a = workSize m a.work := rfl
  obtain ⟨u1, s1', c1', r1⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) M.ctx M.pc (by decide) i1476 (by decide)
    (by decide) (by rw [sp0]; exact al) (by rw [sp0]; exact frame_rd he A (kOf M.ctx) (c := 120) (by omega))
  rw [sp0, M.j] at r1
  rw [sp0] at s1'
  obtain ⟨u2, s2, c2, r2⟩ := step_addl (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i1480 (by decide)
    (by decide) (by decide)
  have x10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (slot a j) := by
    rw [r2.val, r1.val, r1.other _ (by decide), (regs_of so M.ctx).x27, add_shl5]
    show _ = BitVec.ofNat 64 (subtreeSlotAt a.work j)
    unfold subtreeSlotAt; congr 1
  have wk : ∀ p, Ssz.Layout.Within a.work (sz m a) p → SubtreeRoot.writable m a p := fun p hp => Or.inr (Or.inl hp)
  obtain ⟨u3, s3, c3, p3, m3, o3⟩ := copy_seg (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) (by decide)
    (by decide) (by decide) i1484 i1488 i1492 i1496 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (regs_of so c2).x28 x10
    (fun i hi => perm_rd A (kOf c2) (Or.inr (wk _ (by
      have := within_offset_nat (a := hN m a) (n := 32) (by omega) hi
      unfold Ssz.Layout.Within at this ⊢; omega))))
    (fun i hi => perm_wr A (kOf c2) (wk _ (by
      have := within_offset_nat (a := slot a j) (n := 32) (by omega) hi
      unfold Ssz.Layout.Within at this ⊢; omega)))
    (fun p hp => Or.inl (wk p (by
      rw [within_nat_iff (by omega)] at hp
      unfold Ssz.Layout.Within at hp ⊢; omega)))
  rw [r2.mem, r1.mem] at m3
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := e.state.readReg64 (x 30)) c3 p3 (by decide) i1500 (by decide)
    (by decide)
  obtain ⟨u, s5, c5, j5⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1384) c4 r4.pc (by decide) i1504
    (by decide)
  have mu : u.mem = copyMem t.mem (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j)) := by
    rw [j5.mem, r4.mem, m3]
  obtain ⟨Iu, hu⟩ := inv_copy he A hz M.inv hj mu
  rw [M.h] at Iu hu
  refine ⟨u, ?_, ⟨c5, j5.pc, ?_, Iu, hu⟩, mu⟩
  · have h := s1'.trans (s2.trans (s3.trans (s4.trans s5)))
    rw [hs1] at h
    simpa only [storeTr, List.cons_append, List.nil_append, List.append_assoc] using h
  · rw [j5.regs, r4.val, o3 _ (by decide) (by decide), r2.other _ (by decide), r1.other _ (by decide), M.x26,
      add_imm (k := 1) _ (by decide)]

end

end Ssz.ARM64.ssz_subtree_root.T