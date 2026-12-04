import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Merge2

/-!
The end of a leaf turn of `ssz_subtree_root` (6180 to 6208): frontier[j] := `h`
(COPY32), `k` += 1, back to the loop head (`store_part`), and `Inv` after the copy
(`inv_copy`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.SubtreeArith
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The merge loop ends with the low bits of `k` all 1. -/
theorem mergeRun_low (F : Frontier) (k : Nat) :
    ∀ n j h, k + 1 - 2 ^ j = n → k % 2 ^ j = 2 ^ j - 1 →
      k % 2 ^ (mergeRun F k j h).1 = 2 ^ (mergeRun F k j h).1 - 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j h hn h1
    rw [mergeRun]
    by_cases hb : k.testBit j
    · rw [dif_pos hb]
      have hb' : k / 2 ^ j % 2 = 1 := by rw [bit_eq] at hb; simpa using hb
      have hge := Nat.ge_two_pow_of_testBit hb
      have hp := pow_pos' j
      have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
      exact ih (k + 1 - 2 ^ (j + 1)) (by omega) (j + 1) _ rfl (low_step k j h1 hb')
    · rw [dif_neg hb]; exact h1

def storeTr (base S : BitVec 64) (src dst : BitVec 64) : List Event :=
  [aev base 6180 S false (S + 120#64), pev base 6184 S] ++ copyTr base 6188 S src dst ++
    [pev base 6204 S, pev base 6208 S]

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem slot_fit (he : SubtreeRoot.entry m a) {j : Nat} (hj : j ≤ dp m a) :
    a.work + 8 ≤ slot a j ∧ slot a j + 32 ≤ hN m a ∧ hN m a + 32 ≤ a.work + sz m a ∧ a.work + sz m a < 2 ^ 64 := by
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  simp only [hN, lw, lws, sz, dp, slot] at *
  unfold subtreeSlotAt
  refine ⟨by omega, ?_, by omega, hW⟩
  rw [hhN]
  have : 32 * j ≤ 32 * SubtreeRoot.depth m a := Nat.mul_le_mul_left 32 hj
  omega

/-- `Inv` after `frontier[j]` := `h`. -/
theorem inv_copy (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {t g : State} {Fr : Frontier} (I : Inv e m a t Fr)
    {j : Nat} (hj : j ≤ dp m a)
    (hg : g.mem = copyMem t.mem (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j))) :
    Inv e m a g (setSlot Fr j (rootAt (fun p => t.mem.read8 p) (hN m a))) ∧
      rootAt (fun p => g.mem.read8 p) (hN m a) = rootAt (fun p => t.mem.read8 p) (hN m a) := by
  obtain ⟨s1, s2, s3, s4⟩ := slot_fit he hj
  have hd := dp_le he
  have out : ∀ p, ¬Ssz.Layout.Within (slot a j) 32 p → g.mem.read8 p = t.mem.read8 p := fun p hp => by
    rw [hg]; exact copy_out _ (by omega) hp
  have hF := level_fit he
  have h12 := he.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Ssz.Layout.Apart at h12; unfold levelSize at h12
  have hsz : sz m a = workSize m a.work := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [levelAt_same (m₁ := fun p => t.mem.read8 p) (fun i hi => out _ (by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    exact I.walk
  · rw [← I.wsz]
    apply u64At_same
    intro i hi
    exact out _ (by unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · intro hm
    obtain ⟨h1, h2⟩ := I.lwz hm
    obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
    refine ⟨h1, ?_⟩
    rw [← h2]
    apply u64At_same
    intro i hi
    have hg8 := lws_ge he hz hm
    unfold levelSize at hg8
    have e1 : lw m a + lws m a = a.work + sz m a := hlws
    exact out _ (by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · rw [← I.l112]
    refine read64_congr fun i hi => out _ fun hw => ?_
    exact notStack A (Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hw ⊢; omega))))
      (frame_within he A (c := 112) (k := 8) (by omega) (within_offset _ i 8 hi (by omega)))
  · intro i hi
    unfold setSlot
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hg, rootAt_copy _ (by omega) (by omega) (by unfold Ssz.Layout.Apart; omega)]
    · rw [if_neg hij, ← I.fr i hi]
      apply rootAt_congr
      intro k hk
      apply out
      have h1 := slot_fit he hi
      unfold Ssz.Layout.Within addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      show ¬(subtreeSlotAt a.work j ≤ subtreeSlotAt a.work i + k ∧ subtreeSlotAt a.work i + k < subtreeSlotAt a.work j + 32)
      unfold subtreeSlotAt
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : 32 * i + 32 ≤ 32 * j := by omega
        omega
      · have : 32 * j + 32 ≤ 32 * i := by omega
        omega
  · apply rootAt_congr
    intro i hi
    exact out _ (by unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

theorem store_part (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {k j : Nat} {Fr : Frontier} {hf : ByteArray} (M : MEnd e m a s1 t k j Fr hf) (hj : j ≤ dp m a) (hk : k + 1 < 2 ^ 64) :
    ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u
        (storeTr e.base (S0 e.state) (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j))) ∧
      LSt e m a s1 u (k + 1) (setSlot Fr j hf) hf := by
  have r := room he A
  have hs1 : s1.sp = S0 e.state := c1.sp
  have al : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned r.1
  have kOf : ∀ {u : State}, Ctx e.base e.sha s1 FL (Wall e m a) u → Keep e.state.mem u.mem :=
    fun c => (enter_keep _).trans (Ctx.trans c1 c fl18).keep
  have sp0 : t.sp = S0 e.state := M.ctx.sp.trans hs1
  obtain ⟨f1, f2, f3, f4⟩ := slot_fit he hj
  have hd := dp_le he
  have hsz : sz m a = workSize m a.work := rfl
  obtain ⟨u1, s1', c1', r1⟩ := step_ldr_sp (ret := e.state.readReg64 (x 30)) M.ctx M.pc (by decide) i6180 (by decide)
    (by decide) (by rw [sp0]; exact al) (by rw [sp0]; exact frame_rd he A (kOf M.ctx) (c := 120) (by omega))
  rw [sp0, M.j] at r1
  rw [sp0] at s1'
  obtain ⟨u2, s2, c2, r2⟩ := step_addl (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i6184 (by decide)
    (by decide) (by decide)
  have x10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (slot a j) := by
    rw [r2.val, r1.val, r1.other _ (by decide), (regs_of so M.ctx).x27, add_shl5]
    show _ = BitVec.ofNat 64 (subtreeSlotAt a.work j)
    unfold subtreeSlotAt; congr 1
  have wk : ∀ p, Ssz.Layout.Within a.work (sz m a) p → SubtreeRoot.writable m a p := fun p hp => Or.inr (Or.inl hp)
  obtain ⟨u3, s3, c3, p3, m3, o3⟩ := copy_seg (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) (by decide)
    (by decide) (by decide) i6188 i6192 i6196 i6200 (by decide) (by decide) (by decide) (by decide) (by decide)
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
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := e.state.readReg64 (x 30)) c3 p3 (by decide) i6204 (by decide)
    (by decide)
  obtain ⟨u, s5, c5, j5⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 6088) c4 r4.pc (by decide) i6208
    (by decide)
  have mu : u.mem = copyMem t.mem (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j)) := by
    rw [j5.mem, r4.mem, m3]
  obtain ⟨Iu, hu⟩ := inv_copy he A hz M.inv hj mu
  rw [M.h] at Iu hu
  refine ⟨u, ?_, ⟨c5, j5.pc, ?_, Iu, hu⟩⟩
  · have h := s1'.trans (s2.trans (s3.trans (s4.trans s5)))
    rw [hs1] at h
    simpa only [storeTr, List.cons_append, List.nil_append, List.append_assoc] using h
  · rw [j5.regs, r4.val, o3 _ (by decide) (by decide), r2.other _ (by decide), r1.other _ (by decide), M.x26,
      add_imm (k := 1) _ (by decide)]

theorem good_store (he : SubtreeRoot.entry m a) (A : Adm e m a) {j : Nat} (hj : j ≤ dp m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
      (storeTr e.base (S0 e.state) (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j))) := by
  have d := S0_dist he A
  obtain ⟨f1, f2, f3, f4⟩ := slot_fit he hj
  have hsz : sz m a = workSize m a.work := rfl
  have g1 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
      [aev e.base 6180 (S0 e.state) false (S0 e.state + 120#64), pev e.base 6184 (S0 e.state)] := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl
    · exact ownOk_frame he A (c := 120) (by omega)
    · exact ownOk_pev d
  have g2 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
      (copyTr e.base 6188 (S0 e.state) (BitVec.ofNat 64 (hN m a)) (BitVec.ofNat 64 (slot a j))) :=
    good_copy d (fun p hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega))))))
      (fun p hp => Or.inr (Or.inr (Or.inr (Or.inl (by
        rw [within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega)))))
  have g3 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
      [pev e.base 6204 (S0 e.state), pev e.base 6208 (S0 e.state)] := by
    apply good_of_own
    intro ev hev
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl <;> exact ownOk_pev d
  exact (g1.append g2).append g3

end

end Ssz.ARM64.ssz_subtree_root.T
