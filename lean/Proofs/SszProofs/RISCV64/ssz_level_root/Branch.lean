import SszProofs.RISCV64.ssz_level_root.Pre

/-! `ssz_level_root` at the branch on the depth (offset 0x444): the frame's new `sp` with its
location lemmas, and the two paths to the calls. Below the spine (`depth` not 64) the depth goes to
the range and `ssz_subtree_root` is called at 0x44a; on the spine a zero goes to the range and
`ssz_progressive_root` is called at 0x452. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_level_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The frame's new `sp`. -/
abbrev sp1 (e : Env) : Addr := e.cpu.reg 2 + -(ofN 144)

theorem sp1_toNat (big : 144 ≤ (e.cpu.reg 2).toNat) : (sp1 e).toNat = (e.cpu.reg 2).toNat - 144 := by
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

theorem sp1_eq : sp1 e = e.cpu.reg 2 - ofN 144 := by unfold sp1; bv_omega


theorem loc_eq (adm : Adm b e m a) (hb : 144 ≤ b) {k : Nat} (hk : k + 8 ≤ 48) :
    sp1 e + ofN k = e.cpu.reg 2 - ofN (144 - k) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

theorem loc_al (adm : Adm b e m a) (hb : 144 ≤ b) {k : Nat} (hk : k + 8 ≤ 48) (hk8 : k % 8 = 0) :
    (sp1 e + ofN k).toNat % 8 = 0 := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  unfold sp1; generalize e.cpu.reg 2 = S at big spA
  have : (S + -(ofN 144) + ofN k).toNat = S.toNat - 144 + k := by bv_omega
  omega

theorem loc_cw (adm : Adm b e m a) (hb : 144 ≤ b) {M : Memory} (au : Auth e.cpu.mem M) {k : Nat} (hk : k + 8 ≤ 48) :
    M.canWrite (sp1 e + ofN k) 8 = true := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  rw [Ssz.RISCV64.Bytes.canWrite_of_auth au]
  apply Ssz.RISCV64.Bytes.canWrite_of_bytes
  intro i hi
  refine (adm.stackPerm _ (stack_below (144 - k - i) (by omega) (by omega) big ?_)).2
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

theorem okw (adm : Adm b e m a) (hb : 144 ≤ b) {k : Nat} (hk : k + 8 ≤ 48) :
    Q b e m a (.write (sp1 e + ofN k) .double) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  exact ok_write_stack (144 - k) (by omega) (by omega) big (loc_eq adm hb hk)


/-- The depth that the branch compares is below 2^64. -/
theorem depth_lt (m : Bytes) (a : Args) : (L m a).depth < 2 ^ 64 := u64_lt m _

/-- Below the spine: the depth is stored, the call of `ssz_subtree_root` is next. -/
theorem subPath (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) (hd : (L m a).depth ≠ 64) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x444 (W0 e.cpu) (viewK a (sp1 e) (L m a).depth) 0x44a
      (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) A 2 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have nt : Branch.taken .eq (ofN (L m a).depth) (0x40 : Addr) = false := by
    have h0 := depth_lt m a
    have hne : (ofN (L m a).depth : Addr) ≠ 0x40 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [toNat_of h0] at this
      exact hd (by simpa using this)
    have hne' : ¬ (ofN (L m a).depth : Addr) = 64#64 := hne
    simp [Branch.taken, hne']
  have B0 : RQ Tr e.base e.cpu (Q b e m a) 0x444 (W0 e.cpu) (viewK a (sp1 e) (L m a).depth) 0x448 (W0 e.cpu)
      (viewK a (sp1 e) (L m a).depth) _ 1 :=
    q1 hf (brF (c := .eq) (vx := ofN (L m a).depth) (vy := 0x40) at_34 (by imgR) (by decide) rfl rfl nt)
  have C := B0.trans
    (q2 hf (store at_38 (by imgR) (by decide) rfl rfl (loc_al adm (by omega) (k := 8) (by omega) rfl)
      (loc_cw adm (by omega) (Auth.refl _) (k := 8) (by omega))) (okw adm (by omega) (k := 8) (by omega)))
  refine ⟨_, RQ.congrW (RQ.weaken C ?_) ?_⟩
  · unfold viewJ; wkr
  · unfold W0 W1; rfl

/-- On the spine: a zero is stored, the call of `ssz_progressive_root` is next. -/
theorem progPath (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) (hd : (L m a).depth = 64) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x444 (W0 e.cpu) (viewK a (sp1 e) (L m a).depth) 0x452
      (W1 e.cpu 0) (viewJ a (sp1 e)) A 2 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have tk : Branch.taken .eq (ofN (L m a).depth) (0x40 : Addr) = true := by
    simp [Branch.taken, hd]
  have B0 : RQ Tr e.base e.cpu (Q b e m a) 0x444 (W0 e.cpu) (viewK a (sp1 e) (L m a).depth) 0x450 (W0 e.cpu)
      (viewK a (sp1 e) (L m a).depth) _ 1 :=
    q1 hf (brT (c := .eq) (vx := ofN (L m a).depth) (vy := 0x40) at_34 (by imgR) (by decide) rfl rfl tk
      (T := 0x450) (by decide))
  have C := B0.trans
    (q2 hf (storeZ at_40 (by imgR) (by decide) rfl (loc_al adm (by omega) (k := 8) (by omega) rfl)
      (loc_cw adm (by omega) (Auth.refl _) (k := 8) (by omega))) (okw adm (by omega) (k := 8) (by omega)))
  refine ⟨_, RQ.congrW (RQ.weaken C ?_) ?_⟩
  · unfold viewJ; wkr
  · unfold W0 W1; rfl

end

end Ssz.RISCV64.ssz_level_root
