import SszProofs.RISCV64.ssz_level_root.Zero

/-! `ssz_level_root` with a length mixed in: from the `mixin` test to the call of
`ssz_hash_pair` at 0x13e2. The 32-byte length word goes to `sp + 16`. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_root.Listed

local notation "ofN" => BitVec.ofNat 64

/-- The stores of the length word. -/
def W2 (sp : Addr) (len : Nat) : List (Addr × Addr) :=
  [] ++ [(sp + 0x10, ofN len)] ++ [(sp + 0x18, 0)] ++ [(sp + 0x20, 0)] ++ [(sp + 0x28, 0)]

/-- The view at the hash call. -/
def view2 (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out),
    (10, ofN a.ctx), (11, ofN a.out), (12, sp + 0x10), (13, ofN a.out)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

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

/-- From the `mixin` test to the hash call. -/
theorem mixPre (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out)
    (hm : (L m a).mixin ≠ 0) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0x13c6 [] (view1 a (sp1 e)) 0x13e2 (W2 (sp1 e) (L m a).length)
      (view2 a (sp1 e)) A 11 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have mx : (ofN (L m a).mixin : Addr) ≠ 0 := by
    intro h0
    have := congrArg BitVec.toNat h0
    have hl : (L m a).mixin < 2 ^ 64 := u64_lt m _
    rw [toNat_of hl] at this
    exact hm this
  have C := ((((((((((mixinLoad ent adm hb h).trans
    (q1 hf (brF (c := .eq) (vx := ofN (L m a).mixin) (vy := 0) at_3a (by imgR) (by decide) rfl rfl
      (by simp [Branch.taken]; exact mx)))).trans
    (q2 hf (load at_3e (by imgR) (by decide) rfl (by decide) rfl (lvl_al ent (k := 56) (by omega) rfl)
      (lvl_canRead ent adm h (k := 56) (by omega)) (wk1 ent adm hb h (k := 56) (by omega)))
      (level_read ent adm (k := 56) (by omega)))).trans
    (q2 hf (store at_42 (by imgR) (by decide) rfl rfl (loc_al adm (by omega) (k := 16) (by omega) rfl)
      (loc_cw adm (by omega) h.post.auth (k := 16) (by omega))) (okw adm (by omega) (k := 16) (by omega)))).trans
    (q2 hf (storeZ at_44 (by imgR) (by decide) rfl (loc_al adm (by omega) (k := 24) (by omega) rfl)
      (loc_cw adm (by omega) h.post.auth (k := 24) (by omega))) (okw adm (by omega) (k := 24) (by omega)))).trans
    (q2 hf (storeZ at_46 (by imgR) (by decide) rfl (loc_al adm (by omega) (k := 32) (by omega) rfl)
      (loc_cw adm (by omega) h.post.auth (k := 32) (by omega))) (okw adm (by omega) (k := 32) (by omega)))).trans
    (q2 hf (storeZ at_48 (by imgR) (by decide) rfl (loc_al adm (by omega) (k := 40) (by omega) rfl)
      (loc_cw adm (by omega) h.post.auth (k := 40) (by omega))) (okw adm (by omega) (k := 40) (by omega)))).trans
    (q1 hf (mvR at_4a (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_4c (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addiR at_4e (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_50 (by imgR) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.congrW (RQ.weaken C ?_) rfl⟩
  unfold view2; wkr

end

end Ssz.RISCV64.ssz_level_root
