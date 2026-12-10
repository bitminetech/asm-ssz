import SszProofs.RISCV64.ssz_level_leaf.ChildB

/-! `ssz_level_leaf`, not packed: from 0x3d2 to the call of `ssz_level_root` at 0x3ea. -/

namespace Ssz.RISCV64.ssz_level_leaf

set_option maxHeartbeats 1600000

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

theorem work_byte (ent : entry m a) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false) {k : Nat} (hk : k + 8 ≤ 176) {i : Nat}
    (hi : i < 8) : writable m a (ofN a.work + ofN k + ofN i) := by
  obtain ⟨w8, hsz, wF⟩ := work_ge ent hm hg
  refine Or.inr (Or.inl ⟨hm, ?_⟩)
  unfold Within
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem work_notW (ent : entry m a) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false) {k : Nat} (hk : k + 8 ≤ 8) {i : Nat}
    (hi : i < 8) : ¬(Within (a.work + 8) 96 (ofN a.work + ofN k + ofN i) ∨
      Ssz.Contract.L0.walkBytes a.level (ofN a.work + ofN k + ofN i)) := by
  obtain ⟨w8, hsz, wF⟩ := work_ge ent hm hg
  have ap := ((ent.2.2.2.2.2.2.2.1 hm).2.2.1)
  unfold Apart at ap
  unfold Within Ssz.Contract.L0.walkBytes Within
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]
  unfold levelSize at ap
  omega

/-- From the first call's return to the second call. -/
theorem toRoot (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    (h : AfterC b e m a s out) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 0) 0x3ea ([] ++ [(cwA a, cwV (workSize m a.work))])
      (view2 a (sp1 e)) A 9 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  obtain ⟨w8, hsz, wF⟩ := work_ge ent hm hg
  have P := h.post
  have rv : (writes out.mem []).read64 (ofN a.work + 0x0) = ofN (workSize m a.work) := by
    rw [Ssz.RISCV64.Mem.writes_nil, addZ, Ssz.RISCV64.Bytes.read64_eq e.cpu.mem out.mem _ (fun i hi => ?_),
      read64_u64 adm.memory]
    · rfl
    · have hw := work_byte ent hm hg (k := 0) (by omega) hi
      rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hw
      have hn := work_notW ent hm hg (k := 0) (by omega) hi
      rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hn
      rw [keepC adm hb h (fun hs => (adm.stackApart _ hs).2.2 hw) hn, adm.memory]
  have crd : out.mem.canRead (ofN a.work + 0x0) 8 = true := by
    apply P.auth.read
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    have hw := work_byte ent hm hg (k := 0) (by omega) hi
    rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hw
    rw [addZ]; exact (adm.writePerm _ hw).1
  have al0 : (ofN a.work + 0x0 : Addr).toNat % 8 = 0 := by rw [addZ, toNat_of (by omega)]; exact w8
  have qr : Q b e m a (.read (ofN a.work + 0x0) .double) := by
    apply Footprint.ok_read
    intro i hi _ _
    have hw := work_byte ent hm hg (k := 0) (by omega) hi
    rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hw
    rw [addZ]; exact Or.inr hw
  have hA : ofN a.work + 0x8 + 0x60 + 0x0 = ofN a.work + ofN 104 := by bv_omega
  have alA : (ofN a.work + 0x8 + 0x60 + 0x0 : Addr).toNat % 8 = 0 := by
    rw [hA, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have cwr : out.mem.canWrite (ofN a.work + 0x8 + 0x60 + 0x0) 8 = true := by
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth P.auth]
    apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    rw [hA]; exact (adm.writePerm _ (work_byte ent hm hg (k := 104) (by omega) hi)).2
  have qw : Q b e m a (.write (ofN a.work + 0x8 + 0x60 + 0x0) .double) := by
    apply Footprint.ok_write
    intro i hi _ _
    rw [hA]; exact work_byte ent hm hg (k := 104) (by omega) hi
  have B0 : RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 0) 0x3d2 [] (view1s a (sp1 e) 0)
      [.fetch (e.base + ofN 0x3be) 2] 1 :=
    q1 hf (brT (c := .eq) (vx := 0) (vy := 0) at_7e (by imgL) (by decide) rfl rfl (by rfl) (T := 0x3d2) (by decide))
  have B : RQ Tr e.base out (Q b e m a) 0x3d2 [] (view1s a (sp1 e) 0) 0x3d6 []
      (Function.update (view1s a (sp1 e) 0) 23 (some (ofN a.work + 0x8 + 0x60))) [.fetch (e.base + ofN 0x3d2) 4] 1 :=
    q1 hf (addiR at_92 (by imgL) (by decide) rfl (by decide) rfl)
  have C := ((((((B0.trans B).trans
    (q2 hf (load at_96 (by imgL) (by decide) rfl (by decide) rfl al0 crd rv) qr)).trans
    (q1 hf (addiR at_9a (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_9e (by imgL) (by decide) rfl rfl alA cwr) qw)).trans
    (q1 hf (mvR at_a2 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_a4 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_a6 (by imgL) (by decide) rfl (by decide) rfl))
  have C2 := C.trans (q1 hf (mvR at_a8 (by imgL) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.weaken C2 ?_⟩
  unfold view2; wkr

end

end Ssz.RISCV64.ssz_level_leaf
