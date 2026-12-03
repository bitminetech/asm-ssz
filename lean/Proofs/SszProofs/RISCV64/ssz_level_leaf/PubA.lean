import SszProofs.RISCV64.MerkleRecPubX
import SszProofs.RISCV64.MerkleRecPub3
import SszProofs.RISCV64.ssz_level_leaf.Main
import SszProofs.RISCV64.ssz_child_level.PubNarrow

/-! `ssz_level_leaf` pieces with exact access lists, for the two-run proof (`Pub.lean`).

- `pre_acc`, `toChild_acc`: `pre` and `toChild` with the access list written out (`extract_witness`).
- `toLoopP` (to the count test at 0x1322), `toRootX` (`toRoot`): copies of those proofs written so
  that `extract_witness` reads their access lists (`toLoopP_acc`, `toRootX_acc`); `toLoopLt` and
  `toLoopGe`: the two exits of the count test (`toLoopLt_acc`, `toLoopGe_acc`).
- `callChildT`: `callChild` through `callTrace` (the callee entry, its finished run). -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount leafChildLevelAt leafChildWorkAt leafChildWorkSize)
open Ssz.RISCV64 (localAt routineBase Op Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs childLevel_call)

local notation "ofN" => BitVec.ofNat 64

extract_witness pre as pre_acc
extract_witness toChild as toChild_acc

/-- The view at the count test. -/
def viewP (a : Args) (sp : Addr) (d : Nat) (src : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.index), (20, ofN a.work),
    (21, ofN a.out), (29, ofN d), (30, 0x20), (6, src)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- From the mode test to the count test (`toLoop`, first part). -/
theorem toLoopP (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) (hp : (L m a).mode = Ssz.Layout.modePacked) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x12f6 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x1322
      (Wz e.cpu a.out) (viewP a (sp1 e) ((L m a).b - 32 * idx m a) (srcOf m a)) A 12 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have F := facts ent adm
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  have hOL : Apart a.out 32 a.level levelSize := ent.2.2.2.2.2.2.2.2.2.1
  have hOI : Apart a.out 32 a.index 8 := ent.2.2.2.2.2.2.2.2.2.2.1
  unfold Apart levelSize at hOL; unfold Apart at hOI
  have lF := F.lF
  have iF := F.iF
  have p1 := (packedFacts ent hp).1
  have hm0 : (ofN (L m a).mode : Addr) = 0 := by rw [hp]; rfl
  have zo : ∀ k, k + 8 ≤ 32 → k % 8 = 0 → (ofN a.out + ofN k).toNat % 8 = 0 ∧ e.cpu.mem.canWrite (ofN a.out + ofN k) 8 = true ∧
      Q b e m a (.write (ofN a.out + ofN k) .double) := by
    intro k hk hk8
    have o8 : a.out % 8 = 0 := ent.2.2.2.2.2.2.2.2.1.1
    have wr : ∀ i, i < 8 → writable m a (ofN a.out + ofN k + ofN i) := fun i hi =>
      Or.inl (by unfold Within; rw [word_toNat hk hi oF]; omega)
    refine ⟨by rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega,
      Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ (fun i hi => (adm.writePerm _ (wr i hi)).2),
      Footprint.ok_write _ _ (fun i hi _ _ => wr i hi)⟩
  have lw : ∀ x, x + 8 ≤ 2 ^ 64 → (∀ i, i < 8 → readable m a (ofN (x + i))) → (x + 8 ≤ a.out ∨ a.out + 32 ≤ x) →
      x % 8 = 0 → (ofN x : Addr).toNat % 8 = 0 ∧ e.cpu.mem.canRead (ofN x) 8 = true ∧
        (writes e.cpu.mem (Wz e.cpu a.out)).read64 (ofN x) = ofN (u64At m x) ∧ Q b e m a (.read (ofN x) .double) := by
    intro x hx hrd ho h8
    refine ⟨by rw [toNat_of (by omega)]; exact h8, Ssz.RISCV64.Mem.canRead_from _ _ _ (fun i hi => ?_), ?_,
      Footprint.ok_read _ _ (fun i hi _ _ => Or.inl (by rw [← BitVec.ofNat_add]; exact hrd i hi))⟩
    · rw [← BitVec.ofNat_add]; exact adm.readPerm _ (hrd i hi)
    · rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (away_wz ent adm hb hx hrd ho), read64_u64 adm.memory]
  have lvr : ∀ k, k + 8 ≤ 96 → ∀ i, i < 8 → readable m a (ofN (a.level + k + i)) := fun k hk i hi =>
    Or.inr (Or.inl (by unfold Within levelSize; rw [toNat_of (by omega)]; omega))
  have la := lw (a.level + 16) (by omega) (lvr 16 (by omega)) (by omega) (by have := F.lA; omega)
  have lb := lw (a.level + 24) (by omega) (lvr 24 (by omega)) (by omega) (by have := F.lA; omega)
  have li := lw a.index (by omega)
    (fun i hi => Or.inr (Or.inr (Or.inl (by unfold Within; rw [toNat_of (by omega)]; omega)))) (by omega) F.iA
  have e16 : ofN a.level + 0x10 = ofN (a.level + 16) := by rw [BitVec.ofNat_add]; rfl
  have e24 : ofN a.level + 0x18 = ofN (a.level + 24) := by rw [BitVec.ofNat_add]; rfl
  have e0 : ofN a.index + 0x0 = ofN a.index := addZ _
  rw [← e16] at la
  rw [← e24] at lb
  rw [← e0] at li
  have z0 := zo 0 (by omega) rfl
  have z8 := zo 8 (by omega) rfl
  have z16 := zo 16 (by omega) rfl
  have z24 := zo 24 (by omega) rfl
  have q0 : ofN a.out + ofN 0 = ofN a.out + 0x0 := rfl
  have q8 : ofN a.out + ofN 8 = ofN a.out + 0x8 := rfl
  have q16 : ofN a.out + ofN 16 = ofN a.out + 0x10 := rfl
  have q24 : ofN a.out + ofN 24 = ofN a.out + 0x18 := rfl
  rw [q0] at z0; rw [q8] at z8; rw [q16] at z16; rw [q24] at z24
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x12f6 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x12fa
      (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) [.fetch (e.base + ofN 0x12f6) 4] 1 :=
    q1 hf (brF (c := .ne) (vx := ofN (L m a).mode) (vy := 0) at_26 (by imgL) (by decide) rfl rfl
      (by rw [hm0]; rfl))
  have C := ((((((((((B.trans
    (q2 hf (storeZ at_2a (by imgL) (by decide) rfl z0.1 z0.2.1) z0.2.2)).trans
    (q2 hf (storeZ at_2e (by imgL) (by decide) rfl z8.1 z8.2.1) z8.2.2)).trans
    (q2 hf (storeZ at_32 (by imgL) (by decide) rfl z16.1 z16.2.1) z16.2.2)).trans
    (q2 hf (storeZ at_36 (by imgL) (by decide) rfl z24.1 z24.2.1) z24.2.2)).trans
    (q2 hf (load at_3a (by imgL) (by decide) rfl (by decide) rfl la.1 la.2.1 la.2.2.1) la.2.2.2)).trans
    (q2 hf (load at_3e (by imgL) (by decide) rfl (by decide) rfl lb.1 lb.2.1 lb.2.2.1) lb.2.2.2)).trans
    (q2 hf (load at_42 (by imgL) (by decide) rfl (by decide) rfl li.1 li.2.1 li.2.2.1) li.2.2.2)).trans
    (q1 hf (slliR at_46 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_48 (by imgL) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (sub_run at_4a (by imgL) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (liR at_4e (by imgL) (by decide) rfl (by decide)))
  have iL : idx m a < 2 ^ 64 := u64_lt m _
  have bL : (L m a).b < 2 ^ 64 := u64_lt m _
  have hsh : (ofN (u64At m a.index) <<< (5 : BitVec 6).toNat : Addr).toNat = 32 * idx m a := by
    have iL' : u64At m a.index < 2 ^ 64 := iL
    rw [BitVec.toNat_shiftLeft, toNat_of iL', Nat.shiftLeft_eq]
    show u64At m a.index * 2 ^ 5 % 2 ^ 64 = 32 * u64At m a.index
    have : 32 * u64At m a.index < (L m a).b := p1
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsub : ofN (u64At m (a.level + 24)) - (ofN (u64At m a.index) <<< (5 : BitVec 6).toNat) =
      ofN ((L m a).b - 32 * idx m a) := by
    apply BitVec.eq_of_toNat_eq
    have bL' : u64At m (a.level + 24) < 2 ^ 64 := bL
    rw [BitVec.toNat_sub, hsh, toNat_of bL', toNat_of (by omega)]
    show (2 ^ 64 - 32 * idx m a + (L m a).b) % 2 ^ 64 = (L m a).b - 32 * idx m a
    rw [show 2 ^ 64 - 32 * idx m a + (L m a).b = 2 ^ 64 + ((L m a).b - 32 * idx m a) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub] at C
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewP srcOf; wkr

end

extract_witness toLoopP as toLoopP_acc

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The count test taken: fewer than 32 bytes. -/
theorem toLoopLt (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) (hp : (L m a).mode = Ssz.Layout.modePacked)
    (hc : (L m a).b - 32 * idx m a < 32) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x12f6 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x132a
      (Wz e.cpu a.out) (viewL a (sp1 e) (packedCopyCount (L m a) (idx m a)) (srcOf m a)) A 14 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have bL : (L m a).b < 2 ^ 64 := u64_lt m _
  have hcnt : packedCopyCount (L m a) (idx m a) = (L m a).b - 32 * idx m a := by
    unfold packedCopyCount; rw [if_pos hc]
  have C := toLoopP_acc ent adm hb hp
  have C2 := (C.trans (q1 hf (brT (c := .ltu) at_52 (by imgL) (by decide) rfl rfl
    (by simp only [Branch.taken, BitVec.ult, toNat_of (show (L m a).b - 32 * idx m a < 2 ^ 64 by omega)]
        show decide ((L m a).b - 32 * idx m a < 32) = true; simp [hc])
    (T := 0x1328) (by decide)))).trans (q1 hf (mvR at_58 (by imgL) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.congrW (RQ.weaken C2 ?_) rfl⟩
  unfold viewL; rw [hcnt]; wkr

/-- The count test not taken: 32 bytes. -/
theorem toLoopGe (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) (hp : (L m a).mode = Ssz.Layout.modePacked)
    (hc : ¬(L m a).b - 32 * idx m a < 32) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x12f6 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x132a
      (Wz e.cpu a.out) (viewL a (sp1 e) (packedCopyCount (L m a) (idx m a)) (srcOf m a)) A 15 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have bL : (L m a).b < 2 ^ 64 := u64_lt m _
  have hcnt : packedCopyCount (L m a) (idx m a) = 32 := by
    unfold packedCopyCount; rw [if_neg hc]
  have C := toLoopP_acc ent adm hb hp
  have C2 := ((C.trans (q1 hf (brF (c := .ltu) at_52 (by imgL) (by decide) rfl rfl
    (by simp only [Branch.taken, BitVec.ult, toNat_of (show (L m a).b - 32 * idx m a < 2 ^ 64 by omega)]
        show decide ((L m a).b - 32 * idx m a < 32) = false; simp [hc])))).trans
    (q1 hf (mvR at_56 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_58 (by imgL) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.congrW (RQ.weaken C2 ?_) rfl⟩
  unfold viewL; rw [hcnt]; wkr

end

extract_witness toLoopLt as toLoopLt_acc
extract_witness toLoopGe as toLoopGe_acc

end Ssz.RISCV64.ssz_level_leaf
