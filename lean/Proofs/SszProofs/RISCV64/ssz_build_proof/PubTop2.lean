import SszProofs.RISCV64.ssz_build_proof.PubTop
import SszProofs.RISCV64.ssz_level_leaf.PubD

/-! `ssz_build_proof` public trace: label 30 to label 31 of a pass in both runs (`Pr.top`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (vlArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The top slot's agreement of the two memories. -/
theorem Pr.topAgree : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type (descriptorAt m₁ a.type).root
    (Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value) := by
  have hv : DescriptorValid m₁ a.type := pr.ent₁.1.1
  have tv := Ssz.Proofs.Reference.CallSite.BuildProofCall.top_valid pr.ent₁
  have ts := Ssz.Proofs.Reference.CallSite.BuildProofCall.top_sub pr.ent₁
  have da : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ :=
    fun p hp => (pr.ag p (Or.inl hp)).symm
  have va : Ssz.Proofs.Reference.Frame.AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ :=
    fun p hp => (pr.ag p (Or.inr (Or.inl hp))).symm
  exact Ssz.Proofs.Reference.Frame.SlotAgree.mk hv tv da (Ssz.Proofs.Reference.Frame.AgreeOn.mono va ts)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The top of a pass**: label 30 to label 31 in both runs, one access list; the two
`ssz_value_level` calls have the same trace. -/
theorem Pr.top (hbig : ¬scr m₁ a < nScr m₁ a) {P : Nat} {u₁ u₂ : CPU} (h₁ : At30 bound e₁ m₁ a P u₁)
    (h₂ : At30 bound e₂ m₂ a P u₂) :
    ∃ t₁ t₂ A n cs, SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧ t₁.pc = e₁.base + ofN 0xbec ∧ t₂.pc = e₂.base + ofN 0xbec ∧
      LvB (a.scratch + 160) t₁ t₂ ∧
      Cr bound e₁ m₁ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₁ a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value) 0 [] t₁ ∧
      Cr bound e₂ m₂ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₁ a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value) 0 [] t₂ := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hv := pr.ent₁.1.1
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  obtain ⟨s₁, o₁, t₁, ec₁, tr₁, g0₁, spc₁, hb₁, admc₁, run₁, gc₁, gw₁, E₁, inv₁, hsl₁, pc₁, hl₁, cr₁⟩ :=
    pass30T pr.ent₁ pr.adm₁ hb hbig h₁
  obtain ⟨s₂, o₂, t₂, ec₂, tr₂, g0₂, spc₂, hb₂, admc₂, run₂, gc₂, gw₂, E₂, inv₂, hsl₂, pc₂, hl₂, cr₂⟩ :=
    pass30T pr.ent₂ pr.adm₂ hb hbig₂ h₂
  have hD := pr.descSame
  have hvl : vlArgs m₂ a (sp1 e₂).toNat = vlArgs m₁ a (sp1 e₁).toNat := by
    rw [pr.sp1_same]; exact pr.vlArgs_same _
  have hSet₁ := inv₁.setup pr.ent₁ pr.adm₁ hbig
  have hSet₂ := inv₂.setup pr.ent₂ pr.adm₂ hbig₂
  have hP : Ssz.RISCV64.ssz_value_level.pubOf (fun p => s₁.mem.read8 p) (vlArgs m₁ a (sp1 e₁).toNat) =
      Ssz.RISCV64.ssz_value_level.pubOf (fun p => s₂.mem.read8 p) (vlArgs m₁ a (sp1 e₁).toNat) := by
    refine Ssz.RISCV64.ssz_hash_tree_root.pubAgreeN E₁ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : descriptorBytes (fun p => s₁.mem.read8 p) a.type p := hp
      have dA : AgreeOn (descriptorBytes m₁ a.type) m₁ (fun p => s₁.mem.read8 p) :=
        fun p hp => hSet₁.agree p (Or.inl hp)
      rw [Ssz.Proofs.Reference.Frame.descriptorBytes_frame hv dA] at hp'
      have hp₂ : descriptorBytes m₂ a.type p := by unfold descriptorBytes; rw [hD.size]; exact hp'
      show s₁.mem.read8 p = s₂.mem.read8 p
      exact (hSet₁.agree p (Or.inl hp')).trans ((pr.ag p (Or.inl hp')).trans (hSet₂.agree p (Or.inl hp₂)).symm)
    · have x1 := congrArg Ssz.Layout.SlotRef.p hsl₁
      have x2 := congrArg Ssz.Layout.SlotRef.p hsl₂
      simp only [slotAt, slotP, Ssz.Reference.topSlotRef] at x1 x2
      rw [pr.sp1_same] at x2
      show u64At _ (sp1 e₁).toNat = u64At _ (sp1 e₁).toNat
      rw [x1, x2]
    · have x1 := congrArg Ssz.Layout.SlotRef.form hsl₁
      have x2 := congrArg Ssz.Layout.SlotRef.form hsl₂
      simp only [slotAt, slotForm] at x1 x2
      rw [pr.sp1_same, pr.topSlotRef_same] at x2
      show u64At _ ((sp1 e₁).toNat + 16) = u64At _ ((sp1 e₁).toNat + 16)
      rw [x1, x2]
    · show u64At (fun p => s₁.mem.read8 p) (a.scratch + 96) = u64At (fun p => s₂.mem.read8 p) (a.scratch + 96)
      rw [inv₁.ctx.nodes, inv₂.ctx.nodes, pr.nOff_same]
    · show u64At (fun p => s₁.mem.read8 p) (a.scratch + 96 + 8) = u64At (fun p => s₂.mem.read8 p) (a.scratch + 96 + 8)
      rw [show a.scratch + 96 + 8 = a.scratch + 104 from rfl, inv₁.ctx.fields, inv₂.ctx.fields, pr.fOff_same]
  have E₂' : Ssz.Contract.ValueLevel.entry (fun p => s₂.mem.read8 p) (vlArgs m₁ a (sp1 e₁).toNat) := by
    rw [← hvl]; exact E₂
  rw [hvl] at admc₂
  obtain ⟨A1, C1, L1⟩ := Ssz.RISCV64.ssz_hash_tree_root.callV_same E₁ E₂' admc₁ admc₂
    (by rw [hb₁, hb₂, pr.base]) hP (by rw [hb₁]; exact run₁) (by rw [hb₂]; exact run₂)
  rw [hb₁] at C1
  have pcs : s₂.pc = s₁.pc := by rw [spc₁, spc₂, pr.base]
  have hS0 : slotRun_acc_A (e := e₂) (m := m₂) (a := a) = slotRun_acc_A (e := e₁) (m := m₁) (a := a) := by
    simp only [slotRun_acc_A, pr.base, pr.sp, pr.sp1_same, pr.nd_same]
  have hW0 : workRun_acc_A (e := e₂) (a := a) = workRun_acc_A (e := e₁) (a := a) := by
    simp only [workRun_acc_A, pr.base, pr.sp, pr.sp1_same]
  have P0 := SegP.mk'' g0₁ g0₂ hS0 rfl rfl
  have P1 := SegP.mk'' gc₁ gc₂ (by rw [pcs, A1]) (by rw [L1]) (by rw [pr.base, C1])
  have P2 := SegP.mk'' gw₁ gw₂ hW0 rfl rfl
  rw [hD.root, pr.topSlot_same] at cr₂
  have hv2 : Ssz.Reference.valueLevel (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root
      (Ssz.Proofs.Reference.MerkleLinks.topSlot m₂ a.type a.value) =
      Ssz.Reference.valueLevel (descriptorAt m₁ a.type) m₁ (descriptorAt m₁ a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value) := by
    rw [hD.root, pr.topSlot_same]; exact Ssz.Proofs.Reference.Frame.valueLevel_frame pr.topAgree
  rw [hv2] at hl₂
  have lvb : LvB (a.scratch + 160) t₁ t₂ := fun j hj => by
    have := Ssz.RISCV64.ssz_level_leaf.holdsLevel_bytes hl₁ hl₂ j hj
    unfold scrLevel at this; exact this
  exact ⟨t₁, t₂, _, _, _, (P0.trans P1).trans P2, pc₁, pc₂, lvb, cr₁, cr₂⟩

end

end Ssz.RISCV64.ssz_build_proof
