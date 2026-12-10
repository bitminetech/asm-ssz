import SszProofs.RISCV64.ssz_hash_tree_root.PubD

/-! `ssz_hash_tree_root`: the two `ssz_value_level` call memories of two runs have the same
public values (`callV_pub`). -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (vlArgs ctxOf lrArgs)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {m₁ m₂ : Bytes} {a : Args}

theorem descSame' (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) :=
  Ssz.Proofs.Reference.Frame.descSame_of_agree hv (fun p hp => (ag p (Or.inl hp)).symm)

theorem vlArgs_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) (s : Nat) :
    vlArgs m₂ a s = vlArgs m₁ a s := by
  have hD := descSame' hv ag
  unfold vlArgs; rw [hD.root, Ssz.Proofs.Reference.Frame.nodeAddr_same hD]

theorem lrArgs_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    lrArgs m₂ a = lrArgs m₁ a := by
  have hD := descSame' hv ag
  unfold lrArgs
  rw [hD.root, Ssz.Proofs.Reference.Frame.topSlot_frame hv (fun p hp => (ag p (Or.inl hp)).symm)]

theorem topSlotRef_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    Ssz.Reference.topSlotRef m₂ a.type a.value = Ssz.Reference.topSlotRef m₁ a.type a.value := by
  have hD := descSame' hv ag
  simp only [Ssz.Reference.topSlotRef, hD.root, hD.node]

end

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The public values of the two `ssz_value_level` call memories agree. -/
theorem callV_pub (ent₁ : entry m₁ a) (ent₂ : entry m₂ a) (adm₁ : Adm b e₁ m₁ a) (adm₂ : Adm b e₂ m₂ a)
    (hb : 128 ≤ b) (hbig : ¬scr m₁ a < nScr m₁ a) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hE₁ : Ssz.Contract.ValueLevel.entry (mc1 e₁ m₁ a) (vlArgs m₁ a (sp1 e₁).toNat)) :
    Ssz.RISCV64.ssz_value_level.pubOf (mc1 e₁ m₁ a) (vlArgs m₁ a (sp1 e₁).toNat) =
      Ssz.RISCV64.ssz_value_level.pubOf (mc1 e₂ m₂ a) (vlArgs m₁ a (sp1 e₁).toNat) := by
  have hv := ent₁.1.1
  have hv₂ := ent₂.1.1
  have hD := descSame' hv ag
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [scr_same ent₁ ag, nScr_same hv ag]; exact hbig
  have hs₁ := big_scr hv hbig
  have hs₂ := big_scr hv₂ hbig₂
  have sp : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [hsp]
  have W₁ := words1 adm₁ hb (by omega) (by have := (facts ent₁ adm₁).sF; unfold scr at *; omega)
  have W₂ := words1 adm₂ hb (by omega) (by have := (facts ent₂ adm₂).sF; unfold scr at *; omega)
  have t1 := slot1 ent₁ adm₁ hb
  have t2 := slot1 ent₂ adm₂ hb
  have T := topSlotRef_same hv ag
  refine Ssz.RISCV64.ssz_hash_tree_root.pubAgreeN hE₁ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' : descriptorBytes (mc1 e₁ m₁ a) a.type p := hp
    have dAg1 : AgreeOn (descriptorBytes m₁ a.type) m₁ (mc1 e₁ m₁ a) :=
      fun p hp => mc1_readable ent₁ adm₁ hb (by omega) (Or.inl hp)
    rw [Ssz.Proofs.Reference.Frame.descriptorBytes_frame hv dAg1] at hp'
    have hp₂ : descriptorBytes m₂ a.type p := by
      unfold descriptorBytes; rw [hD.size]; exact hp'
    show mc1 e₁ m₁ a p = mc1 e₂ m₂ a p
    rw [mc1_readable ent₁ adm₁ hb (by omega) (Or.inl hp'), mc1_readable ent₂ adm₂ hb (by omega) (Or.inl hp₂)]
    exact ag p (Or.inl hp')
  · have x1 := congrArg Ssz.Layout.SlotRef.p t1
    have x2 := congrArg Ssz.Layout.SlotRef.p t2
    simp only [slotAt, slotP, Ssz.Reference.topSlotRef] at x1 x2
    rw [sp] at x2
    show u64At _ (sp1 e₁).toNat = u64At _ (sp1 e₁).toNat
    rw [x1, x2]
  · have x1 := congrArg Ssz.Layout.SlotRef.form t1
    have x2 := congrArg Ssz.Layout.SlotRef.form t2
    simp only [slotAt, slotForm] at x1 x2
    rw [sp, T] at x2
    show u64At _ ((sp1 e₁).toNat + 16) = u64At _ ((sp1 e₁).toNat + 16)
    rw [x1, x2]
  · show u64At (mc1 e₁ m₁ a) (a.scratch + 96) = u64At (mc1 e₂ m₂ a) (a.scratch + 96)
    rw [W₁.nodes, W₂.nodes, nOff_same hv ag]
  · show u64At (mc1 e₁ m₁ a) (a.scratch + 96 + 8) = u64At (mc1 e₂ m₂ a) (a.scratch + 96 + 8)
    rw [show a.scratch + 96 + 8 = a.scratch + 104 from rfl, W₁.fields, W₂.fields, fOff_same hv ag]

end

end Ssz.RISCV64.ssz_hash_tree_root
