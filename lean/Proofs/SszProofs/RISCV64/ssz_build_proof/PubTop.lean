import SszProofs.RISCV64.ssz_build_proof.PubPass30
import SszProofs.RISCV64.ssz_build_proof.PubSeg
import SszProofs.RISCV64.ssz_hash_tree_root.PubE

/-! `ssz_build_proof` public trace: label 30 to label 31 of a pass in both runs (`Pr.top`): the two
`ssz_value_level` calls have the same trace (`ssz_hash_tree_root.callV_same`, agreement `pubAgreeN`). -/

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

theorem Pr.descSame : Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) := by
  have hv : DescriptorValid m₁ a.type := pr.ent₁.1.1
  have hag : ∀ p, descriptorBytes m₁ a.type p → m₂ p = m₁ p := fun p hp => (pr.ag p (Or.inl hp)).symm
  exact Ssz.Proofs.Reference.Frame.descSame_of_agree hv hag

theorem Pr.topSlot_same : Ssz.Proofs.Reference.MerkleLinks.topSlot m₂ a.type a.value =
    Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value :=
  Ssz.Proofs.Reference.Frame.topSlot_frame pr.ent₁.1.1 (fun p hp => (pr.ag p (Or.inl hp)).symm)

theorem Pr.topSlotRef_same : Ssz.Reference.topSlotRef m₂ a.type a.value = Ssz.Reference.topSlotRef m₁ a.type a.value := by
  have hD := pr.descSame
  simp only [Ssz.Reference.topSlotRef, hD.root, hD.node]

theorem Pr.vlArgs_same (s : Nat) : vlArgs m₂ a s = vlArgs m₁ a s := by
  have hD := pr.descSame
  unfold vlArgs; rw [hD.root, Ssz.Proofs.Reference.Frame.nodeAddr_same hD]

end

end Ssz.RISCV64.ssz_build_proof
