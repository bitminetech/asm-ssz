import SszProofs.ARM64.ssz_hash_tree_root.PathsX

/-!
`ssz_hash_tree_root`, two runs from memories that agree on the readable bytes: the values
the traces depend on (the registers, the descriptor words, the root node's words) are the
same, hence so are the events of the head, of SETUP_CTX and of the work store, and the
branch at the size check.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem descSame_two (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) :=
  Ssz.Proofs.Reference.Frame.descSame_of_agree he.1.1 (fun p hp => (ag p (Or.inl hp)).symm)

theorem nodeN_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) : nodeN m₂ a = nodeN m₁ a := by
  have hD := descSame_two he ag
  unfold nodeN; rw [Ssz.Proofs.Reference.Frame.nodeAddr_same hD, hD.root]

theorem rootNode_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    rootNode m₂ a.type = rootNode m₁ a.type := by
  have hD := descSame_two he ag
  unfold rootNode; rw [hD.root, hD.node]

theorem scratchSize_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    scratchSize m₂ a.scratch = scratchSize m₁ a.scratch := by
  have sf := scr_fit he
  unfold scratchSize
  exact Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (ag p (Or.inr (Or.inr hp))).symm) (by omega))

theorem big_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    (scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) =
      (scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch) := by
  rw [scratchSize_same he ag, rootNode_same he ag]

/-- The registers and the words the traces depend on are the same in both runs. -/
structure Vals (e₁ e₂ : Env) : Prop where
  rT : rT e₂.state = rT e₁.state
  rV : rV e₂.state = rV e₁.state
  rS : rS e₂.state = rS e₁.state
  rR : rR e₂.state = rR e₁.state
  S0 : S0 e₂.state = S0 e₁.state
  nOff : nOff e₂.state = nOff e₁.state
  fOff : fOff e₂.state = fOff e₁.state
  rootI : rootI e₂.state = rootI e₁.state
  nodeA : nodeA e₂.state = nodeA e₁.state
  szz : szz e₂.state = szz e₁.state
  needW : needW e₂.state = needW e₁.state
  szW : szW e₂.state = szW e₁.state
  base : e₂.base = e₁.base

theorem vals_two (he₁ : entry m₁ a) (he₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (hb : e₁.base = e₂.base)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) : Vals e₁ e₂ := by
  have hD := descSame_two he₁ ag
  refine ⟨by rw [reg0 A₁, reg0 A₂], by rw [reg1 A₁, reg1 A₂], by rw [reg2 A₁, reg2 A₂], by rw [reg3 A₁, reg3 A₂],
    by rw [S0_eq, S0_eq, hsp], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb.symm⟩
  · rw [nOff_val he₁ A₁, nOff_val he₂ A₂, hD.nodesOffset]
  · rw [fOff_val he₁ A₁, fOff_val he₂ A₂, hD.fieldsOffset]
  · rw [rootI_val he₁ A₁, rootI_val he₂ A₂, hD.root]
  · rw [nodeA_val he₁ A₁, nodeA_val he₂ A₂, nodeN_same he₁ ag]
  · rw [szz_val he₁ A₁, szz_val he₂ A₂, rootNode_same he₁ ag]
  · rw [needW_val he₁ A₁, needW_val he₂ A₂, rootNode_same he₁ ag]
  · rw [szW_val he₁ A₁, szW_val he₂ A₂, scratchSize_same he₁ ag]

theorem Vals.headTr_eq (V : Vals e₁ e₂) : headTr e₂.base e₂.state = headTr e₁.base e₁.state := by
  unfold Ssz.ARM64.ssz_hash_tree_root.headTr; rw [V.base, V.S0, V.rT, V.rS, V.nodeA]

theorem Vals.setTr_eq (V : Vals e₁ e₂) : setTr e₂.base e₂.state = setTr e₁.base e₁.state := by
  unfold Ssz.ARM64.ssz_hash_tree_root.setTr cA hA; rw [V.base, V.S0, V.rT, V.rS, V.nodeA]

theorem Vals.midTr_eq (V : Vals e₁ e₂) : midTr e₂.base e₂.state = midTr e₁.base e₁.state := by
  unfold Ssz.ARM64.ssz_hash_tree_root.midTr wA; rw [V.base, V.S0, V.rS]

end

end Ssz.ARM64.ssz_hash_tree_root
