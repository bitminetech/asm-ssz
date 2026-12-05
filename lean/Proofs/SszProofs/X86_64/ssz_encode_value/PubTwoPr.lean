import SszProofs.X86_64.ssz_encode_value.PubTwoBase

/-! Values that the two runs of a `Pr` read are equal: the node, the slot, `cursor.out`, the write
flag, the levels, the descriptor, the walk and its bytes. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.Frame (AgreeOn DescSame SlotAgree)
set_option maxHeartbeats 4000000

namespace Pr
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : Pr e₁ e₂ m₁ m₂ a)
include P

theorem agree : AgreeOn (pubRead m₁ a) m₁ m₂ := fun p hp => (P.ag p hp).symm

theorem lvEq : lv m₂ a = lv m₁ a := levelsOf_agreeN P.h₁.entry P.ag

theorem boundEq : boundL m₂ a = boundL m₁ a := by unfold boundL; rw [P.lvEq]

theorem desc : DescSame (D m₁ a) (D m₂ a) :=
  MerkleRec.desc_agree P.h₁.entry.1.1 (fun p hp => P.ag p (Or.inl hp))

theorem u64 {x : Nat} (hx : x + 8 ≤ 2 ^ 64) (h : ∀ q, Within x 8 q → pubRead m₁ a q) :
    u64At m₂ x = u64At m₁ x :=
  Ssz.Proofs.Reference.Frame.u64At_same
    (Ssz.Proofs.Reference.Frame.sameBytes_of_agree (fun p hp => (P.ag p (h p hp)).symm) hx)

theorem idx : nodeIndex m₂ a = nodeIndex m₁ a :=
  Ssz.Proofs.Reference.Frame.nodeIndex_same P.desc a.node

theorem slotEq : slotRef m₂ a = slotRef m₁ a :=
  Ssz.Proofs.Reference.Frame.slotAt_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (P.ag p (Or.inr (Or.inr (Or.inl hp)))).symm) (by have := P.h₁.slotFits; omega))

theorem outEq : out m₂ a = out m₁ a := by
  have := P.h₁.cursorFits
  exact Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (P.ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm) (by omega))

theorem writesEq : writes m₂ a = writes m₁ a := by
  have hx := Ssz.Proofs.Reference.Frame.sameBytes_of_agree (a := a.ctx) (n := 24)
    (fun p hp => (P.ag p (Or.inr (Or.inl hp))).symm) (by have := P.h₁.ctxFits; omega)
  unfold Ssz.Contract.EncodeValue.writes Ssz.Layout.ctxWrite
  rw [Ssz.Proofs.Reference.Frame.u64_in hx 16 (by omega)]

theorem nodeAddrEq (j : Nat) : (D m₂ a).nodeAddr j = (D m₁ a).nodeAddr j :=
  Ssz.Proofs.Reference.Frame.nodeAddr_same P.desc j

theorem nodeRec {j : Nat} (hj : j < (D m₁ a).nodesCount) : nodeRec (D m₂ a) j = nodeRec (D m₁ a) j :=
  Ssz.Proofs.Reference.Frame.nodeRec_same P.desc hj

theorem ndEq : nd m₂ a = nd m₁ a := by
  unfold Ssz.X86_64.ssz_encode_value.nd
  rw [P.idx]; exact P.nodeRec P.h₁.node_idx.1

theorem slEq : sl m₂ a = sl m₁ a := P.slotEq

theorem slotAgree : SlotAgree m₁ m₂ a.desc (nodeIndex m₁ a) (slotRef m₁ a) :=
  ⟨P.h₁.entry.1.1, P.h₁.entry.2.2.2.2.1, fun p hp => P.agree p (Or.inl hp),
    fun p hp => P.agree p (Or.inr (Or.inr (Or.inr (Or.inr hp))))⟩

theorem walkC : encodeWalkC (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) =
    encodeWalkC (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) := by
  rw [P.idx, P.slotEq]; exact Ssz.Proofs.Reference.Frame.encodeWalkC_frame P.slotAgree

theorem W0Eq : W0 m₂ a = W0 m₁ a := by
  rw [← P.h₂.walk_eq, ← P.h₁.walk_eq, P.idx, P.slotEq]
  exact Ssz.Proofs.Reference.Frame.encodeWalk_frame P.slotAgree

theorem encLen : encodedLength m₂ a = encodedLength m₁ a := by
  rw [P.h₂.len_eq, P.h₁.len_eq, P.W0Eq]

theorem span : slotSpan (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) =
    slotSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) := by
  rw [P.idx, P.slotEq]; exact P.slotAgree.slotSame.span

theorem pubReadEq : pubRead m₂ a = pubRead m₁ a := by
  funext p
  unfold pubRead
  have hs : (descriptorAt m₂ a.desc).size = (descriptorAt m₁ a.desc).size := P.desc.size
  rw [P.span, hs]

/-- The `PartRef` of a part step lies in the value's span: its offset and count are the same. -/
theorem part_same {r b : Nat} (hrb : Ssz.Proofs.Reference.CallSite.EncodeChild.PartAt (slotRef m₁ a) (Ssz.X86_64.ssz_encode_value.nd m₁ a) r b) :
    partOffset m₂ r = partOffset m₁ r ∧ partCount m₂ r = partCount m₁ r := by
  have sp := P.h₁.part_span hrb
  have rf := sp.1
  exact ⟨P.u64 (x := r) (by omega) fun q hq => Or.inr (Or.inr (Or.inr (Or.inr (sp.2 q (by
      unfold Within at hq ⊢; omega))))),
    P.u64 (x := r + 8) (by omega) fun q hq => Or.inr (Or.inr (Or.inr (Or.inr (sp.2 q (by
      unfold Within at hq ⊢; omega)))))⟩

theorem body : Ssz.Proofs.Reference.CallSite.EncodeChild.encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) =
    Ssz.Proofs.Reference.CallSite.EncodeChild.encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) := by
  open Ssz.Proofs.Reference.CallSite.EncodeChild in
  have hn : Ssz.Reference.nodeRec (D m₂ a) (nodeIndex m₂ a) = Ssz.Reference.nodeRec (D m₁ a) (nodeIndex m₁ a) := P.ndEq
  have pb : ∀ r b, PartAt (slotRef m₁ a) (Ssz.X86_64.ssz_encode_value.nd m₁ a) r b → partBody m₂ (nd m₁ a) r b = partBody m₁ (nd m₁ a) r b := by
    intro r b hrb
    obtain ⟨o, c⟩ := P.part_same hrb
    unfold partBody; rw [o, c]
  unfold encBody
  rw [P.slotEq, hn]
  by_cases hf : (slotRef m₁ a).form = formPlace
  · rw [if_neg (not_not.mpr hf), if_neg (not_not.mpr hf)]
    by_cases hs : (Ssz.Reference.nodeRec (D m₁ a) (nodeIndex m₁ a)).sszSize = 0
    · rw [if_pos hs, if_pos hs]; exact pb _ _ (Or.inr ⟨hf, hs, rfl, rfl⟩)
    · rw [if_neg hs, if_neg hs]
  · rw [if_pos hf, if_pos hf]
    by_cases hc : (Ssz.Reference.nodeRec (D m₁ a) (nodeIndex m₁ a)).kind = kindContainer
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]; exact pb _ _ (Or.inl ⟨hf, hc, rfl, rfl⟩)

end Pr

end Ssz.X86_64.ssz_encode_value
