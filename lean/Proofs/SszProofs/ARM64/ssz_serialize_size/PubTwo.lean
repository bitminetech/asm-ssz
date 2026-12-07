import SszProofs.ARM64.ssz_serialize_size.PubVals

/-!
`ssz_serialize_size` and `ssz_serialize`, two runs with the same arguments and memories that
agree on the caller's readable bytes: the descriptor and the value agree (`desc_two`,
`vb_two`), the shared values of the head and the setup (`Two`, `two_of`), the slot span of a
call memory (`span_gen`), and the agreement of the two first call memories on `EncRdN`
(`enc_agree1`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Two call memories agree on the bytes that agree after ENTER and on the written words. -/
theorem memF_agr' {b : BitVec 64} {s s' : State} (h1 : S0 s' = S0 s) (h2 : rS s' = rS s) (h3 : rT s' = rT s)
    (h4 : nOff s' = nOff s) (h5 : fOff s' = fOff s) (h6 : rV s' = rV s) (h7 : formV s' = formV s) {p : BitVec 64}
    (h : (m0 s).read8 p = (m0 s').read8 p ∨ FWg (rS s) (S0 s) p) : (memF b s).read8 p = (memF b s').read8 p := by
  have h8 : hA s' = hA s := by unfold hA; rw [h2]
  rw [memF_eq_G b s, memF_eq_G b s', h1, h2, h3, h4, h5, h6, h7, h8]
  exact memG_agr' (G := fun p => (m0 s).read8 p = (m0 s').read8 p) (fun p hp => hp) _ _ _ _ _ _ _ _ _ p h

section
variable {o0 t v sc x3 : Nat} {R₁ W₁ R₂ W₂ : Address → Prop} {e₁ e₂ : Env} {m₁ m₂ : Bytes}

theorem hda_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) :
    Frame.AgreeOn (descriptorBytes m₁ t) m₁ m₂ := fun p hp => (ag p (L.rD p hp)).symm

theorem hva_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) :
    Frame.AgreeOn (valueBytes m₁ t v) m₁ m₂ := fun p hp => (ag p (L.rV p hp)).symm

theorem desc_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) :
    Frame.DescSame (descriptorAt m₁ t) (descriptorAt m₂ t) :=
  Frame.descSame_of_agree L.tv.1 (hda_two L ag)

theorem hdb_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) :
    descriptorBytes m₂ t = descriptorBytes m₁ t :=
  Frame.descriptorBytes_frame L.tv.1 (hda_two L ag)

theorem vb_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) :
    valueBytes m₂ t v = valueBytes m₁ t v := by
  obtain ⟨x, hx⟩ := L.tv.2
  have hA := Frame.topAgree L.tv.1 hx (hda_two L ag) (hva_two L ag)
  have hS := hA.same
  have hr₁ : (descriptorAt m₁ t).root < (descriptorAt m₁ t).nodesCount := L.tv.1.2.2.2.2.2.2.2.1
  have hr₂ : (descriptorAt m₂ t).root < (descriptorAt m₂ t).nodesCount := by
    rw [hS.root, hS.nodesCount]; exact hr₁
  have e1 := Frame.topSpan_eq m₁ t v hr₁
  have e2 := Frame.topSpan_eq m₂ t v hr₂
  rw [← e2, hS.root, Frame.topSlot_frame L.tv.1 (hda_two L ag), hA.slotSame.span, e1]

theorem nodeN_two (L : L2In m₁ t v sc R₁ W₁) (ag : ∀ p, R₁ p → m₁ p = m₂ p) : nodeN m₂ t = nodeN m₁ t := by
  have hD := desc_two L ag
  unfold nodeN
  rw [hD.root, Frame.nodeAddr_same hD]

/-- What the head, the setup and the first call share between two runs. -/
structure Two (e₁ e₂ : Env) (m₁ m₂ : Bytes) (t sc : Nat) : Prop where
  hS0 : S0 e₂.state = S0 e₁.state
  hrT : rT e₂.state = rT e₁.state
  hrV : rV e₂.state = rV e₁.state
  hrS : rS e₂.state = rS e₁.state
  hrX : rX e₂.state = rX e₁.state
  hnOff : nOff e₂.state = nOff e₁.state
  hfOff : fOff e₂.state = fOff e₁.state
  hform : formV e₂.state = formV e₁.state
  hnodeA : nodeA e₂.state = nodeA e₁.state
  hsz : scratchSize m₂ sc = scratchSize m₁ sc
  hneed : (rootNode m₂ t).scratch = (rootNode m₁ t).scratch

theorem two_of (L₁ : L2In m₁ t v sc R₁ W₁) (L₂ : L2In m₂ t v sc R₂ W₂)
    (A₁ : Adm o0 t v sc x3 R₁ W₁ e₁ m₁) (A₂ : Adm o0 t v sc x3 R₂ W₂ e₂ m₂)
    (ag : ∀ p, R₁ p → m₁ p = m₂ p) (hsp : e₁.state.sp = e₂.state.sp) : Two e₁ e₂ m₁ m₂ t sc := by
  have hD := desc_two L₁ ag
  have hroot := Frame.rootNode_frame L₁.tv.1 (hda_two L₁ ag)
  have hsz : scratchSize m₂ sc = scratchSize m₁ sc := by
    unfold scratchSize
    have := (scr_fit L₁).1
    have := (scr_fit L₁).2.1
    exact Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (ag p (L₁.rS p hp)).symm) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsz, by rw [hroot]⟩
  · rw [S0_eq, S0_eq, hsp]
  · rw [reg0 A₁, reg0 A₂]
  · rw [reg1 A₁, reg1 A₂]
  · rw [reg2 A₁, reg2 A₂]
  · rw [reg3 A₁, reg3 A₂]
  · rw [nOff_val L₁ A₁, nOff_val L₂ A₂, hD.nodesOffset]
  · rw [fOff_val L₁ A₁, fOff_val L₂ A₂, hD.fieldsOffset]
  · unfold formV; rw [szz_val L₁ A₁, szz_val L₂ A₂, hroot]
  · rw [nodeA_val L₁ A₁, nodeA_val L₂ A₂, nodeN_two L₁ ag]

/-- The slot's span in a call memory `M` that agrees with `m` on the descriptor and the value. -/
theorem span_gen {M : Bytes} (L : L2In m₁ t v sc R₁ W₁) {sl c : Nat}
    (hd : ∀ p, descriptorBytes m₁ t p → M p = m₁ p) (hv : ∀ p, valueBytes m₁ t v p → M p = m₁ p)
    (hslot : slotAt M sl = Ssz.Reference.topSlot (descriptorAt m₁ t) v) :
    Ssz.Contract.L0.slotSpan (EncodeValue.D M (EncodeTop.encArgs m₁ t sc sl c)) M
      (EncodeValue.nodeIndex M (EncodeTop.encArgs m₁ t sc sl c)) (EncodeValue.slotRef M (EncodeTop.encArgs m₁ t sc sl c)) =
      valueBytes m₁ t v := by
  obtain ⟨x, hx⟩ := L.tv.2
  have hr : (descriptorAt m₁ t).root < (descriptorAt m₁ t).nodesCount := L.tv.1.2.2.2.2.2.2.2.1
  have hts := EncodeTop.topSlot_eq m₁ t v hr
  have hA := Frame.topAgree L.tv.1 hx hd hv
  rw [← hts] at hA
  have hS := hA.same
  have hni : EncodeValue.nodeIndex M (EncodeTop.encArgs m₁ t sc sl c) = (descriptorAt m₁ t).root := by
    show (descriptorAt M t).nodeIndex ((descriptorAt m₁ t).nodeAddr (descriptorAt m₁ t).root) = _
    rw [Frame.nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
  have hsr : EncodeValue.slotRef M (EncodeTop.encArgs m₁ t sc sl c) = Ssz.Reference.topSlot (descriptorAt m₁ t) v := hslot
  have hD : EncodeValue.D M (EncodeTop.encArgs m₁ t sc sl c) = descriptorAt M t := rfl
  rw [hni, hsr, hD, hA.slotSame.span, hts]
  exact Frame.topSpan_eq m₁ t v hr

end

end Ssz.ARM64.ssz_serialize_size
