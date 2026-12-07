import SszProofs.ARM64.ssz_decode_value.Paths
import SszProofs.Reference.FrameContractCodec
import SszProofs.Reference.DecodeWalkAgree

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue Ssz.Contract.L0 Ssz.Layout
open Ssz.Proofs.Reference.Frame

/-- Decoder inputs affecting where execution reads, writes, and branches. -/
def DecRdN (m : Bytes) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Ssz.Layout.Within a.ctx 48 p ∨ Ssz.Layout.Within a.slot 32 p ∨
    Ssz.Layout.Within a.cursor 8 p ∨
    ((slotRef m a).form = formPlace ∧ Ssz.Layout.Within (a.cursor + 8) 8 p) ∨
    Ssz.Layout.Within (pos m a) (endAddr m a - pos m a) p

/-- The machine events of admissible decoder runs agree on the narrow input footprint. -/
def DecPubN : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (f₁ f₂ : State) (evs₁ evs₂ : List Event),
    entry m₁ a → entry m₂ a →
    bmachine.admissible e₁ m₁ a → bmachine.admissible e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, DecRdN m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ → evs₁ = evs₂

theorem decRdN_readable {m : Bytes} {a : Args} {p : Address} (h : DecRdN m a p) :
    readable m a p := by
  rcases h with h | h | h | h | ⟨_, h⟩ | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega)))
  · exact Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega)))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Both executions see the same descriptor and input bounds. The initial allocation cursor can
affect the decoder only for an in-place slot. -/
theorem nums_frame_narrow {m m' : Bytes} {a : Args} (he : entry m a)
    (ha : AgreeOn (DecRdN m a) m m') :
    DescSame (D m a) (D m' a) ∧ nodeIndex m' a = nodeIndex m a ∧ slotRef m' a = slotRef m a ∧
      scope m' a = scope m a ∧ pos m' a = pos m a ∧
      ((slotRef m a).form = formPlace → next m' a = next m a) ∧
      endAddr m' a = endAddr m a ∧ writes m' a = writes m a := by
  have hS := descSame_of_agree he.1.1 (ha.mono fun _ hp => Or.inl hp)
  have hs := sameBytes_of_agree (ha.mono fun _ hp => Or.inr (Or.inr (Or.inl hp))) he.2.2.2.1
  have hc : Fits a.cursor 16 := he.2.2.2.2.2.1
  have hxb : Fits a.ctx 64 := he.1.2.2.1
  have hp := sameBytes_of_agree (ha.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
    (show Fits a.cursor 8 by unfold Fits at hc ⊢; omega)
  have hx := sameBytes_of_agree (ha.mono fun _ h => Or.inr (Or.inl h))
    (show Fits a.ctx 48 by unfold Fits at hxb ⊢; omega)
  refine ⟨hS, nodeIndex_same hS a.node, slotAt_same (sb_sub hs (Nat.le_refl _) (by omega)),
    u64_in hs 24 (by omega), u64At_same hp, ?_, u64_in hx 24 (by omega), ?_⟩
  · intro h
    exact u64At_same (sameBytes_of_agree (ha.mono fun _ hn => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hn⟩)))))
      (show Fits (a.cursor + 8) 8 by unfold Fits at hc ⊢; omega))
  · unfold writes
    rw [show ctxWrite m' a.ctx = ctxWrite m a.ctx from u64_in hx 16 (by omega)]

/-- The narrow bytes determine the locations of both contract footprints. -/
theorem footprint_frame_narrow {m m' : Bytes} {a : Args} (he : entry m a)
    (ha : AgreeOn (DecRdN m a) m m') :
    readable m' a = readable m a ∧ writable m' a = writable m a := by
  obtain ⟨hS, hi, hs, _, hp, hn, he', hw⟩ := nums_frame_narrow he ha
  have hfit : Fits a.ctx 64 := he.1.2.2.1
  have hx := sameBytes_of_agree (ha.mono fun _ h => Or.inr (Or.inl h))
    (show Fits a.ctx 48 by unfold Fits at hfit ⊢; omega)
  have hsha : ctxSha m' a.ctx = ctxSha m a.ctx := u64_in hx 32 (by omega)
  have hz : ctxZero m' a.ctx = ctxZero m a.ctx := u64_in hx 40 (by omega)
  have hd := descriptorBytes_frame he.1.1 (ha.mono fun _ h => Or.inl h)
  constructor
  · funext p
    unfold readable sharedReads
    rw [hd, hsha, hz, hp, he']
  · funext p
    have hpl : inPlace m' a = inPlace m a := by unfold inPlace; rw [hi, hS.node]
    unfold writable valueRegion
    rw [hw, hs, hpl]
    by_cases hf : (slotRef m a).form = formPlace
    · rw [hn hf]
    · simp only [if_neg hf]

/-- The reference verdict is independent of the initial allocation cursor for non-place slots. -/
theorem verdict_frame_narrow {m m' : Bytes} {a : Args} (he : entry m a)
    (ha : AgreeOn (DecRdN m a) m m') : wv m' a = wv m a := by
  obtain ⟨hS, hi, hs, hsc, hp, hn, he', _⟩ := nums_frame_narrow he ha
  obtain ⟨hco, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hw := Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid (m := m) (m' := m') (d := a.desc)
    (e := endAddr m a) (pos0 := pos m a) he.1.1
    (ha.mono fun _ h => Or.inl h)
    (ha.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) hco
  unfold wv
  rw [hi, hs, hsc, hp, he', valueFuel_same hS]
  change Ssz.Reference.decWalk (D m' a) m' (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a)
      (scope m a) ⟨pos m a, next m' a, []⟩ =
    Ssz.Reference.decWalk (descriptorAt m a.desc) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a)
      (scope m a) ⟨pos m a, next m a, []⟩
  rw [← hw]
  by_cases hf : (slotRef m a).form = formPlace
  · rw [hn hf]
    rfl
  · rw [Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq]
    unfold Ssz.Reference.decWalk
    unfold Ssz.Reference.decStep
    simp only [if_pos hf]
    rfl

end Ssz.ARM64.ssz_decode_value
