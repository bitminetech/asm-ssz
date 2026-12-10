import SszProofs.ARM64.ssz_deserialize_size.PubLocal
import SszProofs.ARM64.ssz_deserialize_size.After2

/-! Public event equality for the ARM64 caller's branches around the decode call. -/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Ssz.Layout Ssz.Contract.DeserializeSize
open Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000

theorem topEvents_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : entry m₁ a) (h₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂) :
    fixRefuseEvents e₁.base e₁.state = fixRefuseEvents e₂.base e₂.state ∧
      fixGoEvents e₁.base e₁.state = fixGoEvents e₂.base e₂.state ∧
      varGoEvents e₁.base e₁.state = varGoEvents e₂.base e₂.state ∧
      (∀ sameEnd, fixAfterEvents e₁.base e₁.state sameEnd = fixAfterEvents e₂.base e₂.state sameEnd) ∧
      (∀ sameEnd, varAfterEvents e₁.base e₁.state sameEnd = varAfterEvents e₂.base e₂.state sameEnd) ∧
      (∀ offset, pev e₁.base offset (S0 e₁.state) = pev e₂.base offset (S0 e₂.state)) := by
  obtain ⟨root, _, _, _⟩ := publicWords_same h₁ agree
  have hs : S0 e₁.state = S0 e₂.state :=
    (S0_eq e₁.state).trans ((congrArg (· - BitVec.ofNat 64 160) pub.2.2.2.2.1).trans (S0_eq e₂.state).symm)
  have hr : rS e₁.state = rS e₂.state := (reg2 A₁).trans (reg2 A₂).symm
  have hc : cA e₁.state = cA e₂.state := congrArg (fun p => p + 96#64) hr
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have d := descSame_of_agree h₁.1 hd
  have hn : nodeA e₁.state = nodeA e₂.state := by
    rw [nodeA_val h₁ A₁, nodeA_val h₂ A₂]
    unfold nodeN
    rw [d.root, nodeAddr_same d]
  have hk : kindW e₁.state = kindW e₂.state := by
    rw [kindW_val h₁ A₁, kindW_val h₂ A₂, root]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fixRefuseEvents, pub.1, hs, hk]
  · simp only [fixGoEvents, fixCallEvents, pub.1, hs, hn, hk]
  · simp only [varGoEvents, varCallEvents, pub.1, hs]
  · intro sameEnd
    simp only [fixAfterEvents, trailEvents, pub.1, hs, hn, hc]
  · intro sameEnd
    simp only [varAfterEvents, trailEvents, pub.1, hs, hc, hk]
  · intro offset
    rw [pub.1, hs]

/-- The caller's BL events agree when both sites target the local decoder. -/
theorem topCallEvent_same {e₁ e₂ : Env} {m₂ : Bytes} {a : Args} {u₁ u₂ t₁ t₂ : State}
    {o : Nat} {off : BitVec 64} {M₁ M₂ : Arm64.Memory}
    (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (call₁ : AtCall e₁.base e₁.state u₁ t₁ o M₁) (call₂ : AtCall e₂.base e₂.state u₂ t₂ o M₂)
    (target : BitVec.ofNat 64 o + off = BitVec.ofNat 64 6448) :
    mkEvent e₁.sha (.bl off) t₁ = mkEvent e₂.sha (.bl off) t₂ := by
  have hp : t₁.pc = t₂.pc := by rw [call₁.pc, call₂.pc, pub.1]
  have hs : t₁.sp = t₂.sp :=
    call₁.sp.trans ((S0_eq e₁.state).trans
      ((congrArg (· - BitVec.ofNat 64 160) pub.2.2.2.2.1).trans (S0_eq e₂.state).symm) |>.trans call₂.sp.symm)
  have hn₂ : t₂.pc + off ≠ e₂.sha := by
    rw [call₂.pc, BitVec.add_assoc, target]
    exact local_ne_sha (by decide) A₂.placed
  simp only [mkEvent, lowOf, accessesOf, targetOf, hp, hs, pub.2.1, if_neg hn₂]

end Ssz.ARM64.ssz_deserialize_size
