import SszProofs.ARM64.ssz_deserialize.PubMemory
import SszProofs.ARM64.ssz_deserialize.PubWriteFacts

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Ssz.ARM64.Bridge
open Ssz.Contract.L2 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (topRoom deSlot)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
variable {u₁ u₂ t₁ t₂ : State} {size : Nat}

private theorem writeFrame_same (w : WritePublic e₁ e₂ m₁ m₂ a)
    (k : Nat) (hk : k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120 ∨ k = 128 ∨
      (k = 136 ∧ writeRoot m₁ a = false)) :
    (writeCallMem e₁.state t₁.mem (writeRoot m₁ a)).read64 (S0 e₁.state + BitVec.ofNat 64 k) =
      (writeCallMem e₂.state t₂.mem (writeRoot m₂ a)).read64 (S0 e₂.state + BitVec.ofNat 64 k) := by
  have v : writeRoot m₁ a = writeRoot m₂ a := by unfold writeRoot; rw [w.root]
  have f₁ := callMem_frame e₁.state t₁.mem (writeRoot m₁ a)
  have f₂ := callMem_frame e₂.state t₂.mem (writeRoot m₂ a)
  rcases hk with rfl | rfl | rfl | rfl | rfl | ⟨rfl, hf⟩
  · exact f₁.p.trans (w.output.trans f₂.p.symm)
  · exact f₁.b.trans (w.output.trans f₂.b.symm)
  · rw [f₁.form, f₂.form, v]
  · exact f₁.scope.trans (w.countReg.trans f₂.scope.symm)
  · exact f₁.pos.trans (w.startReg.trans f₂.pos.symm)
  · rw [f₁.next hf, f₂.next (v.symm.trans hf), w.output, w.memSize]

private theorem writeContext_same (h₁ : entry m₁ a) (h₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (w : WritePublic e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch)
    (g₁ : At89C e₁ m₁ a u₁) (g₂ : At89C e₂ m₂ a u₂)
    (z₁ : Zeroed e₁ m₁ a u₁ t₁ size) (z₂ : Zeroed e₂ m₂ a u₂ t₂ size)
    (extent₁ : size ≤ valueExtent m₁ a) (extent₂ : size ≤ valueExtent m₂ a)
    (p : Address) (hp : Ssz.Layout.Within (a.scratch + 96) 48 p) :
    writeBytes e₁ m₁ a t₁ p = writeBytes e₂ m₂ a t₂ p := by
  have end' := (scr_fit h₁).1
  have enough₁ := big_size h₁ big₁
  have enough₂ := big_size h₂ big₂
  have fit : a.scratch + 96 + 48 ≤ 2 ^ 64 := by omega
  obtain ⟨k, hk, word⟩ := word_of_range (n := 6) fit hp
  have address : BitVec.ofNat 64 (a.scratch + 96 + 8 * k) =
      cA e₁.state + BitVec.ofNat 64 (8 * k) := by
    rw [cA_add, rS_add A₁, Nat.add_assoc]
  rw [address] at word
  by_cases mode : k = 2
  · subst k
    have mem₁ := (callMem_ctx h₁ A₁ big₁ t₁.mem (writeRoot m₁ a)).1
    have mem₂ := (callMem_ctx h₂ A₂ big₂ t₂.mem (writeRoot m₂ a)).1
    rw [← w.context] at mem₂
    exact byte_of_word_eq (mem₁.trans mem₂.symm) word
  by_cases limit : k = 3
  · subst k
    have mem₁ := (callMem_ctx h₁ A₁ big₁ t₁.mem (writeRoot m₁ a)).2
    have mem₂ := (callMem_ctx h₂ A₂ big₂ t₂.mem (writeRoot m₂ a)).2
    rw [← w.context, ← w.startReg, ← w.countReg] at mem₂
    exact byte_of_word_eq (mem₁.trans mem₂.symm) word
  have hit : Ssz.Layout.Within (a.scratch + 96 + 8 * k) 8 p :=
    (within_nat_iff (by omega : a.scratch + 96 + 8 * k + 8 ≤ 2 ^ 64) p).mp (address.symm ▸ word)
  have outside : ¬Ssz.Layout.Within (a.scratch + 112) 16 p := by
    unfold Ssz.Layout.Within at hit ⊢
    omega
  have scr₁ : scratchBytes m₁ a.scratch p := by
    unfold scratchBytes Ssz.Layout.Within at *
    omega
  have scr₂ : scratchBytes m₂ a.scratch p := by
    unfold scratchBytes Ssz.Layout.Within at *
    omega
  unfold writeBytes
  rw [write_scratch_context h₁ A₁ big₁ g₁ z₁ extent₁ (writeRoot m₁ a) p scr₁ outside,
    write_scratch_context h₂ A₂ big₂ g₂ z₂ extent₂ (writeRoot m₂ a) p scr₂ outside,
    memF_frame h₁ A₁ big₁ (notStack A₁ (Or.inr (Or.inr scr₁))),
    memF_frame h₂ A₂ big₂ (notStack A₂ (Or.inr (Or.inr scr₂)))]
  have old := contextWords_same h₁ h₂ A₁ A₂ pub agree k hk
  rw [← w.scratch, ← cA_add] at old
  exact byte_of_word_eq old word

/-- The two write-mode call states agree on every decoder input byte that controls its trace. -/
theorem writeCallBytes_same (h₁ : entry m₁ a) (h₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (w : WritePublic e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch)
    (g₁ : At89C e₁ m₁ a u₁) (g₂ : At89C e₂ m₂ a u₂)
    (z₁ : Zeroed e₁ m₁ a u₁ t₁ size) (z₂ : Zeroed e₂ m₂ a u₂ t₂ size)
    (wr₁ : writtenExtent m₁ a = size)
    (extent₁ : size ≤ valueExtent m₁ a) (extent₂ : size ≤ valueExtent m₂ a) :
    ∀ p, DecRdN (writeBytes e₁ m₁ a t₁) (dArgsFor m₁ a e₁.state (topRoom (DD m₁ a) size)) p →
      writeBytes e₁ m₁ a t₁ p = writeBytes e₂ m₂ a t₂ p := by
  have setup := write_top_setup h₁ A₁ big₁ g₁ z₁ wr₁ extent₁
  have inp₁ := write_inputs h₁ A₁ big₁ g₁ z₁ extent₁ (writeRoot m₁ a)
  have inp₂ := write_inputs h₂ A₂ big₂ g₂ z₂ extent₂ (writeRoot m₂ a)
  have descAgree : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have descEq := descriptorBytes_frame h₁.1 descAgree
  have frame (p : Address) (k : Nat)
      (hk : k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120 ∨ k = 128 ∨ (k = 136 ∧ writeRoot m₁ a = false))
      (hp : Ssz.ARM64.Within (S0 e₁.state + BitVec.ofNat 64 k) 8 p) :
      writeBytes e₁ m₁ a t₁ p = writeBytes e₂ m₂ a t₂ p := by
    have eq := writeFrame_same (t₁ := t₁) (t₂ := t₂) w k hk
    rw [← w.sp] at eq
    exact byte_of_word_eq eq hp
  intro p hp
  apply (decRdN_top (room := topRoom (DD m₁ a) size) setup p).mp at hp
  rcases hp with desc | ctx | slot | pos | ⟨place, next⟩ | enc
  · exact (inp₁.1 p desc).trans ((descAgree p desc).symm.trans (inp₂.1 p (descEq ▸ desc)).symm)
  · exact writeContext_same h₁ h₂ A₁ A₂ pub agree w big₁ big₂ g₁ g₂ z₁ z₂ extent₁ extent₂ p ctx
  · obtain ⟨k, hk, word⟩ := word_of_range (n := 4) setup.slFits slot
    rw [ofNat_slot_add h₁ A₁ big₁] at word
    exact frame p (96 + 8 * k) (by omega) word
  · have word := (within_nat_iff (by have h := setup.cFits; unfold Fits at h; omega) p).mpr pos
    rw [ofNat_cur h₁ A₁ big₁] at word
    exact frame p 128 (by simp) word
  · have fixed : writeRoot m₁ a = false := by
      apply decide_eq_false
      intro var
      unfold deSlot at place
      rw [rootNode_rec h₁, if_neg (not_not_intro var)] at place
      exact absurd place (show formTop ≠ formPlace by decide)
    have word := (within_nat_iff (by have h := setup.cFits; unfold Fits at h; omega) p).mpr next
    rw [ofNat_cur_add h₁ A₁ big₁] at word
    exact frame p 136 (by simp [fixed]) word
  · have next : Ssz.Layout.Within (startN m₂ a) (byteListCount m₂ a.serialized) p := by
      rwa [← w.start, ← w.count]
    exact (inp₁.2 p enc).trans ((agree p (Or.inr (Or.inr (Or.inl enc)))).symm.trans (inp₂.2 p next).symm)

end
end Ssz.ARM64.ssz_deserialize
