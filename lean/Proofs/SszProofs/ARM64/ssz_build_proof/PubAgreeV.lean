import SszProofs.ARM64.ssz_build_proof.PubCallV
import SszProofs.ARM64.ssz_hash_tree_root.PubAgreeR

/-!
`ssz_build_proof` public trace: the agreement of the two call memories.

- `readable_two`, `valueBytes_two`: a readable byte of run 1 is readable in run 2.
- `SetKeepN`: `SetKeep` with the `Ctx` narrowed to its 48 written bytes; `mC_sameN`: the two
  memories at label 30 of pass 0 agree on it.
- `tmem_sameN`: the label-30 memories of two runs agree on `SetKeepN`.
- `callV_agree_b`: the two `ssz_value_level` call memories agree on `PN`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64 image_two holdsLevel_bytes)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem valueBytes_two (he₁ : entry m₁ a) (he₂ : entry m₂ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    valueBytes m₂ a.type a.value = valueBytes m₁ a.type a.value := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := he₁
  have hv₂ := he₂.1.1
  have hda : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (ag p (Or.inl hp)).symm
  have hva : AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ := fun p hp => (ag p (Or.inr (Or.inl hp))).symm
  have hA := topAgree hv hx hda hva
  rw [← topSpan_eq m₂ a.type a.value hv₂.2.2.2.2.2.2.2.1, topSlot_frame hv hda, hA.same.root, hA.slotSame.span,
    topSpan_eq m₁ a.type a.value hv.2.2.2.2.2.2.2.1]

theorem readable_two (he₁ : entry m₁ a) (he₂ : entry m₂ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) {p : BitVec 64}
    (h : readable m₁ a p) : readable m₂ a p := by
  have hda : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (ag p (Or.inl hp)).symm
  rcases h with h | h | h
  · left; rw [descriptorBytes_frame he₁.1.1 hda]; exact h
  · right; left; rw [valueBytes_two he₁ he₂ ag]; exact h
  · right; right; exact h

/-- `SetKeep` with the `Ctx` narrowed to the 48 bytes SETUP_CTX writes. -/
def SetKeepN (m : Bytes) (a : Args) (z : Nat) (p : BitVec 64) : Prop :=
  readable m a p ∨ Ssz.Layout.Within (a.scratch + 8) 24 p ∨ Ssz.Layout.Within (a.scratch + 96) 48 p ∨
    Ssz.Layout.Within z (65 * 32) p

theorem SetKeepN.keep {m : Bytes} {a : Args} {z : Nat} {p : BitVec 64} (h : SetKeepN m a z p) : SetKeep m a z p := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at *; unfold BuildProofCall.ctxOf scrCtx; omega)))
  · exact Or.inr (Or.inr (Or.inr h))

theorem SetKeepN.of_two (he₁ : entry m₁ a) (he₂ : entry m₂ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {z : Nat} {p : BitVec 64} (h : SetKeepN m₁ a z p) : SetKeepN m₂ a z p := by
  rcases h with h | h | h | h
  · exact Or.inl (readable_two he₁ he₂ ag h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

section
variable (pr : Pr e₁ e₂ m₁ m₂ a)
  (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
  (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch)
include pr big₁ big₂

/-- The nine scratch words of SETUP_CTX hold the same values in both runs. -/
theorem uC_same {k : Nat} (hk : (8 ≤ k ∧ k < 32 ∨ 96 ≤ k ∧ k < 144) ∧ k % 8 = 0) :
    u64At (mC e₂) (a.scratch + k) = u64At (mC e₁) (a.scratch + k) := by
  have V := pr.vals
  have hk' : k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120 ∨ k = 128 ∨ k = 136 ∨ k = 8 ∨ k = 16 ∨ k = 24 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [uC_scr pr.he₁ pr.A₁ big₁ (by omega), uC_scr pr.he₂ pr.A₂ big₂ (by omega)]
  · rw [rdS96, rdS96, V.rT, V.nOff]
  · rw [rdS104, rdS104, V.rT, V.fOff]
  · rw [rdS112, rdS112]
  · rw [rdS120, rdS120]
  · rw [rdS128, rdS128]; show (rS e₂.state + _).toNat = (rS e₁.state + _).toNat; rw [V.rS]
  · rw [rdS136, rdS136, V.base]
  · rw [rdS8, rdS8]
  · rw [rdS16, rdS16]
  · rw [rdS24, rdS24]

/-- At label 30 of pass 0 the two runs agree on `SetKeepN`. -/
theorem mC_sameN {p : BitVec 64} (h : SetKeepN m₁ a (e₁.base.toNat + 8400) p) : mC e₁ p = mC e₂ p := by
  have V := pr.vals
  rcases h with h | h | h | h
  · rw [mC_readable pr.he₁ pr.A₁ big₁ h, mC_readable pr.he₂ pr.A₂ big₂ (readable_two pr.he₁ pr.he₂ pr.ag h)]
    exact pr.ag p h
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    have hu := uC_same pr big₁ big₂ (k := 8 + 8 * (i / 8)) (by omega)
    rw [← Nat.add_assoc] at hu
    have e1 : a.scratch + 8 + i = a.scratch + 8 + 8 * (i / 8) + i % 8 := by omega
    rw [e1]
    exact byte_of_u64 hu.symm (by omega)
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    have hu := uC_same pr big₁ big₂ (k := 96 + 8 * (i / 8)) (by omega)
    rw [← Nat.add_assoc] at hu
    have e1 : a.scratch + 96 + i = a.scratch + 96 + 8 * (i / 8) + i % 8 := by omega
    rw [e1]
    exact byte_of_u64 hu.symm (by omega)
  · have pl := pr.A₁.placed.1
    have tb : textBytes = 10480 := rfl
    have him₁ : image e₁ p := Or.inl (by unfold Ssz.Layout.Within at *; rw [tb]; omega)
    have him₂ : image e₂ p := by
      have : Ssz.Layout.Within e₂.base.toNat textBytes p := by
        rw [← pr.base]; unfold Ssz.Layout.Within at *; rw [tb]; omega
      exact Or.inl this
    rw [mC_image pr.he₁ pr.A₁ big₁ him₁, mC_image pr.he₂ pr.A₂ big₂ him₂]
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < 10480 ∧ p = e₁.base + BitVec.ofNat 64 k := by
      refine ⟨p.toNat - e₁.base.toNat, by unfold Ssz.Layout.Within at *; omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Ssz.Layout.Within at *; omega)]
      have := p.isLt
      unfold Ssz.Layout.Within at *; omega
    have l₂ : (program e₁.base e₁.sha).CodeLoaded e₂.state.mem := by
      rw [pr.base, pr.sha]; exact pr.A₂.linked.library
    exact image_two pr.A₁.linked.library l₂ hk

/-- The label-30 memories of the two runs agree on `SetKeepN`. -/
theorem tmem_sameN {P : Nat} {t₁ t₂ : State} (h₁ : At30 e₁ m₁ a P t₁) (h₂ : At30 e₂ m₂ a P t₂) {p : BitVec 64}
    (h : SetKeepN m₁ a (e₁.base.toNat + 8400) p) : t₁.mem.read8 p = t₂.mem.read8 p := by
  have k₁ := h₁.keep p h.keep
  have h2 : SetKeepN m₂ a (e₂.base.toNat + 8400) p := by
    rw [← pr.base]; exact SetKeepN.of_two pr.he₁ pr.he₂ pr.ag h
  have k₂ := h₂.keep p h2.keep
  exact k₁.trans ((mC_sameN pr big₁ big₂ h).trans k₂.symm)

end

end

end Ssz.ARM64.ssz_build_proof
