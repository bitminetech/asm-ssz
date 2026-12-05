import SszProofs.ARM64.ssz_hash_tree_root.PubVals
import SszProofs.ARM64.ssz_hash_tree_root.PubVal
import SszProofs.ARM64.ssz_hash_tree_root.CallR1
import SszProofs.ARM64.ssz_level_root.PubAgree

/-!
The agreement of the two `ssz_value_level` call memories of `ssz_hash_tree_root` on `PN`
(`callV_agree`): the descriptor and the value keep their entry bytes, the `Ctx` words, the
`sha` header and the slot words are the words SETUP_CTX writes (the same in both runs).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem valueBytes_two (he₁ : entry m₁ a) (he₂ : entry m₂ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    valueBytes m₂ a.type a.value = valueBytes m₁ a.type a.value := by
  obtain ⟨⟨hv, x, hx⟩, _⟩ := he₁
  have hv₂ := he₂.1.1
  have hda : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ :=
    fun p hp => (ag p (Or.inl hp)).symm
  have hva : Ssz.Proofs.Reference.Frame.AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ :=
    fun p hp => (ag p (Or.inr (Or.inl hp))).symm
  have hA := Ssz.Proofs.Reference.Frame.topAgree hv hx hda hva
  rw [← Ssz.Proofs.Reference.Frame.topSpan_eq m₂ a.type a.value hv₂.2.2.2.2.2.2.2.1,
    Ssz.Proofs.Reference.Frame.topSlot_frame hv hda, hA.same.root, hA.slotSame.span,
    Ssz.Proofs.Reference.Frame.topSpan_eq m₁ a.type a.value hv.2.2.2.2.2.2.2.1]

theorem readable_two (he₁ : entry m₁ a) (he₂ : entry m₂ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) {p : BitVec 64}
    (h : readable m₁ a p) : readable m₂ a p := by
  have hda : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ :=
    fun p hp => (ag p (Or.inl hp)).symm
  rcases h with h | h | h
  · left; rw [Ssz.Proofs.Reference.Frame.descriptorBytes_frame he₁.1.1 hda]; exact h
  · right; left; rw [valueBytes_two he₁ he₂ ag]; exact h
  · right; right; exact h

/-! ## The call memory at the first BL, in two runs -/

section
variable (he₁ : entry m₁ a) (he₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
  (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
  (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (V : Vals e₁ e₂)
include he₁ he₂ A₁ A₂ big₁ big₂ V

/-- The nine scratch words of SETUP_CTX hold the same values in both runs. -/
theorem uB_same {k : Nat} (hk : ((96 ≤ k ∧ k < 144) ∨ (8 ≤ k ∧ k < 32)) ∧ k % 8 = 0) :
    u64At (mB e₂) (a.scratch + k) = u64At (mB e₁) (a.scratch + k) := by
  have hk' : k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120 ∨ k = 128 ∨ k = 136 ∨ k = 8 ∨ k = 16 ∨ k = 24 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [uB_scr he₁ A₁ big₁ (by omega), uB_scr he₂ A₂ big₂ (by omega)]
  · rw [rdS96, rdS96, V.rT, V.nOff]
  · rw [rdS104, rdS104, V.rT, V.fOff]
  · rw [rdS112, rdS112]
  · rw [rdS120, rdS120]
  · rw [rdS128, rdS128]; show (rS e₂.state + _).toNat = (rS e₁.state + _).toNat; rw [V.rS]
  · rw [rdS136, rdS136, V.base]
  · rw [rdS8, rdS8]
  · rw [rdS16, rdS16]
  · rw [rdS24, rdS24]

/-- A byte of the `Ctx` or of the `sha` header of the call memory is the same in both runs. -/
theorem mB_region_same {p : BitVec 64}
    (h : Ssz.Layout.Within (a.scratch + 96) 48 p ∨ Ssz.Layout.Within (a.scratch + 8) 24 p) : mB e₁ p = mB e₂ p := by
  rcases h with h | h
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    have hu := uB_same he₁ he₂ A₁ A₂ big₁ big₂ V (k := 96 + 8 * (i / 8)) (by omega)
    rw [← Nat.add_assoc] at hu
    have e1 : a.scratch + 96 + i = a.scratch + 96 + 8 * (i / 8) + i % 8 := by omega
    rw [e1]
    exact byte_of_u64 hu.symm (by omega)
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    have hu := uB_same he₁ he₂ A₁ A₂ big₁ big₂ V (k := 8 + 8 * (i / 8)) (by omega)
    rw [← Nat.add_assoc] at hu
    have e1 : a.scratch + 8 + i = a.scratch + 8 + 8 * (i / 8) + i % 8 := by omega
    rw [e1]
    exact byte_of_u64 hu.symm (by omega)

end

section
variable {e : Env} {m : Bytes} {a : Args}

theorem slotWord (A : Adm e m a) (j : Nat) (hj : j < 3) :
    u64At (mB e) (slotN e.state + 8 * j) = if j = 2 then (formV e.state).toNat else (rV e.state).toNat := by
  have r := room A
  have e0 : BitVec.ofNat 64 (slotN e.state) = S0 e.state + BitVec.ofNat 64 96 := by
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  have e8 : BitVec.ofNat 64 (slotN e.state + 8) = S0 e.state + BitVec.ofNat 64 104 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  have e16 : BitVec.ofNat 64 (slotN e.state + 16) = S0 e.state + BitVec.ofNat 64 112 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  interval_cases j
  · rw [if_neg (by omega), Nat.mul_zero, Nat.add_zero,
      u64At_read64 _ (memF e.base e.state) (fun _ => rfl), e0, rdF96]
  · rw [if_neg (by omega), Nat.mul_one, u64At_read64 _ (memF e.base e.state) (fun _ => rfl), e8, rdF104]
  · rw [if_pos rfl, show 8 * 2 = 16 from rfl, u64At_read64 _ (memF e.base e.state) (fun _ => rfl), e16, rdF112]

end

section
variable (he₁ : entry m₁ a) (he₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
  (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
  (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (V : Vals e₁ e₂)
include he₁ he₂ A₁ A₂ big₁ big₂ V

theorem slotN_same : slotN e₂.state = slotN e₁.state := by unfold slotN; rw [V.S0]

theorem mB_slot_same {p : BitVec 64} (h : Ssz.Layout.Within (slotN e₁.state) 24 p) : mB e₁ p = mB e₂ p := by
  obtain ⟨i, hi, rfl⟩ := within_addr' h
  have w1 := slotWord A₁ (i / 8) (by omega)
  have w2 := slotWord A₂ (i / 8) (by omega)
  have s2 := slotN_same he₁ he₂ A₁ A₂ big₁ big₂ V
  rw [s2] at w2
  have hf : formV e₂.state = formV e₁.state := by unfold formV; rw [V.szz]
  have hu : u64At (mB e₂) (slotN e₁.state + 8 * (i / 8)) = u64At (mB e₁) (slotN e₁.state + 8 * (i / 8)) := by
    rw [w1, w2, V.rV, hf]
  have e1 : slotN e₁.state + i = slotN e₁.state + 8 * (i / 8) + i % 8 := by omega
  rw [e1]
  exact byte_of_u64 hu.symm (by omega)

/-- A readable byte of the caller is the same in both call memories. -/
theorem mB_readable_same (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) {p : BitVec 64} (hp : readable m₁ a p) :
    mB e₁ p = mB e₂ p := by
  rw [mB_readable he₁ A₁ big₁ hp, mB_readable he₂ A₂ big₂ (readable_two he₁ he₂ ag hp)]
  exact ag p hp

end

end

end Ssz.ARM64.ssz_hash_tree_root
