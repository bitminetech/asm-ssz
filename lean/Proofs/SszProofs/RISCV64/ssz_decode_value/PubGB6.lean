import SszProofs.RISCV64.ssz_decode_value.PubGB3
import SszProofs.RISCV64.ssz_decode_value.PubGB4
import SszProofs.RISCV64.ssz_decode_value.PubGB2

/-! Group B for two calls (public trace): the loop pieces of the `BitList` path as runs of two calls with the same
accesses. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

theorem scanZ_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)  (j : Nat) (hPS₁ : (sB C₁).pos + scope C₁.m C₁.a ≤ endAddr C₁.m C₁.a) (hjS₁ : j < scope C₁.m C₁.a) (hb₁ : (C₁.m (ofN ((sB C₁).pos + j))).toNat = 0) (hPS₂ : (sB C₂).pos + scope C₂.m C₂.a ≤ endAddr C₂.m C₂.a) (hjS₂ : j < scope C₂.m C₂.a) (hb₂ : (C₂.m (ofN ((sB C₂).pos + j))).toNat = 0) :
    RunPair C₁ C₂ 0x137c (bY C₁ j) (bY C₂ j) (MA C₁) (MA C₂) 0x137c
      (bY C₁ (j + 1)) (bY C₂ (j + 1)) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := scanZ_acc g₁ hPS₁ j hjS₁ hb₁
  obtain ⟨-, hc₂, -, run₂⟩ := scanZ_acc g₂ hPS₂ j hjS₂ hb₂
  have hA : scanZ_acc_A (C := C₂) (j := j) = scanZ_acc_A (C := C₁) (j := j) := by
    unfold scanZ_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem scanNZ_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)  (j : Nat) (hPS₁ : (sB C₁).pos + scope C₁.m C₁.a ≤ endAddr C₁.m C₁.a) (hjS₁ : j < scope C₁.m C₁.a) (hb₁ : ¬(C₁.m (ofN ((sB C₁).pos + j))).toNat = 0) (hPS₂ : (sB C₂).pos + scope C₂.m C₂.a ≤ endAddr C₂.m C₂.a) (hjS₂ : j < scope C₂.m C₂.a) (hb₂ : ¬(C₂.m (ofN ((sB C₂).pos + j))).toNat = 0) :
    RunPair C₁ C₂ 0x137c (bY C₁ j) (bY C₂ j) (MA C₁) (MA C₂) 0x18fe
      (viewErr C₁ 14) (viewErr C₂ 14) (Frm C₁) (Frm C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := scanNZ_acc g₁ hPS₁ j hjS₁ hb₁
  obtain ⟨-, hc₂, -, run₂⟩ := scanNZ_acc g₂ hPS₂ j hjS₂ hb₂
  have hA : scanNZ_acc_A (C := C₂) (j := j) = scanNZ_acc_A (C := C₁) (j := j) := by
    unfold scanNZ_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem scanEnd_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hPS₁ : (sB C₁).pos + scope C₁.m C₁.a ≤ endAddr C₁.m C₁.a) (hPS₂ : (sB C₂).pos + scope C₂.m C₂.a ≤ endAddr C₂.m C₂.a) :
    RunPair C₁ C₂ 0x137c (bY C₁ (scope C₁.m C₁.a)) (bY C₂ (scope C₂.m C₂.a)) (MA C₁) (MA C₂) 0x18fe
      (viewErr C₁ 13) (viewErr C₂ 13) (Frm C₁) (Frm C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := scanEnd_acc g₁ hPS₁
  obtain ⟨-, hc₂, -, run₂⟩ := scanEnd_acc g₂ hPS₂
  have hA : scanEnd_acc_A (C := C₂) = scanEnd_acc_A (C := C₁) := by
    unfold scanEnd_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem logStep_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)  (i : Nat) (hl₁ : (lastB C₁).toNat ≠ 0) (hid₁ : i < dB C₁) (hl₂ : (lastB C₂).toNat ≠ 0) (hid₂ : i < dB C₂) :
    RunPair C₁ C₂ 0x138e (bZ C₁ i) (bZ C₂ i) (MA C₁) (MA C₂) 0x138e
      (bZ C₁ (i + 1)) (bZ C₂ (i + 1)) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := logStep_acc g₁ hl₁ i hid₁
  obtain ⟨-, hc₂, -, run₂⟩ := logStep_acc g₂ hl₂ i hid₂
  have hA : logStep_acc_A (C := C₂) = logStep_acc_A (C := C₁) := by
    unfold logStep_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem logEnd_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hl₁ : (lastB C₁).toNat ≠ 0) (hl₂ : (lastB C₂).toNat ≠ 0) :
    RunPair C₁ C₂ 0x138e (bZ C₁ (dB C₁)) (bZ C₂ (dB C₂)) (MA C₁) (MA C₂) 0x139a
      (bZE C₁) (bZE C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := logEnd_acc g₁ hl₁
  obtain ⟨-, hc₂, -, run₂⟩ := logEnd_acc g₂ hl₂
  have hA : logEnd_acc_A (C := C₂) = logEnd_acc_A (C := C₁) := by
    unfold logEnd_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

end

end Ssz.RISCV64.ssz_decode_value.Pub
