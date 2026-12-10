import SszProofs.RISCV64.ssz_decode_value.PubGB0
import SszProofs.RISCV64.ssz_decode_value.PubGB1
import SszProofs.RISCV64.ssz_decode_value.PubGB2

/-! Group B for two calls (public trace): the straight pieces of both paths as runs of two calls with
the same accesses. -/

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

theorem bHead_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hk₁ : (nd C₁).kind ≠ kindContainer) (hk₂ : (nd C₂).kind ≠ kindContainer) :
    RunPair C₁ C₂ 0x1668 (V30 C₁) (V30 C₂) (MA C₁) (MA C₂) 0x16a6
      (U2 C₁) (U2 C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := bHead_acc g₁ hk₁
  obtain ⟨-, hc₂, -, run₂⟩ := bHead_acc g₂ hk₂
  have hA : bHead_acc_A (C := C₂) = bHead_acc_A (C := C₁) := by
    unfold bHead_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blK_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hk₁ : (nd C₁).kind = kindByteList) (hk₂ : (nd C₂).kind = kindByteList) :
    RunPair C₁ C₂ 0x16a6 (U2 C₁) (U2 C₂) (MA C₁) (MA C₂) 0x16aa
      (U2 C₁) (U2 C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blK_acc g₁ hk₁
  obtain ⟨-, hc₂, -, run₂⟩ := blK_acc g₂ hk₂
  have hA : blK_acc_A (C := C₂) = blK_acc_A (C := C₁) := by
    unfold blK_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blLimit_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hL₁ : (nd C₁).length < scope C₁.m C₁.a) (hL₂ : (nd C₂).length < scope C₂.m C₂.a) :
    RunPair C₁ C₂ 0x16aa (U2 C₁) (U2 C₂) (MA C₁) (MA C₂) 0x1cbe
      (viewErr C₁ 17) (viewErr C₂ 17) (Frm C₁) (Frm C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blLimit_acc g₁ hL₁
  obtain ⟨-, hc₂, -, run₂⟩ := blLimit_acc g₂ hL₂
  have hA : blLimit_acc_A (C := C₂) = blLimit_acc_A (C := C₁) := by
    unfold blLimit_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blPre_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hL₁ : ¬(nd C₁).length < scope C₁.m C₁.a) (hL₂ : ¬(nd C₂).length < scope C₂.m C₂.a) :
    RunPair C₁ C₂ 0x16aa (U2 C₁) (U2 C₂) (MA C₁) (MA C₂) 0x16be
      (B6 C₁) (B6 C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blPre_acc g₁ hL₁
  obtain ⟨-, hc₂, -, run₂⟩ := blPre_acc g₂ hL₂
  have hA : blPre_acc_A (C := C₂) = blPre_acc_A (C := C₁) := by
    unfold blPre_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blTrunc_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (h2₁ : endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) (h2₂ : endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a) :
    RunPair C₁ C₂ 0x16be (B6 C₁) (B6 C₂) (MA C₁) (MA C₂) 0x1cbe
      (viewErr C₁ 5) (viewErr C₂ 5) (Frm C₁) (Frm C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blTrunc_acc g₁ h2₁
  obtain ⟨-, hc₂, -, run₂⟩ := blTrunc_acc g₂ h2₂
  have hA : blTrunc_acc_A (C := C₂) = blTrunc_acc_A (C := C₁) := by
    unfold blTrunc_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blMidA_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (h2₁ : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) (h2₂ : ¬endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a) :
    RunPair C₁ C₂ 0x16be (B6 C₁) (B6 C₂) (MA C₁) (MA C₂) 0x16d2
      (B7 C₁) (B7 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (blP C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (blP C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blMidA_acc g₁ h2₁
  obtain ⟨-, hc₂, -, run₂⟩ := blMidA_acc g₂ h2₂
  have hA : blMidA_acc_A (C := C₂) = blMidA_acc_A (C := C₁) := by
    unfold blMidA_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blMidM_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hw₁ : writes C₁.m C₁.a = false) (hw₂ : writes C₂.m C₂.a = false) :
    RunPair C₁ C₂ 0x16d2 (B7 C₁) (B7 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (blP C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (blP C₂) mem) 0x16e2
      (VB C₁) (VB C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bl1 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bl1 C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blMidM_acc g₁ hw₁
  obtain ⟨-, hc₂, -, run₂⟩ := blMidM_acc g₂ hw₂
  have hA : blMidM_acc_A (C := C₂) = blMidM_acc_A (C := C₁) := by
    unfold blMidM_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blMidW_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hw₁ : writes C₁.m C₁.a = true) (hal₁ : rA C₁ % 8 = 0) (hbc₁ : bA C₁ ≤ (sB C₁).next) (hc₁ : (sB C₁).next < 2 ^ 64) (hr₁ : rA C₁ + 16 ≤ 2 ^ 64) (hX₁ : ∀ i < 16, VR C₁ (ofN (rA C₁ + i))) (hw₂ : writes C₂.m C₂.a = true) (hal₂ : rA C₂ % 8 = 0) (hbc₂ : bA C₂ ≤ (sB C₂).next) (hc₂ : (sB C₂).next < 2 ^ 64) (hr₂ : rA C₂ + 16 ≤ 2 ^ 64) (hX₂ : ∀ i < 16, VR C₂ (ofN (rA C₂ + i))) :
    RunPair C₁ C₂ 0x16d2 (B7 C₁) (B7 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (blP C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (blP C₂) mem) 0x16e2
      (VB C₁) (VB C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bl1 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bl1 C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blMidW_acc g₁ hw₁ hal₁ hbc₁ hc₁ hr₁ hX₁
  obtain ⟨-, hc₂, -, run₂⟩ := blMidW_acc g₂ hw₂ hal₂ hbc₂ hc₂ hr₂ hX₂
  have hA : blMidW_acc_A (C := C₂) = blMidW_acc_A (C := C₁) := by
    unfold blMidW_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blTail_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hS₁ : scope C₁.m C₁.a < 2 ^ 57) (hws₁ : writes C₁.m C₁.a = true → ∀ x b, lastStore ((bl1 C₁).store ((sB C₁).next, bytesAt C₁.m (sB C₁).pos (scope C₁.m C₁.a))).writes x = some b → x < 2 ^ 64 ∧ ¬Within C₁.a.cursor 16 (ofN x)) (hS₂ : scope C₂.m C₂.a < 2 ^ 57) (hws₂ : writes C₂.m C₂.a = true → ∀ x b, lastStore ((bl1 C₂).store ((sB C₂).next, bytesAt C₂.m (sB C₂).pos (scope C₂.m C₂.a))).writes x = some b → x < 2 ^ 64 ∧ ¬Within C₂.a.cursor 16 (ofN x)) :
    RunPair C₁ C₂ 0x1704 (VB C₁) (VB C₂) (cpM C₁ (bl1 C₁) (sB C₁).next (sB C₁).pos (scope C₁.m C₁.a)) (cpM C₂ (bl1 C₂) (sB C₂).next (sB C₂).pos (scope C₂.m C₂.a)) 0x1c62
      (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (blF C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (blF C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blTail_acc g₁ hS₁ hws₁
  obtain ⟨-, hc₂, -, run₂⟩ := blTail_acc g₂ hS₂ hws₂
  have hA : blTail_acc_A (C := C₂) = blTail_acc_A (C := C₁) := by
    unfold blTail_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsHead_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hk₁ : (nd C₁).kind = kindBitList) (hk₂ : (nd C₂).kind = kindBitList) :
    RunPair C₁ C₂ 0x16a6 (U2 C₁) (U2 C₂) (MA C₁) (MA C₂) 0x1726
      (bX0 C₁) (bX0 C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsHead_acc g₁ hk₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsHead_acc g₂ hk₂
  have hA : blsHead_acc_A (C := C₂) = blsHead_acc_A (C := C₁) := by
    unfold blsHead_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsTrunc_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (h2₁ : endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) (h2₂ : endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a) :
    RunPair C₁ C₂ 0x1726 (bX0 C₁) (bX0 C₂) (MA C₁) (MA C₂) 0x1cbe
      (viewErr C₁ 5) (viewErr C₂ 5) (Frm C₁) (Frm C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsTrunc_acc g₁ h2₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsTrunc_acc g₂ h2₂
  have hA : blsTrunc_acc_A (C := C₂) = blsTrunc_acc_A (C := C₁) := by
    unfold blsTrunc_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsNT_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (h2₁ : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) (h2₂ : ¬endAddr C₂.m C₂.a < (sB C₂).pos + scope C₂.m C₂.a) :
    RunPair C₁ C₂ 0x1726 (bX0 C₁) (bX0 C₂) (MA C₁) (MA C₂) 0x172e
      (bX1 C₁) (bX1 C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsNT_acc g₁ h2₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsNT_acc g₂ h2₂
  have hA : blsNT_acc_A (C := C₂) = blsNT_acc_A (C := C₁) := by
    unfold blsNT_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsEmpty_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (h0₁ : scope C₁.m C₁.a = 0) (h0₂ : scope C₂.m C₂.a = 0) :
    RunPair C₁ C₂ 0x172e (bX1 C₁) (bX1 C₂) (MA C₁) (MA C₂) 0x1cbe
      (viewErr C₁ 12) (viewErr C₂ 12) (Frm C₁) (Frm C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsEmpty_acc g₁ h0₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsEmpty_acc g₂ h0₂
  have hA : blsEmpty_acc_A (C := C₂) = blsEmpty_acc_A (C := C₁) := by
    unfold blsEmpty_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsLast_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (h30₁ : Is30 C₁) (hPS₁ : (sB C₁).pos + scope C₁.m C₁.a ≤ endAddr C₁.m C₁.a) (h0₁ : scope C₁.m C₁.a ≠ 0) (h30₂ : Is30 C₂) (hPS₂ : (sB C₂).pos + scope C₂.m C₂.a ≤ endAddr C₂.m C₂.a) (h0₂ : scope C₂.m C₂.a ≠ 0) :
    RunPair C₁ C₂ 0x172e (bX1 C₁) (bX1 C₂) (MA C₁) (MA C₂) 0x1736
      (bX2 C₁) (bX2 C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsLast_acc g₁ h30₁ hPS₁ h0₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsLast_acc g₂ h30₂ hPS₂ h0₂
  have hA : blsLast_acc_A (C := C₂) = blsLast_acc_A (C := C₁) := by
    unfold blsLast_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsZ_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hl₁ : (lastB C₁).toNat = 0) (hl₂ : (lastB C₂).toNat = 0) :
    RunPair C₁ C₂ 0x1736 (bX2 C₁) (bX2 C₂) (MA C₁) (MA C₂) 0x173c
      (bY C₁ 0) (bY C₂ 0) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsZ_acc g₁ hl₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsZ_acc g₂ hl₂
  have hA : blsZ_acc_A (C := C₂) = blsZ_acc_A (C := C₁) := by
    unfold blsZ_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsNZ_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hl₁ : (lastB C₁).toNat ≠ 0) (hl₂ : (lastB C₂).toNat ≠ 0) :
    RunPair C₁ C₂ 0x1736 (bX2 C₁) (bX2 C₂) (MA C₁) (MA C₂) 0x174e
      (bZ C₁ 0) (bZ C₂ 0) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsNZ_acc g₁ hl₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsNZ_acc g₂ hl₂
  have hA : blsNZ_acc_A (C := C₂) = blsNZ_acc_A (C := C₁) := by
    unfold blsNZ_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsBits_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (h0₁ : scope C₁.m C₁.a ≠ 0) (hS₁ : scope C₁.m C₁.a < 2 ^ 57) (h0₂ : scope C₂.m C₂.a ≠ 0) (hS₂ : scope C₂.m C₂.a < 2 ^ 57) :
    RunPair C₁ C₂ 0x175a (bZE C₁) (bZE C₂) (MA C₁) (MA C₂) 0x1768
      (bW8 C₁) (bW8 C₂) (MA C₁) (MA C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsBits_acc g₁ h0₁ hS₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsBits_acc g₂ h0₂ hS₂
  have hA : blsBits_acc_A (C := C₂) = blsBits_acc_A (C := C₁) := by
    unfold blsBits_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsLimit_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hS₁ : scope C₁.m C₁.a < 2 ^ 57) (hL₁ : (nd C₁).length < bitsB C₁) (hS₂ : scope C₂.m C₂.a < 2 ^ 57) (hL₂ : (nd C₂).length < bitsB C₂) :
    RunPair C₁ C₂ 0x1768 (bW8 C₁) (bW8 C₂) (MA C₁) (MA C₂) 0x1cbe
      (viewErr C₁ 17) (viewErr C₂ 17) (Frm C₁) (Frm C₂) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsLimit_acc g₁ hS₁ hL₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsLimit_acc g₂ hS₂ hL₂
  have hA : blsLimit_acc_A (C := C₂) = blsLimit_acc_A (C := C₁) := by
    unfold blsLimit_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsMidA_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hS₁ : scope C₁.m C₁.a < 2 ^ 57) (hL₁ : ¬(nd C₁).length < bitsB C₁) (hS₂ : scope C₂.m C₂.a < 2 ^ 57) (hL₂ : ¬(nd C₂).length < bitsB C₂) :
    RunPair C₁ C₂ 0x1768 (bW8 C₁) (bW8 C₂) (MA C₁) (MA C₂) 0x1780
      (bV1 C₁) (bV1 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsP C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsP C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsMidA_acc g₁ hS₁ hL₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsMidA_acc g₂ hS₂ hL₂
  have hA : blsMidA_acc_A (C := C₂) = blsMidA_acc_A (C := C₁) := by
    unfold blsMidA_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsMidM_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hw₁ : writes C₁.m C₁.a = false) (hw₂ : writes C₂.m C₂.a = false) :
    RunPair C₁ C₂ 0x1780 (bV1 C₁) (bV1 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsP C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsP C₂) mem) 0x1790
      (VB2 C₁) (VB2 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bs1 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bs1 C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsMidM_acc g₁ hw₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsMidM_acc g₂ hw₂
  have hA : blsMidM_acc_A (C := C₂) = blsMidM_acc_A (C := C₁) := by
    unfold blsMidM_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsMidW_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hS₁ : scope C₁.m C₁.a < 2 ^ 57) (hw₁ : writes C₁.m C₁.a = true) (hal₁ : rA C₁ % 8 = 0) (hbc₁ : bA C₁ ≤ (sB C₁).next) (hc₁ : (sB C₁).next < 2 ^ 64) (hr₁ : rA C₁ + 16 ≤ 2 ^ 64) (hX₁ : ∀ i < 16, VR C₁ (ofN (rA C₁ + i))) (hS₂ : scope C₂.m C₂.a < 2 ^ 57) (hw₂ : writes C₂.m C₂.a = true) (hal₂ : rA C₂ % 8 = 0) (hbc₂ : bA C₂ ≤ (sB C₂).next) (hc₂ : (sB C₂).next < 2 ^ 64) (hr₂ : rA C₂ + 16 ≤ 2 ^ 64) (hX₂ : ∀ i < 16, VR C₂ (ofN (rA C₂ + i))) :
    RunPair C₁ C₂ 0x1780 (bV1 C₁) (bV1 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsP C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsP C₂) mem) 0x1790
      (VB2 C₁) (VB2 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bs1 C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bs1 C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsMidW_acc g₁ hS₁ hw₁ hal₁ hbc₁ hc₁ hr₁ hX₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsMidW_acc g₂ hS₂ hw₂ hal₂ hbc₂ hc₂ hr₂ hX₂
  have hA : blsMidW_acc_A (C := C₂) = blsMidW_acc_A (C := C₁) := by
    unfold blsMidW_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsD0_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hd₁ : dB C₁ = 0) (hd₂ : dB C₂ = 0) :
    RunPair C₁ C₂ 0x17b2 (VB2 C₁) (VB2 C₂) (cpM C₁ (bs1 C₁) (sB C₁).next (sB C₁).pos (dataB C₁)) (cpM C₂ (bs1 C₂) (sB C₂).next (sB C₂).pos (dataB C₂)) 0x17d8
      (VB2 C₁) (VB2 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsT C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsT C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsD0_acc g₁ hd₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsD0_acc g₂ hd₂
  have hA : blsD0_acc_A (C := C₂) = blsD0_acc_A (C := C₁) := by
    unfold blsD0_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsClrA_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hd₁ : dB C₁ ≠ 0) (hd₂ : dB C₂ ≠ 0) :
    RunPair C₁ C₂ 0x17b2 (VB2 C₁) (VB2 C₂) (cpM C₁ (bs1 C₁) (sB C₁).next (sB C₁).pos (dataB C₁)) (cpM C₂ (bs1 C₂) (sB C₂).next (sB C₂).pos (dataB C₂)) 0x17ba
      (Function.update (VB2 C₁) 16 (some (ofN (ctxWrite C₁.m C₁.a.ctx)))) (Function.update (VB2 C₂) 16 (some (ofN (ctxWrite C₂.m C₂.a.ctx)))) (cpM C₁ (bs1 C₁) (sB C₁).next (sB C₁).pos (dataB C₁)) (cpM C₂ (bs1 C₂) (sB C₂).next (sB C₂).pos (dataB C₂)) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsClrA_acc g₁ hd₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsClrA_acc g₂ hd₂
  have hA : blsClrA_acc_A (C := C₂) = blsClrA_acc_A (C := C₁) := by
    unfold blsClrA_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsClrM_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hd₁ : dB C₁ ≠ 0) (hw₁ : writes C₁.m C₁.a = false) (hd₂ : dB C₂ ≠ 0) (hw₂ : writes C₂.m C₂.a = false) :
    RunPair C₁ C₂ 0x17ba (Function.update (VB2 C₁) 16 (some (ofN (ctxWrite C₁.m C₁.a.ctx)))) (Function.update (VB2 C₂) 16 (some (ofN (ctxWrite C₂.m C₂.a.ctx)))) (cpM C₁ (bs1 C₁) (sB C₁).next (sB C₁).pos (dataB C₁)) (cpM C₂ (bs1 C₂) (sB C₂).next (sB C₂).pos (dataB C₂)) 0x17d8
      (VB2 C₁) (VB2 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsT C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsT C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsClrM_acc g₁ hd₁ hw₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsClrM_acc g₂ hd₂ hw₂
  have hA : blsClrM_acc_A (C := C₂) = blsClrM_acc_A (C := C₁) := by
    unfold blsClrM_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsClrW_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (h0 : scope C₁.m C₁.a ≠ 0) (h2 : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a)  (hd₁ : dB C₁ ≠ 0) (hw₁ : writes C₁.m C₁.a = true) (hc₁ : (sB C₁).next + dataB C₁ < 2 ^ 64) (hX₁ : VR C₁ (ofN ((sB C₁).next + dataB C₁ - 1))) (hd₂ : dB C₂ ≠ 0) (hw₂ : writes C₂.m C₂.a = true) (hc₂ : (sB C₂).next + dataB C₂ < 2 ^ 64) (hX₂ : VR C₂ (ofN ((sB C₂).next + dataB C₂ - 1))) :
    RunPair C₁ C₂ 0x17ba (Function.update (VB2 C₁) 16 (some (ofN (ctxWrite C₁.m C₁.a.ctx)))) (Function.update (VB2 C₂) 16 (some (ofN (ctxWrite C₂.m C₂.a.ctx)))) (cpM C₁ (bs1 C₁) (sB C₁).next (sB C₁).pos (dataB C₁)) (cpM C₂ (bs1 C₂) (sB C₂).next (sB C₂).pos (dataB C₂)) 0x17d8
      (VB2 C₁) (VB2 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsT C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsT C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsClrW_acc g₁ hd₁ hw₁ hc₁ hX₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsClrW_acc g₂ hd₂ hw₂ hc₂ hX₂
  have hA : blsClrW_acc_A (C := C₂) = blsClrW_acc_A (C := C₁) := by
    unfold blsClrW_acc_A
    agr g₁ h; rw [gbData g₁ h h0 h2]
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

theorem blsTail_pair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)   (hS₁ : dataB C₁ < 2 ^ 57) (hws₁ : writes C₁.m C₁.a = true → ∀ x b, lastStore (bsT C₁).writes x = some b → x < 2 ^ 64 ∧ ¬Within C₁.a.cursor 16 (ofN x)) (hS₂ : dataB C₂ < 2 ^ 57) (hws₂ : writes C₂.m C₂.a = true → ∀ x b, lastStore (bsT C₂).writes x = some b → x < 2 ^ 64 ∧ ¬Within C₂.a.cursor 16 (ofN x)) :
    RunPair C₁ C₂ 0x17d8 (VB2 C₁) (VB2 C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsT C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsT C₂) mem) 0x1c62
      (viewOk C₁) (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (bsF C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (bsF C₂) mem) := by
  obtain ⟨-, hc₁, -, run₁⟩ := blsTail_acc g₁ hS₁ hws₁
  obtain ⟨-, hc₂, -, run₂⟩ := blsTail_acc g₂ hS₂ hws₂
  have hA : blsTail_acc_A (C := C₂) = blsTail_acc_A (C := C₁) := by
    unfold blsTail_acc_A
    agr g₁ h
  rw [hA] at run₂
  exact RunPair.ofRun hc₁ hc₂ run₁ run₂

end

end Ssz.RISCV64.ssz_decode_value.Pub
