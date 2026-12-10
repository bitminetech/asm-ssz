import SszProofs.ARM64.MerkleRecBridge
import SszProofs.ARM64.ssz_hash_tree_root.CallSetup

/-!
`ssz_hash_tree_root`: `HashTreeRootCall.Setup` at the first BL (`setup_b`) and the
slot (`slot_b`).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


section
variable {e : Env} {m : Bytes} {a : Args}

theorem hA_val (A : Adm e m a) : hA e.state = BitVec.ofNat 64 (a.scratch + 8) := by
  rw [hA, reg2 A, show ((0x008#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]

theorem zA_toNat (A : Adm e m a) : (zA e.base).toNat = e.base.toNat + 9648 := by
  have p := A.placed.1
  have tb : textBytes = 11728 := rfl
  rw [zA, BitVec.add_assoc, show BitVec.ofNat 64 2400 + 0x0000000000001c50#64 = BitVec.ofNat 64 9648 from rfl,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
include he A big

theorem ctxZero_b : ctxZero (mB e) (a.scratch + 96) = e.base.toNat + 9648 := by
  show u64At (mB e) (a.scratch + 96 + 40) = _
  rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, uB_scr he A big (k := 136) (by omega), rdS136,
    zA_toNat A]

theorem ctxSha_b : ctxSha (mB e) (a.scratch + 96) = a.scratch + 8 := by
  have hf := (scr_fit he).1
  have b := big_size he big
  show u64At (mB e) (a.scratch + 96 + 32) = _
  rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, uB_scr he A big (k := 128) (by omega), rdS128,
    hA_val A, toNat_ofNat_lt (by omega)]

theorem agree_b : AgreeOn (readable m a) m (mB e) := fun _ hp => mB_readable he A big hp

theorem ctx_b (hfo : a.type + (DD m a).fieldsOffset < 2 ^ 64) : CtxFor (mB e) (a.scratch + 96) a.type := by
  have hf := (scr_fit he).1
  have h8 := (scr_fit he).2.2
  have b := big_size he big
  have df := dfacts he
  have hD := descSame_of_agree he.1.1 ((agree_b he A big).mono fun p hp => Or.inl hp)
  have l : Linked e.base e.sha e.state.mem := A.linked
  have tb : textBytes = 11728 := rfl
  have pl := A.placed.1
  refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_, ?_⟩
  · show u64At (mB e) (a.scratch + 96) = _
    rw [uB_scr he A big (k := 96) (by omega), rdS96, nOff_val he A, reg0 A, ofNat_add64,
      toNat_ofNat_lt (by omega), hD.nodesOffset]
  · show u64At (mB e) (a.scratch + 96 + 8) = _
    rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, uB_scr he A big (k := 104) (by omega), rdS104,
      fOff_val he A, reg0 A, ofNat_add64, toNat_ofNat_lt hfo, hD.fieldsOffset]
  · rw [ctxSha_b he A big]
    refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_⟩
    · rw [uB_scr he A big (k := 8) (by omega), rdS8]; rfl
    · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega, uB_scr he A big (k := 16) (by omega), rdS16]; rfl
    · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega, uB_scr he A big (k := 24) (by omega), rdS24]; rfl
  · rw [ctxZero_b he A big]
    apply zero_table l.library (by rw [tb] at pl ⊢; omega)
    intro k hk
    apply mB_image he A big
    left
    unfold Ssz.Layout.Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 9648 + k < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by rw [tb] at pl; omega)]; rw [tb]; omega
  · left
    show u64At (mB e) (a.scratch + 96 + 16) = 0
    rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, uB_scr he A big (k := 112) (by omega), rdS112]; rfl

/-- The zero table lies in the text, apart from every writable byte. -/
theorem zero_apart {w n : Nat} (hw : w + n ≤ 2 ^ 64) (hn : 0 < n) (hW : ∀ p, Ssz.Layout.Within w n p → writable m a p) :
    Ssz.Layout.Apart (e.base.toNat + 9648) (65 * 32) w n := by
  have pl := A.placed.1
  have tb : textBytes = 11728 := rfl
  apply MerkleRec.apart_of_disjoint (by rw [tb] at pl; omega) hw (by omega) hn
  intro p h1 h2
  apply A.dataApart p (hW p h2)
  left; unfold Ssz.Layout.Within at h1 ⊢; rw [tb]; omega

theorem setup_b (hfo : a.type + (DD m a).fieldsOffset < 2 ^ 64) :
    HashTreeRootCall.Setup m (mB e) a (slotN e.state) := by
  have hf := (scr_fit he).1
  have b := big_size he big
  have r := room A
  have al := A.spAligned
  have sl := slotN_eq A
  have hsp := e.state.sp.isLt
  obtain ⟨_, _, ⟨_, hrf⟩, _⟩ := id he
  unfold Fits at hrf
  refine ⟨agree_b he A big, ctx_b he A big hfo, ctxSha_b he A big, ?_, ?_, ?_, ?_, ?_⟩
  · show Ssz.Layout.Apart (ctxZero (mB e) (a.scratch + 96)) (65 * 32) _ _
    rw [ctxZero_b he A big]
    exact zero_apart he A big hf (by omega) fun p hp => Or.inr hp
  · show Ssz.Layout.Apart (ctxZero (mB e) (a.scratch + 96)) (65 * 32) _ _
    rw [ctxZero_b he A big]
    exact zero_apart he A big hrf (by omega) fun p hp => Or.inl hp
  · rw [sl]; omega
  · unfold Fits; rw [sl]; omega
  · rw [sl]; unfold Ssz.Layout.Apart; have := scr_stack he A; omega

theorem form_val : (formV e.state).toNat =
    if (rootNode m a.type).sszSize ≠ 0 then formPlace else formTop := by
  have lt : (rootNode m a.type).sszSize < 2 ^ 64 := by
    rw [rootNode_eq he]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hz : ((0x000#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 0 := rfl
  rw [formV, szz_val he A, Ssz.ARM64.ssz_verify_merkle_proof.flags_z, hz]
  by_cases h0 : (rootNode m a.type).sszSize = 0
  · have d : decide (BitVec.ofNat 64 (rootNode m a.type).sszSize = BitVec.ofNat 64 0) = true := by
      rw [h0]; decide
    rw [d, if_neg (not_not.mpr h0)]; rfl
  · have d : decide (BitVec.ofNat 64 (rootNode m a.type).sszSize = BitVec.ofNat 64 0) = false := by
      apply decide_eq_false
      intro h
      apply h0
      have := congrArg BitVec.toNat h
      rwa [toNat_ofNat_lt lt, BitVec.toNat_ofNat] at this
    rw [d, if_pos h0]; rfl

theorem slot_b : slotAt (mB e) (slotN e.state) = Ssz.Reference.topSlotRef m a.type a.value := by
  have r := room A
  have fv := (fit A).2.1
  have e0 : BitVec.ofNat 64 (slotN e.state) = S0 e.state + BitVec.ofNat 64 96 := by
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  have e8 : BitVec.ofNat 64 (slotN e.state + 8) = S0 e.state + BitVec.ofNat 64 104 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  have e16 : BitVec.ofNat 64 (slotN e.state + 16) = S0 e.state + BitVec.ofNat 64 112 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  unfold slotAt Ssz.Reference.topSlotRef Ssz.Layout.slotP Ssz.Layout.slotB Ssz.Layout.slotForm
  rw [u64At_read64 _ (memF e.base e.state) (fun _ => rfl), u64At_read64 _ (memF e.base e.state) (fun _ => rfl),
    u64At_read64 _ (memF e.base e.state) (fun _ => rfl), e0, e8, e16, rdF96, rdF104, rdF112, reg1 A,
    toNat_ofNat_lt fv]
  congr 1
  exact form_val he A big

end

end Ssz.ARM64.ssz_hash_tree_root
