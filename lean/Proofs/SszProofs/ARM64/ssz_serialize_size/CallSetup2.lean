import SszProofs.ARM64.ssz_serialize_size.CallSetup

/-!
`ssz_serialize_size` and `ssz_serialize`: the call memory at the first BL meets
`EncodeTop.StackSetup` (`stack_setup`) for an output buffer `[out, out + outN)` of the
caller's writable bytes, with the slot at SP + 96 and the cursor at SP + 128 holding 0
(`cur_b`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

theorem hA_val (A : Adm o0 t v sc x3 R W e m) : hA e.state = BitVec.ofNat 64 (sc + 8) := by
  rw [hA, reg2 A, show ((0x008#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]

theorem zA_toNat (A : Adm o0 t v sc x3 R W e m) : (zA e.base).toNat = e.base.toNat + 8336 := by
  have p := A.placed.1
  have tb : textBytes = 10416 := rfl
  rw [zA, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fo_lt (L : L2In m t v sc R W) : t + (descriptorAt m t).fieldsOffset < 2 ^ 64 := by
  have := (dfacts L).2.2.2.2; have := L.dend; omega

variable (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) (big : ¬scratchSize m sc < (rootNode m t).scratch)
include L A big

theorem ctxZero_b : ctxZero (mB e) (sc + 96) = e.base.toNat + 8336 := by
  show u64At (mB e) (sc + 96 + 40) = _
  rw [show sc + 96 + 40 = sc + 136 by omega, uB_scr L A big (k := 136) (by omega), rdS136, zA_toNat A]

theorem ctxSha_b : ctxSha (mB e) (sc + 96) = sc + 8 := by
  have hf := (scr_fit L).1
  have b := big_size L big
  show u64At (mB e) (sc + 96 + 32) = _
  rw [show sc + 96 + 32 = sc + 128 by omega, uB_scr L A big (k := 128) (by omega), rdS128,
    hA_val A, toNat_ofNat_lt (by omega)]

theorem ctxWrite_b : ctxWrite (mB e) (sc + 96) = 0 := by
  show u64At (mB e) (sc + 96 + 16) = 0
  rw [show sc + 96 + 16 = sc + 112 by omega, uB_scr L A big (k := 112) (by omega), rdS112]; rfl

theorem ctx_b : CtxFor (mB e) (sc + 96) t := by
  have hf := (scr_fit L).1
  have h8 := (scr_fit L).2.2
  have b := big_size L big
  have df := dfacts L
  have hfo := fo_lt L
  have hD := descSame_of_agree L.tv.1 (fun p hp => mB_desc L A big hp)
  have l : Linked e.base e.sha e.state.mem := A.linked
  have tb : textBytes = 10416 := rfl
  have pl := A.placed.1
  refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_, ?_⟩
  · show u64At (mB e) (sc + 96) = _
    rw [uB_scr L A big (k := 96) (by omega), rdS96, nOff_val L A, reg0 A, ofNat_add64,
      toNat_ofNat_lt (by omega), hD.nodesOffset]
  · show u64At (mB e) (sc + 96 + 8) = _
    rw [show sc + 96 + 8 = sc + 104 by omega, uB_scr L A big (k := 104) (by omega), rdS104,
      fOff_val L A, reg0 A, ofNat_add64, toNat_ofNat_lt hfo, hD.fieldsOffset]
  · rw [ctxSha_b L A big]
    refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_⟩
    · rw [uB_scr L A big (k := 8) (by omega), rdS8]; rfl
    · rw [show sc + 8 + 8 = sc + 16 by omega, uB_scr L A big (k := 16) (by omega), rdS16]; rfl
    · rw [show sc + 8 + 16 = sc + 24 by omega, uB_scr L A big (k := 24) (by omega), rdS24]; rfl
  · rw [ctxZero_b L A big]
    apply Ssz.ARM64.ssz_hash_tree_root.zero_table l.library (by rw [tb] at pl ⊢; omega)
    intro k hk
    apply mB_image L A big
    left
    unfold Ssz.Layout.Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8336 + k < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by rw [tb] at pl; omega)]; rw [tb]; omega
  · left; exact ctxWrite_b L A big

/-- The zero table lies in the text, apart from every writable byte. -/
theorem zero_apart {w n : Nat} (hw : w + n ≤ 2 ^ 64) (hn : 0 < n) (hW : ∀ p, Ssz.Layout.Within w n p → W p) :
    Ssz.Layout.Apart (e.base.toNat + 8336) (65 * 32) w n := by
  have pl := A.placed.1
  have tb : textBytes = 10416 := rfl
  apply MerkleRec.apart_of_disjoint (by rw [tb] at pl; omega) hw (by omega) hn
  intro p h1 h2
  apply A.dataApart p (hW p h2)
  left; unfold Ssz.Layout.Within at h1 ⊢; rw [tb]; omega

theorem form_val : (formV e.state).toNat =
    if (rootNode m t).sszSize ≠ 0 then formPlace else formTop := by
  have lt : (rootNode m t).sszSize < 2 ^ 64 := by
    rw [rootNode_eq L]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hz : ((0x000#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 0 := rfl
  rw [formV, szz_val L A, Ssz.ARM64.ssz_verify_merkle_proof.flags_z, hz]
  by_cases h0 : (rootNode m t).sszSize = 0
  · have d : decide (BitVec.ofNat 64 (rootNode m t).sszSize = BitVec.ofNat 64 0) = true := by
      rw [h0]; decide
    rw [d, if_neg (not_not.mpr h0)]; rfl
  · have d : decide (BitVec.ofNat 64 (rootNode m t).sszSize = BitVec.ofNat 64 0) = false := by
      apply decide_eq_false
      intro h
      apply h0
      have := congrArg BitVec.toNat h
      rwa [toNat_ofNat_lt lt, BitVec.toNat_ofNat] at this
    rw [d, if_pos h0]; rfl

theorem slot_b : slotAt (mB e) (slotN e.state) = Ssz.Reference.topSlot (descriptorAt m t) v := by
  have r := room A
  have fv := (fit A).2.1
  have e0 : BitVec.ofNat 64 (slotN e.state) = S0 e.state + BitVec.ofNat 64 96 := by
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  have e8 : BitVec.ofNat 64 (slotN e.state + 8) = S0 e.state + BitVec.ofNat 64 104 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  have e16 : BitVec.ofNat 64 (slotN e.state + 16) = S0 e.state + BitVec.ofNat 64 112 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  rw [EncodeTop.topSlot_eq m t v (dfacts L).2.2.1]
  unfold slotAt Ssz.Proofs.Reference.MerkleLinks.topSlot Ssz.Layout.slotP Ssz.Layout.slotB Ssz.Layout.slotForm
  rw [u64At_read64 _ (memF e.base e.state) (fun _ => rfl), u64At_read64 _ (memF e.base e.state) (fun _ => rfl),
    u64At_read64 _ (memF e.base e.state) (fun _ => rfl), e0, e8, e16, rdF96, rdF104, rdF112, reg1 A,
    toNat_ofNat_lt fv]
  congr 1
  exact form_val L A big

theorem cur_b : HoldsU64 (mB e) (curN e.state) 0 := by
  refine ⟨by norm_num, ?_⟩
  have e0 : BitVec.ofNat 64 (curN e.state) = S0 e.state + BitVec.ofNat 64 128 := by
    unfold curN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  rw [u64At_read64 _ (memF e.base e.state) (fun _ => rfl), e0, rdF128]; rfl

/-- A byte of the frame is not a byte of the caller. -/
theorem frame_not {c n : Nat} (hc : c + n ≤ 144) {p : Address} (hp : Ssz.Layout.Within ((S0 e.state).toNat + c) n p) :
    ¬R p ∧ ¬W p ∧ ¬image e p := by
  have r := room A
  have hs : stack e p := by
    rw [stack_iff A]; rw [S0_toNat r.1] at hp; unfold Ssz.Layout.Within at hp; omega
  obtain ⟨n1, n2, n3⟩ := A.stackApart p hs
  exact ⟨n2, n3, n1⟩

theorem slot_eq : slotN e.state = (S0 e.state).toNat + 96 := by
  have r := room A; rw [slotN_eq A, S0_toNat r.1]; omega
theorem cur_eq : curN e.state = (S0 e.state).toNat + 128 := by
  have r := room A; rw [curN_eq A, S0_toNat r.1]; omega

/-- The call memory of the first BL meets `StackSetup` for an output buffer of writable bytes. -/
theorem stack_setup {out outN : Nat} (hoF : out + outN ≤ 2 ^ 64) (hon : 0 < outN)
    (hoW : ∀ p, Ssz.Layout.Within out outN p → W p) :
    EncodeTop.StackSetup m (mB e) t v sc out outN (slotN e.state) (curN e.state) := by
  have r := room A
  have al := A.spAligned
  have sl := slotN_eq A
  have cu := curN_eq A
  have hsp := e.state.sp.isLt
  have df := dfacts L
  have hf := (scr_fit L).1
  have b := big_size L big
  have sN := slot_eq L A big
  have cN := cur_eq L A big
  have S0N := S0_toNat r.1
  have czero := ctxZero_b L A big
  have fr : ∀ {c n : Nat}, c + n ≤ 144 → 0 < n → ∀ {w k : Nat}, w + k ≤ 2 ^ 64 → 0 < k →
      (∀ p, Ssz.Layout.Within w k p → R p ∨ W p ∨ image e p) →
      Ssz.Layout.Apart ((S0 e.state).toNat + c) n w k := by
    intro c n hc hn w k hw hk hR
    apply MerkleRec.apart_of_disjoint (by omega) hw hn hk
    intro p h1 h2
    obtain ⟨n1, n2, n3⟩ := frame_not L A big hc h1
    rcases hR p h2 with h | h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
  have dsz : 0 < (descriptorAt m t).size := by have := df.1; have := df.2.2.2.2; have := df.2.2.2.1; omega
  refine ⟨fun p hp => mB_desc L A big hp, fun p hp => mB_val L A big hp, ctx_b L A big, ctxSha_b L A big,
    slot_b L A big, by omega, by unfold Fits; omega, by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Ssz.Layout.Apart; omega
  · rw [cN]; exact fr (c := 128) (n := 16) (by omega) (by omega) (by omega) dsz
      (fun p hp => Or.inl (L.rD p hp))
  · rw [cN]; exact fr (c := 128) (n := 16) (by omega) (by omega) hf (by omega)
      (fun p hp => Or.inr (Or.inl (L.wS p hp)))
  · rw [cN, show sc + scrCtx = sc + 96 from rfl, czero]
    have pl := A.placed.1
    have tb : textBytes = 10416 := rfl
    exact fr (c := 128) (n := 16) (by omega) (by omega) (by rw [tb] at pl; omega) (by omega)
      (fun p hp => Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; rw [tb]; omega))))
  · intro p hp hw
    rw [cN] at hw
    exact (frame_not L A big (c := 128) (n := 16) (by omega) hw).1 (L.rV p hp)
  · rw [sN]; exact fr (c := 96) (n := 32) (by omega) (by omega) hoF hon (fun p hp => Or.inr (Or.inl (hoW p hp)))
  · rw [cN]; exact fr (c := 128) (n := 16) (by omega) (by omega) hoF hon (fun p hp => Or.inr (Or.inl (hoW p hp)))
  · rw [show sc + scrCtx = sc + 96 from rfl, czero]; exact zero_apart L A big hoF hon hoW

end

end Ssz.ARM64.ssz_serialize_size
