import SszProofs.ARM64.ssz_deserialize.TopSet

/-!
`ssz_deserialize`: the call memories at the two BLs as contract bytes (`mP`, `mV`),
their `TopSetup` (`ts_P`, `ts_V`), the shared `Ctx` fields of any call memory (`ctx_mc`),
and the callee's stack grant at a top call (`bc_top`: at most 4224 bytes).
-/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Reference Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup deSlot top_nums)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev mP (e : Env) : Bytes := fun p => (memP e.base e.state).read8 p
abbrev mV (e : Env) : Bytes := fun p => (memV e.base e.state).read8 p

section
variable {e : Env} {m : Bytes} {a : Args}

theorem rootNode_rec (he : entry m a) :
    nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root = rootNode m a.type := by
  unfold rootNode
  rw [Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (dfacts he).2.2.1]; rfl

/-- The stack grant of the callee at a top call: at most 22 frames. -/
theorem bc_top {mc : Bytes} {sl c start count v nx decoderRoom : Nat}
    (hs : TopSetup m mc a.type (a.scratch + 96) sl c start count v nx)
    (entC : DecodeValue.entry mc (Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs m a.type (a.scratch + 96) sl c decoderRoom)) :
    Ssz.ARM64.ssz_decode_value.levelStack mc
      (Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs m a.type (a.scratch + 96) sl c decoderRoom) ≤ 4224 := by
  obtain ⟨hS, hi, hr, _, _, _, _⟩ := top_nums (room := decoderRoom) hs
  have hl := (Ssz.Proofs.Reference.CallSite.EncodeLevels.dec_levels entC).2
  have hj : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hs.valid.2.2.2.2.2.2.2.1
  have hx : Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
      (DecodeValue.D mc (Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs m a.type (a.scratch + 96) sl c decoderRoom))
      (DecodeValue.nodeIndex mc (Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs m a.type (a.scratch + 96) sl c decoderRoom))
      (DecodeValue.slotRef mc (Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs m a.type (a.scratch + 96) sl c decoderRoom)) = 0 := by
    unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
    rw [hi, hr]
    rw [if_neg]
    rintro ⟨hf, hz, _⟩
    have hz' : (nodeRec (descriptorAt mc a.type) (descriptorAt m a.type).root).sszSize = 0 := hz
    rw [nodeRec_same hS hj] at hz'
    unfold deSlot at hf
    by_cases h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0
    · exact h0 hz'
    · rw [if_neg h0] at hf; exact absurd hf (by change formTop ≠ formPlace; decide)
  unfold Ssz.ARM64.ssz_decode_value.levelStack
  rw [hx]
  have h := Ssz.Proofs.Reference.CallSite.DecodeBounds.top_stack .arm64 hl
  have h1 : Ssz.Proofs.Reference.CallSite.DecodeBounds.l2Frame .arm64 = 160 := rfl
  have h2 : L2.deserializeStack .arm64 = 4384 := rfl
  rw [h1, h2] at h
  exact Nat.le_sub_of_add_le' h |>.trans (by omega)

variable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
include he A big

/-- The `Ctx` fields and the descriptor size in a call memory that agrees off the stack. -/
theorem ctx_mc {mc : Bytes} (hag : ∀ p, ¬stack e p → mc p = mF e p) :
    ctxSha mc (a.scratch + 96) = a.scratch + 8 ∧ ctxZero mc (a.scratch + 96) = e.base.toNat + 9648 ∧
      ctxWrite mc (a.scratch + 96) = 0 ∧ (descriptorAt mc a.type).size = (descriptorAt m a.type).size := by
  have hf := (scr_fit he).1
  have b := big_size he big
  have scrNS : ∀ p, Ssz.Layout.Within a.scratch (scratchSize m a.scratch) p → ¬stack e p :=
    fun p hp => notStack A (Or.inr (Or.inr hp))
  have ctxS : SameBytes (mF e) mc (a.scratch + 96) 64 :=
    sameBytes_of_agree (fun p hp => hag p (scrNS p (by unfold Ssz.Layout.Within at hp ⊢; omega))) (by omega)
  obtain ⟨_, _, eW, _, eSha, eZero⟩ := ctx_fields_frame ctxS
  have aD : AgreeOn (descriptorBytes m a.type) m mc := fun p hp => by
    rw [hag p (notStack A (Or.inl (Or.inl hp))), mF_readable he A big (Or.inl hp)]
  refine ⟨by rw [eSha, ctxSha_F he A big], by rw [eZero, ctxZero_F he A big], ?_,
    (descSame_of_agree he.1 aD).size⟩
  rw [eW]
  show u64At (mF e) (a.scratch + 96 + 16) = 0
  rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, uF_scr he A big (k := 112) (by omega), rdS112]; rfl

theorem ofNat_slot : BitVec.ofNat 64 (slotN e.state) = S0 e.state + BitVec.ofNat 64 96 := by
  unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofNat_slot_add (k : Nat) : BitVec.ofNat 64 (slotN e.state + k) = S0 e.state + BitVec.ofNat 64 (96 + k) := by
  rw [← ofNat_add64, ofNat_slot he A big, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ofNat_cur : BitVec.ofNat 64 (curN e.state) = S0 e.state + BitVec.ofNat 64 128 := by
  unfold curN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofNat_cur_add (k : Nat) : BitVec.ofNat 64 (curN e.state + k) = S0 e.state + BitVec.ofNat 64 (128 + k) := by
  rw [← ofNat_add64, ofNat_cur he A big, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The frame words lie on the stack. -/
theorem frame_stack {p : BitVec 64} (hs : ¬stack e p) :
    ∀ j, 96 ≤ j → j + 8 ≤ 144 → ¬Within (S0 e.state + BitVec.ofNat 64 j) 8 p :=
  fun j _ h2 hw => hs (frame_within A (c := j) (k := 8) (by omega) hw)

theorem ts_P (hcE : byteListCount m a.serialized = 0 ∨
      Ssz.Layout.Apart (curN e.state) 16 (startN m a) (byteListCount m a.serialized))
    (hfix : (rootNode m a.type).sszSize ≠ 0) :
    TopSetup m (mP e) a.type (a.scratch + 96) (slotN e.state) (curN e.state) (startN m a)
      (byteListCount m a.serialized) 0 (0 + (rootNode m a.type).memSize) := by
  have bl := bl_facts he
  have hs : startN m a = a.serialized + byteListOffset m a.serialized := rfl
  have rr := rootNode_rec he
  have ms : (rootNode m a.type).memSize < 2 ^ 64 := by
    rw [rootNode_eq he]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have uP : ∀ N, u64At (mP e) N = ((memP e.base e.state).read64 (BitVec.ofNat 64 N)).toNat :=
    u64At_read64 _ (memP e.base e.state) (fun _ => rfl)
  apply ts_gen he A big
  · intro p hs
    show (memP e.base e.state).read8 p = (memF e.base e.state).read8 p
    exact rdP_byte _ _ (frame_stack he A big hs)
  · obtain ⟨d1, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot_fixed (descriptorAt m a.type) 0 (startN m a)
      (by rw [rr]; exact hfix)
    rw [d1]
    unfold slotAt slotP Ssz.Layout.slotB slotForm
    rw [uP, uP, uP, ofNat_slot he A big, ofNat_slot_add he A big, ofNat_slot_add he A big]
    simp only [Nat.reduceAdd]
    rw [rdP _ _ 96 (by omega), rdF96, rdP _ _ 104 (by omega), rdF104, rdP112]
    rfl
  · unfold slotScope
    rw [uP, ofNat_slot_add he A big]
    simp only [Nat.reduceAdd]
    rw [rdP _ _ 120 (by omega), rdF120, cnt_val he A,
      toNat_ofNat_lt (by omega)]
  · refine ⟨by omega, ?_⟩
    rw [uP, ofNat_cur he A big, rdP _ _ 128 (by omega), rdF128, stA_val he A, toNat_ofNat_lt (by omega)]
  · refine ⟨by omega, ?_⟩
    rw [uP, ofNat_cur_add he A big]
    simp only [Nat.reduceAdd]
    rw [rdP136, show msW e.state = BitVec.ofNat 64 (rootNode m a.type).memSize from memSize_val he A, show z0 = 0#64 from rfl, BitVec.zero_add,
      toNat_ofNat_lt ms, Nat.zero_add]
  · intro _; rw [rr]
  · exact hcE

theorem ts_V (hcE : byteListCount m a.serialized = 0 ∨
      Ssz.Layout.Apart (curN e.state) 16 (startN m a) (byteListCount m a.serialized))
    (hvar : (rootNode m a.type).sszSize = 0) :
    TopSetup m (mV e) a.type (a.scratch + 96) (slotN e.state) (curN e.state) (startN m a)
      (byteListCount m a.serialized) 0 (u64At (mV e) (curN e.state + 8)) := by
  have bl := bl_facts he
  have hs : startN m a = a.serialized + byteListOffset m a.serialized := rfl
  have rr := rootNode_rec he
  have uV : ∀ N, u64At (mV e) N = ((memV e.base e.state).read64 (BitVec.ofNat 64 N)).toNat :=
    u64At_read64 _ (memV e.base e.state) (fun _ => rfl)
  apply ts_gen he A big
  · intro p hs
    show (memV e.base e.state).read8 p = (memF e.base e.state).read8 p
    exact rdV_byte _ _ (frame_stack he A big hs)
  · obtain ⟨d1, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot_var (descriptorAt m a.type) 0 (startN m a)
      (by rw [rr]; exact hvar)
    rw [d1]
    unfold slotAt slotP Ssz.Layout.slotB slotForm
    rw [uV, uV, uV, ofNat_slot he A big, ofNat_slot_add he A big, ofNat_slot_add he A big]
    simp only [Nat.reduceAdd]
    rw [rdV _ _ 96 (by omega), rdF96, rdV _ _ 104 (by omega), rdF104, rdV112]
    rfl
  · unfold slotScope
    rw [uV, ofNat_slot_add he A big]
    simp only [Nat.reduceAdd]
    rw [rdV _ _ 120 (by omega), rdF120, cnt_val he A,
      toNat_ofNat_lt (by omega)]
  · refine ⟨by omega, ?_⟩
    rw [uV, ofNat_cur he A big, rdV _ _ 128 (by omega), rdF128, stA_val he A, toNat_ofNat_lt (by omega)]
  · exact ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, rfl⟩
  · intro h; rw [rr] at h; exact absurd hvar h
  · exact hcE

end

end Ssz.ARM64.ssz_deserialize
