import SszProofs.ARM64.ssz_deserialize_size.CallD

/-!
`ssz_deserialize_size`: the call memory of a BL of DE_TOP meets `DecodeTop.TopSetup`
(`ts_gen`), for any call memory that agrees with the memory at the CBZ off the stack and
holds the slot and the cursor.

`hcE`: the cursor (SP − 32, 16 bytes) is apart from the encoding. For a non-empty encoding
this holds (readable bytes are not stack bytes, `enc_apart`); for an empty encoding the
contract does not give it: `Apart c 16 start 0` asks `start ∉ (c, c + 16)`, and the
entry of `ssz_deserialize_size` lets `serialized + offset` point anywhere when
`count = 0` (gap reported in the handoff note).
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Reference Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup deSlot)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A range of non-stack bytes is apart from the cursor. -/
theorem cur_apart (A : Adm e m a) {w n : Nat} (hw : w + n ≤ 2 ^ 64) (hn : 0 < n)
    (h : ∀ p, Ssz.Layout.Within w n p → ¬stack e p) : Ssz.Layout.Apart (curN e.state) 16 w n := by
  have r := room A
  have cN := curN_eq A
  have hsp := e.state.sp.isLt
  apply MerkleRec.apart_of_disjoint (by omega) hw (by omega) hn
  intro p h1 h2
  apply h p h2
  rw [stack_iff A]; unfold Ssz.Layout.Within at h1; omega

/-- The encoding, when not empty, is apart from the cursor. -/
theorem enc_apart (he : entry m a) (A : Adm e m a) (hc : 0 < byteListCount m a.serialized) :
    Ssz.Layout.Apart (curN e.state) 16 (startN m a) (byteListCount m a.serialized) := by
  have bl := bl_facts he
  have hs : startN m a = a.serialized + byteListOffset m a.serialized := rfl
  exact cur_apart A (by omega) hc fun p hp => notStack A (Or.inl (Or.inr (Or.inr (Or.inl hp))))

variable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
include he A big

theorem ts_gen {mc : Bytes} {nx : Nat} (hag : ∀ p, ¬stack e p → mc p = mF e p)
    (hslot : slotAt mc (slotN e.state) = deSlot (descriptorAt m a.type) 0)
    (hsc : slotScope mc (slotN e.state) = byteListCount m a.serialized)
    (hcp : HoldsU64 mc (curN e.state) (startN m a)) (hcn : HoldsU64 mc (curN e.state + 8) nx)
    (hnx : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      nx = 0 + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    (hcE : byteListCount m a.serialized = 0 ∨
      Ssz.Layout.Apart (curN e.state) 16 (startN m a) (byteListCount m a.serialized)) :
    TopSetup m mc a.type (a.scratch + 96) (slotN e.state) (curN e.state) (startN m a)
      (byteListCount m a.serialized) 0 nx := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have h8 := (scr_fit he).2.2
  have b := big_size he big
  have hsp := e.state.sp.isLt
  have sN := slotN_eq A
  have cN := curN_eq A
  have bl := bl_facts he
  have hs : startN m a = a.serialized + byteListOffset m a.serialized := rfl
  have df := dfacts he
  have dE := desc_end he
  have tb : textBytes = 11728 := rfl
  have pl := A.placed.1
  have hagm : ∀ p, readable m a p → mc p = m p := fun p hp => by
    rw [hag p (notStack A (Or.inl hp)), mF_readable he A big hp]
  have aD : AgreeOn (descriptorBytes m a.type) m mc := fun p hp => hagm p (Or.inl hp)
  have hS := descSame_of_agree he.1 aD
  have aDF : AgreeOn (descriptorBytes m a.type) m (mF e) := (agree_F he A big).mono fun p hp => Or.inl hp
  have hSF := descSame_of_agree he.1 aDF
  have scrNS : ∀ p, Ssz.Layout.Within a.scratch (scratchSize m a.scratch) p → ¬stack e p :=
    fun p hp => notStack A (Or.inr (Or.inr hp))
  have ctxS : SameBytes (mF e) mc (a.scratch + 96) 64 :=
    sameBytes_of_agree (fun p hp => hag p (scrNS p (by unfold Ssz.Layout.Within at hp ⊢; omega))) (by omega)
  obtain ⟨_, _, _, eEnd, eSha, eZero⟩ := ctx_fields_frame ctxS
  have shF := ctxSha_F he A big
  have zF := ctxZero_F he A big
  have aSh : AgreeOn (L0.sharedReads (mF e) (a.scratch + 96) a.type) (mF e) mc := by
    intro p hp
    apply hag p
    rcases hp with h | h | h | h
    · have h' : Ssz.Layout.Within a.type (descriptorAt (mF e) a.type).size p := h
      rw [hSF.size] at h'
      exact notStack A (Or.inl (Or.inl h'))
    · exact scrNS p (by unfold Ssz.Layout.Within at h ⊢; omega)
    · rw [shF] at h; exact scrNS p (by unfold Ssz.Layout.Within at h ⊢; omega)
    · rw [zF] at h
      exact fun hs => (A.stackApart p hs).1 (Or.inl (by unfold Ssz.Layout.Within at h ⊢; rw [tb]; omega))
  have cF : CtxFor (mF e) (a.scratch + 96) a.type := ctx_F he A big
  have cC : CtxFor mc (a.scratch + 96) a.type :=
    ctxFor_frame (descriptorValid_frame he.1 aDF) cF aSh
  refine ⟨he.1, aD, fun p hp => hagm p (Or.inr (Or.inr (Or.inl hp))), cC, ?_, hslot, hsc, ?_, ?_, ?_, ?_, ?_,
    ?_, hcE, hcp, hcn, hnx, ?_, by omega, bl.2, dE⟩
  · rw [eEnd, ctxEnd_F he A big]
  · rw [sN]; omega
  · unfold Fits; rw [sN]; omega
  · rw [cN]; omega
  · unfold Fits; rw [cN]; omega
  · unfold Ssz.Layout.Apart; rw [cN, sN]; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hS.size]
      exact cur_apart A (by omega) (by have := hS.size; omega)
        fun p hp => notStack A (Or.inl (Or.inl hp))
    · exact cur_apart A (by omega) (by omega) fun p hp => scrNS p (by unfold Ssz.Layout.Within at hp ⊢; omega)
    · rw [eSha, shF]
      exact cur_apart A (by omega) (by omega) fun p hp => scrNS p (by unfold Ssz.Layout.Within at hp ⊢; omega)
    · rw [eZero, zF]
      exact cur_apart A (by rw [tb] at pl; omega) (by omega)
        fun p hp hs => (A.stackApart p hs).1 (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; rw [tb]; omega))
  · unfold Fits; omega

end

end Ssz.ARM64.ssz_deserialize_size
