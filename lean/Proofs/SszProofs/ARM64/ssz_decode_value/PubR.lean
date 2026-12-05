import SszProofs.ARM64.ssz_decode_value.PubDef
import SszProofs.Reference.DecodeWalkAgree
import SszProofs.Reference.FrameContractCodec
import SszProofs.Reference.DecodeEntry3

/-!
Piece R of the two-run proof of `ssz_decode_value.publicTrace` on ARM64: the reference side
agrees (`refAgree_of_pr`, `RefAgreeP_proved`). The numbers come from
`Frame.Ssz.Proofs.Reference.Frame.DecodeValueFrame.nums_frame`; the node record, the rank and the verdict `wv` come from the
descriptor view (`DescSame`) and the shared walk lemma `DecodeAgree.walk_agree_of_valid`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.Reference (DState decWalk nodeRec)
open Ssz.ARM64.ssz_decode_value Ssz.ARM64.MerkleRec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The reference side agrees for an entry and a memory that agrees on its readable bytes. -/
theorem refAgree_of_agree {m₁ m₂ : Bytes} {a : Args} (he : entry m₁ a)
    (ag : ∀ p, DecRdN m₁ a p → m₁ p = m₂ p) : RefAgree m₁ m₂ a := by
  have ha : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (ag q hq).symm
  obtain ⟨hS, hi, hr, hsc, hp, hn, he', hw⟩ :=
    nums_frame_narrow he ha
  have hlt := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m₁ a he
  have hnd : nd m₂ a = nd m₁ a := by
    unfold nd; rw [hi]; exact Ssz.Proofs.Reference.Frame.nodeRec_same hS hlt
  refine ⟨hi, hr, hp, hn, he', hw, hsc, hnd, ?_, ?_⟩
  · unfold rank Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank
    unfold Ssz.Proofs.Reference.CallSite.Measure.levelsOf Ssz.Contract.DecodeValue.extra
    rw [hi, hr, Ssz.Proofs.Reference.Frame.fuel_same hS, Ssz.Proofs.Reference.Frame.info_same hS, Ssz.Proofs.Reference.Frame.nodeRec_same hS hlt]
  · exact verdict_frame_narrow he ha

theorem refAgree_of_pr {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (p : Pr e₁ e₂ m₁ m₂ a) :
    RefAgree m₁ m₂ a := refAgree_of_agree p.he₁ p.ag

/-- Piece R. -/
theorem RefAgreeP_proved : RefAgreeP := fun p => refAgree_of_pr p

end Ssz.ARM64.ssz_decode_value.Pub
