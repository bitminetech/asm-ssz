import SszProofs.ARM64.ssz_decode_value.PubGFScan
import SszProofs.ARM64.ssz_decode_value.PubGE5

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Layout (TypeField)
open Ssz.Reference (DState u32At fieldVariable varSpans)
open Ssz.ARM64.ssz_decode_value

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem field_offset_agree (pr : Pr e₁ e₂ m₁ m₂ a) {v w : Nat} {stf s1 st : DState} {u : State}
    (p : LS e₁ m₁ a v stf s1 st w u) {V : List TypeField}
    (hV : (fsl m₁ a).filter fieldVariable = V) :
    ∀ f ∈ V, u32At m₂ (stf.pos + f.sszOffset) = u32At m₁ (stf.pos + f.sszOffset) := by
  intro f hf
  rw [← hV, List.mem_filter] at hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf.1
  obtain ⟨lo, hi'⟩ := off_in2 pr.he₁ p hi hf.2
  exact e_offset_agree pr lo (Nat.le_trans hi' p.pe)

theorem field_stop_agree (pr : Pr e₁ e₂ m₁ m₂ a) {v w k : Nat} {stf s1 st : DState} {u : State}
    (p : LS e₁ m₁ a v stf s1 st w u) {V : List TypeField}
    (hV : (fsl m₁ a).filter fieldVariable = V) :
    stopOf m₂ stf.pos (scope m₂ a) V k = stopOf m₁ stf.pos (scope m₁ a) V k := by
  by_cases hk : k + 1 < V.length
  · rw [stopOf_lt hk, stopOf_lt hk]
    exact field_offset_agree pr p hV _ (List.getElem_mem hk)
  · rw [stopOf_last (Nat.le_of_not_gt hk), stopOf_last (Nat.le_of_not_gt hk), (refAgree_of_pr pr).scope]

theorem field_spans_agree (pr : Pr e₁ e₂ m₁ m₂ a) {v w : Nat} {stf s1 st : DState} {u : State}
    (p : LS e₁ m₁ a v stf s1 st w u) {V : List TypeField}
    (hV : (fsl m₁ a).filter fieldVariable = V) :
    varSpans m₂ stf.pos (scope m₂ a) V = varSpans m₁ stf.pos (scope m₁ a) V := by
  rw [(refAgree_of_pr pr).scope]
  exact Ssz.Proofs.Reference.DecodeAgree.varSpans_eq _ _ _ (field_offset_agree pr p hV)

end

end Ssz.ARM64.ssz_decode_value.Pub
