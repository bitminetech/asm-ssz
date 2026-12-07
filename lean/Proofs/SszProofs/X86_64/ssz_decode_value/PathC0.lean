import SszProofs.X86_64.ssz_decode_value.PathD2
import SszProofs.Reference.DecodeEntry2Acc

/-! Group (c) on x86-64: the walk of a fixed-size vector in place and the facts of its loop.

- `walk_err_of_kid`: a child refusal of the top step is the walk's refusal.
- `c_step`: the step of a vector in place (`SCOPE`, then `decFixedEntries`).
- `CFacts`: the vector's facts from the entry (`c_facts`).
- `el`: the element's node record. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

section
variable {m : Bytes} {a : Args}

/-- A child refusal of the top step is the walk's refusal. -/
theorem walk_err_of_kid {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : TopCall m a j t sc st') {c : Nat}
    (hk : kid m a j t sc st' = .error c) : walk m a = .error c := by
  have hs := Ssz.Proofs.Reference.CallSite.DecodeRel.step_hit h c
  have hf : Ssz.Proofs.Reference.CallSite.DecodeRel.hit (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' c =
      kid m a := by
    funext j' t' sc' st''
    unfold Ssz.Proofs.Reference.CallSite.DecodeRel.hit
    split
    · rename_i heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      exact hk.symm
    · rfl
  rw [hf] at hs
  rw [walk_step]; exact hs

/-- The step of a fixed-size vector in place. -/
theorem c_step (D : Descriptor) (m : Bytes) (c : DecChild) (en i : Nat) (s : SlotRef) (sc : Nat)
    (st : DState) (hpl : s.form = formPlace) (hs : (nodeRec D i).sszSize ≠ 0)
    (hk9 : (nodeRec D i).kind ≠ kindContainer) (hk7 : (nodeRec D i).kind = kindVector) :
    decStep D m c en i s sc st = decFinish s
      (if sc ≠ (nodeRec D i).sszSize then .error Ssz.Status.SCOPE
        else decFixedEntries c (nodeRec D i).element (nodeRec D i).length s.p
          (nodeRec D (nodeRec D i).element).memSize s.b (nodeRec D (nodeRec D i).element).sszSize st) := by
  unfold decStep
  simp only [hpl, ne_eq, not_true_eq_false, if_false, hs, not_false_eq_true, if_true, hk9, hk7]
  rw [if_neg (show ¬kindVector = kindContainer by decide)]

/-- The element of the call's node. -/
abbrev el (m : Bytes) (a : Args) : TypeNode := nodeRec (D m a) (nd m a).element

/-- A node's length is a u64 read from memory. -/
theorem nd_length_lt (m : Bytes) (a : Args) : (nd m a).length < 2 ^ 64 := by
  unfold nd nodeRec nodeAt
  exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

/-- The facts of the vector the loop needs. -/
structure CFacts (m : Bytes) (a : Args) : Prop where
  hpl : (slotRef m a).form = formPlace
  hs : (nd m a).sszSize ≠ 0
  hk9 : (nd m a).kind ≠ kindContainer
  hk7 : (nd m a).kind = kindVector
  hel : (nd m a).element < (D m a).nodesCount
  lenlt : (nd m a).length < 2 ^ 64

theorem c_facts (he : entry m a) (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize ≠ 0)
    (hk7 : (nd m a).kind = kindVector) : CFacts m a := by
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  obtain ⟨_, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi
  have hel := (Ssz.Proofs.Reference.DecodeEntry2.elem_order hN hn (Or.inl hk7)).2
  have hk9 : (nd m a).kind ≠ kindContainer := by rw [hk7]; decide
  exact ⟨hpl, hs, hk9, hk7, hel, nd_length_lt m a⟩

end

end Ssz.X86_64.ssz_decode_value
