import SszProofs.X86_64.ssz_decode_value.PathE8

/-! Group (e) on x86-64, the reference facts of a part of fixed size elements.

- `pe_elems_fixed`: the walk of the part after the checks is `decFixedEntries`.
- `pe_fixed_next`: the entries preserve the cursor's `next` word. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart varTable)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

/-- The entry count of a part of fixed size elements. -/
abbrev cnt (m : Bytes) (a : Args) : Nat := scope m a / (el m a).sszSize

section
variable {m : Bytes} {a : Args}

theorem pe_kinds (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList) :
    (nd m a).kind ≠ kindContainer ∧ (nd m a).kind ≠ kindByteList ∧ (nd m a).kind ≠ kindBitList := by
  rcases hs with h | h <;> rw [h] <;> decide

theorem pe_allValid (he : entry m a) : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) :=
  (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []).2.1

theorem pe_elems_fixed {r b : Nat} {stp : DState} (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0)
    (hdiv : scope m a % (el m a).sszSize = 0) (hlen : cnt m a ≤ (nd m a).length) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      decFixedEntries (kid m a) (nd m a).element (cnt m a) stp.next (el m a).memSize b (el m a).sszSize
        (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) := by
  unfold decElems; dsimp only
  rw [if_pos (show (nodeRec (D m a) (nd m a).element).sszSize ≠ 0 from hes), if_neg h0,
    if_neg (show ¬(scope m a % (nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hdiv),
    if_neg (show ¬((nd m a).length < scope m a / (nodeRec (D m a) (nd m a).element).sszSize) from
      fun h => absurd hlen (Nat.not_le.mpr h))]
  rfl

set_option maxHeartbeats 4000000 in
theorem pe_fixed_next (he : entry m a) {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList)
    (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (el m a).sszSize = 0)
    (hlen : cnt m a ≤ (nd m a).length) :
    ∀ k, k ≤ cnt m a → ∀ s, decFixedEntries (kid m a) (nd m a).element k stp.next (el m a).memSize b
      (el m a).sszSize (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) = .ok s →
      s.next = (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp).next
  | 0, _, s, h => by
    simp only [decFixedEntries, List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    rw [h]
  | k + 1, hk, s, h => by
    obtain ⟨k1, k2, k3⟩ := pe_kinds hs
    obtain ⟨_, hN, hE⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ] at h
    cases h1 : decFixedEntries (kid m a) (nd m a).element k stp.next (el m a).memSize b (el m a).sszSize
        (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) with
    | error c => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      have ih := pe_fixed_next he hP hs hes h0 hdiv hlen k (by omega) s1 h1
      have hc := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he
        (DecCall.elemFixed r b stp hP k1 k2 k3 hes h0 hdiv hlen k (show k < cnt m a by omega) s1 h1)).1
      have := (Ssz.Proofs.Reference.DecodeEntry2.fixed_acc hN hE _ _ _ _ s1 s hc hes h).1
      rw [this, ih]


end

end Ssz.X86_64.ssz_decode_value
