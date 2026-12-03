import SszProofs.Reference.DecodeComposesStepFacts

/-!
`DecodeComposes`: from the result of a part (`PRes`) or of a container (`CRes`) to the
result of one call (`Res`), for each slot form, through label 288 (`decFinish`).
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk

variable {D : Descriptor} {e pos0 : Nat}

/-- Label 288 keeps the cursor. -/
theorem finish_cursor (s : SlotRef) (st : DState) :
    ∃ st', decFinish s (.ok st) = .ok st' ∧ st'.pos = st.pos ∧ st'.next = st.next := by
  rw [finish_ok]
  split
  · exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl⟩

theorem res_of_pres_place {i : Nat} {s : SlotRef} {st : DState} (hs : (nodeRec D i).sszSize = 0)
    (hk : (nodeRec D i).kind ≠ kindContainer) (hpl : s.form = formPlace) :
    ∀ r w, PRes D e pos0 i st r w → Res D e pos0 i s st r w
  | .error c, w, h => h
  | .ok (v, rel'), w, ⟨st', h, hp, hl, pc, hpc, hnx⟩ => by
    refine ⟨st', h, hp, hl, ?_⟩
    unfold After
    rw [if_pos hpl, if_neg (by simpa using hs)]
    exact ⟨pc, hpc, hnx, fun h => absurd h hk⟩

theorem res_of_pres_nested {i : Nat} {n : TypeNode} (hn : D.node? i = some n) {s : SlotRef} {st : DState}
    (hs : n.sszSize = 0) (hk : n.kind ≠ kindContainer) (hvf : n.valueFixed = 24) (hpl : s.form ≠ formPlace) :
    ∀ r w, PRes D e pos0 i { st with next := s.p + n.valueFixed } r w → Res D e pos0 i s st r (decFinish s w)
  | .error c, w, h => by simp only [PRes] at h; rw [h]; rfl
  | .ok (v, rel'), w, ⟨st', h, hp, hl, ⟨part, count⟩, hpc, hnx⟩ => by
    rw [h]
    obtain ⟨st'', h2, hp2, hn2⟩ := finish_cursor s st'
    refine ⟨st'', h2, by rw [hp2, hp], hl, ?_⟩
    unfold After
    rw [if_neg hpl]
    refine ⟨nestedOf part count, imgV_of_imgP i n hn hk hs hvf v part count hpc, ?_, ?_⟩
    · rw [hn2, hnx, nestedOf_size, hvf]; simp only []; omega
    · rw [nestedOf_size]; unfold roundUp8; omega

theorem res_of_cres_fixed {i : Nat} {n : TypeNode} (hn : D.node? i = some n) {s : SlotRef} {st : DState}
    (hs : n.sszSize ≠ 0) (hpl : s.form = formPlace) :
    ∀ r w, CRes D e pos0 i n st r w → Res D e pos0 i s st r w
  | .error c, w, h => h
  | .ok (v, rel'), w, ⟨st', h, hp, hl, hfix, _⟩ => by
    refine ⟨st', h, hp, hl, ?_⟩
    have hr := EncodeComposes.nodeRec_of hn
    unfold After
    rw [if_pos hpl, if_pos (by rw [hr]; exact hs), hr]
    exact hfix hs

theorem res_of_cres_nested {i : Nat} {n : TypeNode} (hn : D.node? i = some n) {s : SlotRef} {st : DState}
    (hs : n.sszSize = 0) (hpl : s.form ≠ formPlace) :
    ∀ r w, CRes D e pos0 i n { st with next := s.p + n.valueFixed } r w → Res D e pos0 i s st r (decFinish s w)
  | .error c, w, h => by simp only [CRes] at h; rw [h]; rfl
  | .ok (v, rel'), w, ⟨st', h, hp, hl, _, hvar⟩ => by
    rw [h]
    obtain ⟨st'', h2, hp2, hn2⟩ := finish_cursor s st'
    obtain ⟨img, himg, h8, hnx⟩ := hvar hs
    refine ⟨st'', h2, by rw [hp2, hp], hl, ?_⟩
    unfold After
    rw [if_neg hpl]
    refine ⟨img, himg, ?_, h8⟩
    rw [hn2]; simp only [] at hnx; omega

theorem decPart_elems (child : DecChild) (i : Nat) (n : TypeNode)
    (hk : n.kind = kindVector ∨ n.kind = kindList) (r b scope e : Nat) (m : Memory) (st : DState) :
    decPart D m child i n r b scope e st = decElems D m child n r b scope e st := by
  unfold decPart
  have k1 : ¬n.kind = kindContainer := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have k2 : ¬n.kind = kindByteList := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have k3 : ¬n.kind = kindBitList := by rcases hk with hk | hk <;> rw [hk] <;> decide
  rw [if_neg k1, if_neg k2, if_neg k3]

theorem decPart_container (child : DecChild) (i : Nat) (n : TypeNode) (hk : n.kind = kindContainer)
    (r b scope e : Nat) (m : Memory) (st : DState) :
    decPart D m child i n r b scope e st =
      match child i ⟨st.next, st.next, formNested⟩ scope st with
      | .error code => .error code
      | .ok st1 => .ok (st1.store (partRefWrite r st.next b 1)) := by
  unfold decPart
  rw [if_pos hk]
  rfl

end Ssz.Proofs.Reference.DecodeComposes
