import SszProofs.Reference.DecodeStoresWrap

/-!
Conversions to `SRes` used by the step of the stores induction: a part in place, a part
in a nested or top value, a container in a part.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor}

theorem sres_part_place {i : Nat} {s : SlotRef} {st st' : DState} {v : Value}
    (hs : (nodeRec D i).sszSize = 0) (hpl : s.form = formPlace)
    (h : ∃ ws, st'.writes = st.writes ++ ws ∧ PStores D i s.p s.b st.next v ws) :
    ∃ ws, st'.writes = st.writes ++ ws ∧ SRes D i s st.next v ws := by
  obtain ⟨ws, hws, hP⟩ := h
  refine ⟨ws, hws, ?_⟩
  unfold SRes
  rw [if_pos hpl, if_neg (by simpa using hs)]
  exact hP

theorem sres_part_nested {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hs : n.sszSize = 0)
    (hk : n.kind ≠ kindContainer) (hvf : n.valueFixed = 24) {s : SlotRef} {st st1 st' : DState} {v : Value}
    (hform : s.form = formNested ∨ s.form = formTop)
    (h : ∃ ws, st1.writes = st.writes ++ ws ∧ PStores D i (s.p + 8) s.p (s.p + 24) v ws)
    {pc : Image × Nat} (hpc : ImgP D i v pc) (hnx : st1.next = s.p + 24 + roundUp8 pc.1.size)
    (hfin : decFinish s (.ok st1) = .ok st') :
    ∃ ws', st'.writes = st.writes ++ ws' ∧ SRes D i s st.next v ws' := by
  obtain ⟨ws, hws, hP⟩ := h
  obtain ⟨part, count⟩ := pc
  obtain ⟨hgp, hR⟩ := hP _ hpc
  obtain ⟨hg, h8, hsz, hvan, hR'⟩ := partBody_facts s.p part count hgp ws hR
  refine wrap_nested ws (partBody part count) hg h8 (by rw [hsz, hnx]; dsimp only; omega) hvan hR' (fun img himg => ?_)
    hform hfin hws
  rw [← nestedOf_eq]
  exact (imgV_uniq (imgV_of_imgP i n hn hk hs hvf v part count hpc) himg).symm

/-- A variable-size container in place: its nested value at `cursor.next`, then its
`PartRef`. -/
theorem sres_cont_place {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hs : n.sszSize = 0) {s : SlotRef} {st st1 : DState} {v : Value} (hpl : s.form = formPlace)
    (hpart : s.p + 16 ≤ st.next) (img0 : Image) (himg0 : ImgV D i v img0)
    {ws1 : List (Nat × ByteArray)} (hws1 : st1.writes = st.writes ++ ws1)
    (hsr : SRes D i ⟨st.next, st.next, formNested⟩ st.next v ws1) :
    ∃ ws, (st1.store (partRefWrite s.p st.next s.b 1)).writes = st.writes ++ ws ∧ SRes D i s st.next v ws := by
  unfold SRes at hsr
  simp only [show ¬formNested = formPlace by decide, show ¬formNested = formTop by decide, ↓reduceIte] at hsr
  obtain ⟨g1, r1⟩ := hsr img0 himg0
  refine ⟨ws1 ++ [partRefWrite s.p st.next s.b 1], by simp [DState.store, hws1], ?_⟩
  unfold SRes
  rw [if_pos hpl, if_neg (by rw [EncodeComposes.nodeRec_of hn]; simpa using hs)]
  intro pc hpc
  rw [← imgP_uniq (imgP_of_imgV i n hn hk hs v img0 himg0) hpc]
  refine ⟨g1, realizes_congr (realizes_orM r1 (realizes_single _ _)) (fun p => ?_)⟩
  rw [partT_eq]
  unfold orM partAt
  have hA : imgT st.next img0 p = none ∨
      imgT s.p (Image.data (partRefBytes (st.next - s.b) 1)) p = none := by
    by_cases h1 : p < st.next
    · exact Or.inl (imgT_lt _ _ _ h1)
    · refine Or.inr (imgT_ge _ (good_data _).1 _ _ ?_)
      rw [DecodeComposes.data_size, DecodeComposes.partRefBytes_size]; omega
  show (imgT s.p (Image.data (partRefBytes (st.next - s.b) 1)) p).or (imgT st.next img0 p) =
    (imgT st.next img0 p).or (imgT s.p (Image.data (partRefBytes (st.next - s.b) 1)) p)
  rcases hA with h | h <;> rw [h]
  · cases imgT s.p (Image.data (partRefBytes (st.next - s.b) 1)) p <;> rfl
  · cases imgT st.next img0 p <;> rfl

end Ssz.Proofs.Reference.DecodeStores
