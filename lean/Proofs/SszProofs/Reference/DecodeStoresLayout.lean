import SszProofs.Reference.DecodeStoresSeqVar

/-!
Layout facts for the stores of a container: the fields of a container lie one after the
other in its in-place storage (each ends at or before the next starts), and the fields
of a variable-size container start at or after its 8-byte size header.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes
  Ssz.Proofs.Reference.ChildBuild

/-- The builder's field loop places each field at or after the end of the one before. -/
theorem cf_seq : ∀ (infos : List Builder.Info) (acc : List (Nat × Nat × Nat) × Nat × Nat × Nat),
    (∀ f ∈ infos, 1 ≤ f.align) →
    ∃ newRecs, (infos.foldl cfStep acc).1 = acc.1 ++ newRecs ∧ newRecs.length = infos.length ∧
      ∀ k (h₁ : k + 1 < newRecs.length) (h₂ : k < infos.length), newRecs[k].1 + infos[k].mem ≤ newRecs[k + 1].1
  | [], acc, _ => ⟨[], by simp, rfl, fun k h => by simp at h⟩
  | f :: rest, ⟨recs, at_, sszAt, largest⟩, hal => by
    have hf := hal f (by simp)
    have hal' : ∀ g ∈ rest, 1 ≤ g.align := fun g hg => hal g (by simp [hg])
    obtain ⟨nr, h1, h2, h3⟩ := cf_seq rest (cfStep ⟨recs, at_, sszAt, largest⟩ f) hal'
    obtain ⟨nr', h1', h2', _, _, _, h6'⟩ := cf_fold rest (cfStep ⟨recs, at_, sszAt, largest⟩ f) hal'
    have hnr : nr' = nr := by rw [h1] at h1'; exact (List.append_cancel_left h1').symm
    subst hnr
    refine ⟨(Builder.roundUp at_ f.align, sszAt, if f.ssz = 0 then 1 else 0) :: nr', ?_, by simp [h2'], ?_⟩
    · simp only [List.foldl_cons]; rw [h1]; simp [cfStep]
    · intro k hk1 hk2
      cases k with
      | zero =>
        have := (h6' 0 (by simp at hk1; omega) (by simp at hk1; omega)).1
        simpa [cfStep] using this
      | succ k =>
        have := h3 k (by simp at hk1; omega) (by simp at hk2; omega)
        simpa using this

/-- The fields of a container, one after the other; after the header for a
variable-size container. -/
theorem fields_layout (D : Descriptor) (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindContainer) (fs : List TypeField) (hfs : D.fieldsOf n = some fs) :
    (∀ k (h : k + 1 < fs.length), fs[k].memOffset + (nodeRec D fs[k].node).memSize ≤ fs[k + 1].memOffset) ∧
      (n.sszSize = 0 → ∀ k (h : k < fs.length), 8 ≤ fs[k].memOffset) := by
  obtain ⟨n', x, hn', hx, hs, hm, _, hvf, _, _, _, hcont⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs', hfs', hfn, hmap⟩ := hcont hk
  rw [hfs] at hfs'; cases hfs'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inr (Or.inr hk))
  have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [hk]; decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos hk] at hx'
  simp only [hfs, bind, Option.bind_some] at hx'
  split at hx'; · cases hx'
  rename_i hne
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  obtain ⟨hil, higet⟩ := option_mapM_spec _ _ infos hinf
  have hal : ∀ f ∈ infos, 1 ≤ f.align := by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    exact align_pos D _ _ _ (higet j (by omega) hj)
  obtain ⟨nr, e1, e2, _, _, _, e6⟩ := cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
  obtain ⟨nr2, s1, _, s3⟩ := cf_seq infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
  rw [e1] at s1
  have hnr : nr2 = nr := (List.append_cancel_left s1).symm
  subst hnr
  rw [← containerFields_eq] at e1
  generalize hcf : Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx' e1
  obtain ⟨recs, at_, sz, lg⟩ := cf
  simp only [List.nil_append] at hx' e1
  subst e1
  have hmk : ∀ k (hk1 : k < fs.length), fs[k].memOffset = (recs[k]'(by omega)).1 := by
    intro k hk1
    have hrk : k < recs.length := by omega
    split at hx' <;>
    · cases hx'
      simp only [Builder.finish] at hmap
      have h1 := congrArg (fun l => (l[k]?).map Prod.fst) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hrk,
        Option.map_some, Option.some.injEq] at h1
      exact h1
  have hmem : ∀ k (hk1 : k < fs.length), (nodeRec D fs[k].node).memSize = (infos[k]'(by omega)).mem := by
    intro k hk1
    have hyk := higet k hk1 (by omega)
    obtain ⟨c, hc⟩ : ∃ c, D.node? fs[k].node = some c :=
      ⟨_, by unfold Descriptor.node?; rw [if_pos (hfn _ (List.getElem_mem hk1)).2]⟩
    obtain ⟨_, cm, _, _⟩ := child_info D hN _ c _ hc hyk
    rw [EncodeComposes.nodeRec_of hc, cm]
  refine ⟨fun k hk1 => ?_, fun hs0 k hk1 => ?_⟩
  · rw [hmk k (by omega), hmk (k + 1) hk1, hmem k (by omega)]
    exact s3 k (by omega) (by omega)
  · rw [hmk k hk1]
    have h8 := (e6 k (by omega) (by omega)).1
    split at hx'
    · rename_i hvar
      simp only [hvar, if_true] at h8
      exact h8
    · rename_i hvar
      cases hx'
      simp only [Builder.finish] at hs
      have := (cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal)
      obtain ⟨_, _, _, _, h4, _, _⟩ := this
      rw [← containerFields_eq, hcf] at h4
      simp only at h4
      have hfl : 1 ≤ fs.length := by
        cases fs with
        | nil => simp at hne
        | cons _ _ => simp
      omega

end Ssz.Proofs.Reference.DecodeStores
