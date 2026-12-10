import SszProofs.Reference.MerklePart

/-!
`MerkleComposes` for values with a size header, nested values and their
sequences, and the induction on reader fuel that joins every step.
-/
namespace Ssz.Proofs.Reference.MerkleVar

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleLevels
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleProgressiveContainer

theorem filterMapM_mem {α β : Type} (g : α → Option (Option β)) :
    ∀ (l : List α) (out : List β), l.filterMapM g = some out → ∀ y ∈ out, ∃ x ∈ l, g x = some (some y) := by
  intro l
  induction l with
  | nil => intro out h y hy; simp [pure] at h; subst h; simp at hy
  | cons x l ih =>
    intro out h y hy
    rw [List.filterMapM_cons] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some ox =>
      cases ox with
      | none =>
        simp only [hx, Option.bind_eq_bind, bind, Option.bind_some] at h
        obtain ⟨x', hx', h'⟩ := ih out h y hy
        exact ⟨x', by simp [hx'], h'⟩
      | some b =>
        simp only [hx, bind, Option.bind_some] at h
        cases hl : l.filterMapM g with
        | none => simp [hl] at h
        | some rest =>
          simp only [hl, Option.bind_some, pure, Option.some.injEq] at h
          subst h
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨x, by simp, hx⟩
          · obtain ⟨x', hx', h'⟩ := ih rest hl y hy
            exact ⟨x', by simp [hx'], h'⟩

theorem mem_zipWith_left {α β γ : Type} (f : α → β → γ) :
    ∀ (l₁ : List α) (l₂ : List β) (z : γ), z ∈ List.zipWith f l₁ l₂ → ∃ a ∈ l₁, ∃ b, z = f a b
  | [], _, z, h => by simp at h
  | _ :: _, [], z, h => by simp at h
  | a :: l₁, b :: l₂, z, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a, by simp, b, h⟩
    · obtain ⟨a', ha', b', rfl⟩ := mem_zipWith_left f l₁ l₂ z h
      exact ⟨a', by simp [ha'], b', rfl⟩

theorem partCapacities_mem (fe s : Nat) (parts : PartList) (caps : List (Nat × Nat × Nat × Nat))
    (h : partCapacities fe s parts = some caps) :
    ∀ z ∈ caps, ∃ y ∈ parts, z.1 = y.1 ∧ z.2.1 = y.2.1 ∧ z.2.2.1 = y.2.2 := by
  unfold partCapacities at h
  simp only at h
  split at h
  · cases h
    intro z hz
    obtain ⟨y, hy, e, rfl⟩ := mem_zipWith_left _ _ _ z hz
    exact ⟨y, hy, rfl, rfl, rfl⟩
  · cases h

theorem valueLevel_top (D : Descriptor) (m : Memory) (i v q form : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hform : form ≠ formPlace) :
    valueLevel D m i ⟨v, q, form⟩ =
      if n.kind = kindContainer then fieldsLevel D (depthFor n.chunks) i v
      else partLevel D (depthFor n.chunks) i (v + partOffset m (v + 8)) (partCount m (v + 8)) := by
  simp [valueLevel, hn, hform]

theorem var_step (D : Descriptor) (m : Memory) (hN : AllValid D) (r : Nat) (ihF : FixedOk D m r)
    (ihP : PartOk D m r) : VarOk D m (r + 1) := by
  intro i v s val g d q form hform hr hd
  cases hn : D.node? i with
  | none => rw [readVar, hn] at hr; cases hr
  | some n =>
  have hv := hN i (node_lt hn)
  rw [valueLevel_top D m i v q form n hn hform]
  rw [readVar, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr
  · cases hr
  rename_i hs
  split at hr
  · rename_i hco
    rw [if_pos hco]
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨fs, hfs, parts, hparts, caps, hcaps, vs, hvs, rfl⟩ := hr
    cases g with
    | zero => simp [Descriptor.desc] at hd
    | succ g =>
    rw [desc_succ D g i n hn] at hd
    simp only [hco, show ¬kindContainer = kindUint by decide, show ¬kindContainer = kindBoolean by decide,
      show ¬kindContainer = kindByteVector by decide, show ¬kindContainer = kindByteList by decide,
      show ¬kindContainer = kindBitVector by decide, show ¬kindContainer = kindBitList by decide,
      show ¬kindContainer = kindVector by decide, show ¬kindContainer = kindList by decide,
      if_false, if_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
    obtain ⟨fs', hfs', ds, hds, rfl⟩ := hd
    rw [hfs] at hfs'; cases hfs'
    obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
    obtain ⟨hdl, hdget⟩ := option_mapM_spec _ _ ds hds
    simp only [List.length_zip, List.length_range, Nat.min_self] at hvl
    have hfield : ∀ k (h₁ : k < ds.length) (h₂ : k < vs.length) (h₃ : k < fs.length),
        Corr D m (valueLevel D m fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩) ds[k] vs[k] := by
      intro k h₁ h₂ h₃
      have hG := hvget k (by simp; omega) h₂
      simp only [List.getElem_zip, List.getElem_range] at hG
      cases hc : D.node? fs[k].node with
      | none => rw [hc] at hG; cases hG
      | some c =>
      rw [hc, Option.bind_some] at hG
      by_cases hcs : c.sszSize ≠ 0
      · rw [if_pos hcs] at hG
        exact ihF _ _ _ g _ _ hG (hdget k h₃ h₁)
      · rw [if_neg hcs] at hG
        simp only [Option.bind_eq_some_iff] at hG
        obtain ⟨z, hz, hrp⟩ := hG
        have hzk : z.1 = k := by simpa using List.find?_some hz
        obtain ⟨y, hy, hzy1, hzy2, hzy3⟩ := partCapacities_mem _ _ _ _ hcaps z (List.mem_of_find?_eq_some hz)
        obtain ⟨x, hx, hpx⟩ := filterMapM_mem _ _ _ hparts y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        simp only [List.getElem_zip, List.getElem_range] at hpx
        have hj' : j < fs.length := by simpa using hj
        cases hcj : D.node? (fs[j]'hj').node with
        | none => simp [hcj] at hpx
        | some cj =>
        simp only [hcj, Option.bind_some] at hpx
        split at hpx
        · simp only [Option.some.injEq] at hpx
          subst hpx
          simp only at hzy1 hzy2 hzy3
          have hjk : j = k := by omega
          subst hjk
          have := ihP _ _ _ _ _ g _ hrp (hdget j h₃ h₁)
          have hvl : valueLevel D m (fs[j]'h₃).node ⟨v + (fs[j]'h₃).memOffset, v, formPlace⟩ =
              partLevel D (depthOf D (fs[j]'h₃).node) (fs[j]'h₃).node (v + z.2.1) z.2.2.1 := by
            unfold depthOf
            rw [hc, Option.getD_some, hzy2, hzy3]
            simp [valueLevel, hc, show c.sszSize = 0 by omega]
          rw [hvl]
          exact this
        · cases hpx
    by_cases hsp : n.chunks = chunksSpine
    · rw [if_pos hsp]
      exact corr_pcontainer D m i v n hn hsp fs hfs (hv.positions hn hco hsp hfs)
        (hv.container_fields hn hco).1 ds vs hdl hvl (depthFor n.chunks)
        (by rw [hsp]; exact depthFor_chunksSpine) hfield
    · rw [if_neg hsp]
      have hc := node_container hv hn hco hsp
      exact corr_container D m i v n hn hsp (by rw [← hc]; exact valid_bounded hv hn hsp) fs hfs ds vs
        hdl hvl (depthFor n.chunks) (by rw [hc]) hfield
  · rename_i hco
    rw [if_neg hco]
    split at hr
    · have := ihP i _ _ _ val g d hr hd
      unfold depthOf at this
      rw [hn, Option.getD_some] at this
      exact this
    · cases hr


theorem nested_step (D : Descriptor) (m : Memory) (r : Nat) (ihV : VarOk D m r) : NestedOk D m (r + 1) := by
  intro i v cap val s hr
  cases hn : D.node? i with
  | none => rw [readNested, hn] at hr; cases hr
  | some n =>
  rw [readNested, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨val', hrv, rfl, rfl⟩ := hr
    refine ⟨rfl, ?_⟩
    intro g d q hd
    exact ihV i v _ val' g d q formNested (by decide) hrv hd
  · cases hr

theorem seq_step (D : Descriptor) (m : Memory) (r : Nat) (ihN : NestedOk D m r) (ihS : SeqOk D m r) :
    SeqOk D m (r + 1) := by
  intro e a cap cnt vs hr
  induction cnt generalizing a cap vs with
  | zero =>
    rw [readNestedSeq_zero] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact ⟨rfl, fun _ _ _ k hk => absurd hk (by simp)⟩
  | succ cnt ihC =>
    rw [readNestedSeq_succ] at hr
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr
    obtain ⟨⟨v, s⟩, hv, rest, hrest, rfl⟩ := hr
    obtain ⟨hs, hroot⟩ := ihN e a cap v s hv
    obtain ⟨hlen, hroots⟩ := ihC (a + s) (cap - s) rest hrest
    refine ⟨by simp [hlen], ?_⟩
    intro g d hd k hk
    cases k with
    | zero => simpa [walkFrom] using hroot g d a hd
    | succ k =>
      have := hroots g d hd k (by simpa using hk)
      simp only [List.getElem_cons_succ]
      rw [hs] at this
      exact this

theorem all_ok (D : Descriptor) (m : Memory) (hN : AllValid D) :
    ∀ r, FixedOk D m r ∧ PartOk D m r ∧ VarOk D m r ∧ NestedOk D m r ∧ SeqOk D m r
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i p v g d q hr; simp [readFixed] at hr
    · intro i a cap cnt v g d hr; simp [readPart] at hr
    · intro i v s val g d q form _ hr; simp [readVar] at hr
    · intro i v cap val s hr; simp [readNested] at hr
    · intro e a cap cnt vs hr; simp [readNestedSeq] at hr
  | r + 1 => by
    obtain ⟨hF, hP, hV, hNe, hS⟩ := all_ok D m hN r
    exact ⟨MerkleFixed.fixed_step D m hN r hF, MerklePart.part_step D m hN r hF hS hNe,
      var_step D m hN r hF hP, nested_step D m r hV, seq_step D m r hNe hS⟩

end Ssz.Proofs.Reference.MerkleVar
