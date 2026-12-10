import SszProofs.Reference.DecodeStoresMain

/-!
Entry side of the decode edges, at the level of the walk.

`WEntry` is the part of the `ssz_decode_value` contract entry that the walk's values
fix: the node, the slot form, a well-formed type, `cursor.pos ≤ ctx.end`, and for a
variable-size value in place `slot.p + 16 ≤ cursor.next` (`wentry_of_entry`).

- `DE_TOP` (`ssz_deserialize`, both passes, and `ssz_deserialize_size`): its call meets
  `WEntry` (`top_entry`), and in the write pass every byte the reference writes lies in
  `[v, v + size)` (`top_room`).
- The child calls of `ssz_decode_value` meet `WEntry` from the parent's state:
  `entry_elem_fixed`, `entry_elem_nested` (labels 20, 50, 67), `entry_cont_part`
  (label 30), `entry_field_fixed`, `entry_field_var` (labels 41, 49), with
  `pos_le_of_walk` and `next_ge_of_walk` for the state a child leaves.
-/
namespace Ssz.Proofs.Reference.DecodeEntry

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores

/-- The walk-level part of the `ssz_decode_value` entry. -/
def WEntry (D : Descriptor) (e i : Nat) (s : SlotRef) (st : DState) : Prop :=
  i < D.nodesCount ∧ FormOk D i s ∧ (∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) ∧ st.pos ≤ e ∧
    (s.form = formPlace → (nodeRec D i).sszSize = 0 → s.p + 16 ≤ st.next)

/-- The contract entry gives `WEntry` (any store list). -/
theorem wentry_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (w : List (Nat × ByteArray)) :
    WEntry (Contract.DecodeValue.D m a) (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, w⟩ := by
  obtain ⟨_, hnode, _, _, _, _, hpe, _, hform, _, _, _, hpart, _, hwf, _⟩ := he
  have hi := nodeIndex_lt _ _ hnode
  have hnr : (((Contract.DecodeValue.D m a).node? (Contract.DecodeValue.nodeIndex m a)).getD default) =
      nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a) := by
    have h : (Contract.DecodeValue.D m a).node? (Contract.DecodeValue.nodeIndex m a) =
        some (nodeRec (Contract.DecodeValue.D m a) (Contract.DecodeValue.nodeIndex m a)) := by
      unfold Descriptor.node?; exact if_pos hi
    rw [h]; rfl
  refine ⟨hi, ?_, hwf, hpe, fun h1 h2 => hpart h1 (by rw [hnr]; exact h2)⟩
  rw [hnr] at hform; exact hform

/-! ## `DE_TOP` -/

/-- The call inside `DE_TOP` meets `WEntry`, for any value start `v` (0 in the measure
pass of `ssz_deserialize` and in `ssz_deserialize_size`, the value in the write pass). -/
theorem top_entry (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) :
    let D := descriptorAt m d
    let n := nodeRec D D.root
    WEntry D (start + count) D.root (if n.sszSize ≠ 0 then ⟨v, v, formPlace⟩ else ⟨v, v, formTop⟩)
      ⟨start, if n.sszSize ≠ 0 then v + n.memSize else 0, []⟩ := by
  intro D n
  have hr : D.root < D.nodesCount := hv.2.2.2.2.2.2.2.1
  obtain ⟨dd, hdd, hwd⟩ : ∃ dd, D.rootDesc = some dd ∧ dd.wellFormed = .ok () := hv.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hr, ?_, ⟨dd, hdd, hwd⟩, Nat.le_add_right _ _, fun h1 h2 => ?_⟩
  · by_cases hs : n.sszSize ≠ 0
    · rw [if_pos hs]; exact Or.inl rfl
    · rw [if_neg hs]; exact Or.inr ⟨by simpa using hs, Or.inr rfl⟩
  · by_cases hs : n.sszSize ≠ 0
    · exact absurd h2 hs
    · rw [if_neg hs] at h1; exact absurd h1 (show ¬formTop = formPlace by decide)

/-- In the write pass, every byte the reference writes for the `DE_TOP` call lies in
`[v, v + size)`, with `size` the value's size (`mem_size`, or the image size that
`cursor.next − v` gives). -/
theorem top_room (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) (r : Decoded)
    (hr : decodeValue (descriptorAt m d) m (descriptorAt m d).root
      (if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 then ⟨v, v, formPlace⟩
        else ⟨v, v, formTop⟩) count start
      (if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 then
        v + (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize else 0) (start + count) = .ok r) :
    ∀ w ∈ r.writes, ∀ k, k < w.2.size → v ≤ w.1 + k ∧ w.1 + k < v +
      (if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 then
        (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize else r.next - v) := by
  generalize hD : descriptorAt m d = D at hr ⊢
  have hN : MerkleSeq.AllValid D := hD ▸ allValid_of m d hv
  have hE : D.NoEmptyVector := hD ▸ noEmpty_of m d hv
  have hi : D.root < D.nodesCount := hD ▸ hv.2.2.2.2.2.2.2.1
  obtain ⟨dd, hdd, hwd⟩ : ∃ dd, D.rootDesc = some dd ∧ dd.wellFormed = .ok () := hD ▸ hv.2.2.2.2.2.2.2.2.2.2.1
  have hn : D.node? D.root = some (nodeRec D D.root) := by unfold Descriptor.node?; rw [if_pos hi]; rfl
  obtain ⟨d', used, hd', hdes, _⟩ := decodeValue_value D m _ _ _ _ _ _ r hr
  rw [show D.descOf D.root = some dd from hdd] at hd'
  cases hd'
  rw [Nat.add_sub_cancel_left] at hdes
  intro w hw k hk
  by_cases hs : (nodeRec D D.root).sszSize ≠ 0
  · simp only [hs, if_true, ne_eq, not_false_eq_true] at hr ⊢
    have hres := walkOk_all (m := m) (by omega : start ≤ start + count) hN hE (valueFuel D) D.root
      ⟨v, v, formPlace⟩ count 0 D.fuel ⟨start, v + (nodeRec D D.root).memSize, []⟩ dd hi
      (by unfold needW; dsimp only; rw [if_pos rfl]; exact valueFuel_ge D D.root 1 (by omega))
      (Or.inl rfl) hdd hwd (by simp) (by omega)
    have hdes' : V010.deser dd (dat m start (start + count)) (0 : Nat) count = .ok (r.value, used) := by
      rw [show dat m start (start + count) = bytesAt m start count by simp [dat]]; exact hdes
    rw [hdes'] at hres
    obtain ⟨_, _, _, _, haft⟩ := hres
    unfold After at haft
    rw [if_pos rfl, if_pos hs] at haft
    obtain ⟨_, img, himg, hsize⟩ := haft
    unfold decodeValue at hr
    rw [show D.descOf D.root = some dd from hdd, hn] at hr
    simp only [Nat.add_sub_cancel_left, hdes, if_true, if_pos hs, himg _ (valueFuel_ge D D.root 2 (by omega)),
      Except.ok.injEq] at hr
    rw [← hr] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    dsimp only at hk ⊢
    rw [hsize] at hk
    omega
  · simp only [hs, if_false] at hr ⊢
    have hs0 : (nodeRec D D.root).sszSize = 0 := by simpa using hs
    have hres := walkOk_all (m := m) (by omega : start ≤ start + count) hN hE (valueFuel D) D.root
      ⟨v, v, formTop⟩ count 0 D.fuel ⟨start, 0, []⟩ dd hi
      (by unfold needW; dsimp only; rw [if_neg (by decide)]; exact valueFuel_ge D D.root 0 (by omega))
      (Or.inr ⟨hs0, Or.inr rfl⟩) hdd hwd (by simp) (by omega)
    have hdes' : V010.deser dd (dat m start (start + count)) (0 : Nat) count = .ok (r.value, used) := by
      rw [show dat m start (start + count) = bytesAt m start count by simp [dat]]; exact hdes
    rw [hdes'] at hres
    obtain ⟨_, _, _, _, haft⟩ := hres
    unfold After at haft
    rw [if_neg (show ¬formTop = formPlace by decide)] at haft
    obtain ⟨img, himg, _, _⟩ := haft
    unfold decodeValue at hr
    rw [show D.descOf D.root = some dd from hdd, hn] at hr
    simp only [Nat.add_sub_cancel_left, hdes, show ¬formTop = formPlace by decide, if_false, if_true,
      himg _ (by split <;> exact valueFuel_ge D D.root _ (by omega)), Except.ok.injEq] at hr
    rw [← hr] at hw ⊢
    simp only [List.mem_singleton] at hw
    subst hw
    dsimp only at hk ⊢
    rw [keepHeader_size] at hk
    omega

/-! ## Child calls -/

theorem desc_mono (D : Descriptor) : ∀ (g j : Nat) (d : Desc), D.desc g j = some d → D.desc (g + 1) j = some d
  | 0, _, _, h => by simp [Descriptor.desc] at h
  | g + 1, j, d, h => by
    cases hn : D.node? j with
    | none => simp [Descriptor.desc, hn] at h
    | some n =>
      rw [desc_succ D g j n hn] at h
      rw [desc_succ D (g + 1) j n hn]
      split at h
      · rw [if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption),
          if_pos (by assumption)]; exact h
      split at h
      · rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption),
          if_neg (by assumption), if_pos (by assumption)]; exact h
      rename_i k1 k2 k3 k4 k5 k6
      rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6]
      split at h
      · rename_i k7
        rw [if_pos k7]
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨ed, hed, rfl⟩ := h
        exact ⟨ed, desc_mono D g _ ed hed, rfl⟩
      rename_i k7
      rw [if_neg k7]
      split at h
      · rename_i k8
        rw [if_pos k8]
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨ed, hed, rfl⟩ := h
        exact ⟨ed, desc_mono D g _ ed hed, rfl⟩
      rename_i k8
      rw [if_neg k8]
      split at h
      · rename_i k9
        rw [if_pos k9]
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨fs, hfs, ds, hds, rfl⟩ := h
        refine ⟨fs, hfs, ds, ?_, rfl⟩
        have key : ∀ (l : List TypeField) (out : List Desc), l.mapM (fun f => D.desc g f.node) = some out →
            l.mapM (fun f => D.desc (g + 1) f.node) = some out := by
          intro l
          induction l with
          | nil => intro out h; simpa using h
          | cons f rest ih =>
            intro out h
            obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some _ _ _ _ h
            rw [List.mapM_cons, desc_mono D g _ b hb, ih bs hbs]; rfl
        exact key fs ds hds
      · exact absurd h (by simp)

theorem descOf_of (D : Descriptor) (g j : Nat) (d : Desc) (hg : g ≤ D.fuel) (h : D.desc g j = some d) :
    D.descOf j = some d := by
  unfold Descriptor.descOf
  have key : ∀ k, D.desc (g + k) j = some d := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => rw [← Nat.add_assoc]; exact desc_mono D _ j d ih
  rw [show D.fuel = g + (D.fuel - g) by omega]
  exact key _

/-- The element of a vector or list node of a well-formed type is well formed. -/
theorem elem_wf (D : Descriptor) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) (dd : Desc) (hdd : D.descOf i = some dd)
    (hw : dd.wellFormed = .ok ()) : ∃ ed, D.descOf n.element = some ed ∧ ed.wellFormed = .ok () := by
  have hd2 : D.desc (D.nodesCount + 1) i = some dd := hdd
  rw [desc_succ D D.nodesCount i n hn] at hd2
  have k1 : ¬n.kind = kindUint := by rcases hk with h | h <;> rw [h] <;> decide
  have k2 : ¬n.kind = kindBoolean := by rcases hk with h | h <;> rw [h] <;> decide
  have k3 : ¬n.kind = kindByteVector := by rcases hk with h | h <;> rw [h] <;> decide
  have k4 : ¬n.kind = kindByteList := by rcases hk with h | h <;> rw [h] <;> decide
  have k5 : ¬n.kind = kindBitVector := by rcases hk with h | h <;> rw [h] <;> decide
  have k6 : ¬n.kind = kindBitList := by rcases hk with h | h <;> rw [h] <;> decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6] at hd2
  rcases hk with hk | hk
  · rw [if_pos hk] at hd2
    simp only [Option.map_eq_some_iff] at hd2
    obtain ⟨ed, hed, rfl⟩ := hd2
    exact ⟨ed, descOf_of D _ _ ed (by unfold Descriptor.fuel; omega) hed, (wf_vector hw).2⟩
  · rw [if_neg (by rw [hk]; decide), if_pos hk] at hd2
    simp only [Option.map_eq_some_iff] at hd2
    obtain ⟨ed, hed, rfl⟩ := hd2
    exact ⟨ed, descOf_of D _ _ ed (by unfold Descriptor.fuel; omega) hed, wf_list (wf_lIte_list hw)⟩

/-- Each field of a container node of a well-formed type is well formed. -/
theorem field_wf (D : Descriptor) (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (dd : Desc) (hdd : D.descOf i = some dd) (hw : dd.wellFormed = .ok ()) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) :
    ∀ f ∈ fs, ∃ fd, D.descOf f.node = some fd ∧ fd.wellFormed = .ok () := by
  have hd2 : D.desc (D.nodesCount + 1) i = some dd := hdd
  rw [desc_succ D D.nodesCount i n hn] at hd2
  have ks : ¬n.kind = kindUint ∧ ¬n.kind = kindBoolean ∧ ¬n.kind = kindByteVector ∧ ¬n.kind = kindByteList ∧
      ¬n.kind = kindBitVector ∧ ¬n.kind = kindBitList ∧ ¬n.kind = kindVector ∧ ¬n.kind = kindList := by
    rw [hk]; decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := ks
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_neg k8, if_pos hk] at hd2
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd2
  obtain ⟨fs', hfs', ds, hds, rfl⟩ := hd2
  rw [hfs] at hfs'; cases hfs'
  have hdw := wf_container (wf_cIte_container hw)
  obtain ⟨hl, hget⟩ := option_mapM_spec _ _ ds hds
  intro f hf
  obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
  have hd := hget k hk' (by omega)
  exact ⟨_, descOf_of D _ _ _ (by unfold Descriptor.fuel; omega) hd, hdw _ (List.getElem_mem (by omega))⟩

/-- Labels 20 and 50: an element in place, `cursor.pos` within the encoding. -/
theorem entry_elem_fixed (D : Descriptor) (hN : MerkleSeq.AllValid D) (e i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize ≠ 0)
    (a b : Nat) (st : DState) (hpe : st.pos ≤ e) : WEntry D e n.element ⟨a, b, formPlace⟩ st := by
  obtain ⟨dd, hdd, hw⟩ := hwf
  obtain ⟨en, _, hen, _, _⟩ := node_seq (hN i (MerkleReaders.node_lt hn)) hn hk
  exact ⟨MerkleReaders.node_lt hen, Or.inl rfl, elem_wf D i n hn hk dd hdd hw, hpe, fun _ h => absurd h hes⟩

/-- Label 67: a variable-size element nested at `cursor.next`. -/
theorem entry_elem_nested (D : Descriptor) (hN : MerkleSeq.AllValid D) (e i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (st : DState) (hpe : st.pos ≤ e) : WEntry D e n.element ⟨st.next, st.next, formNested⟩ st := by
  obtain ⟨dd, hdd, hw⟩ := hwf
  obtain ⟨en, _, hen, _, _⟩ := node_seq (hN i (MerkleReaders.node_lt hn)) hn hk
  exact ⟨MerkleReaders.node_lt hen, Or.inr ⟨hes, Or.inl rfl⟩, elem_wf D i n hn hk dd hdd hw, hpe,
    fun h => absurd h (show ¬formNested = formPlace by decide)⟩

/-- Label 30: a variable-size container in place decodes as a nested value at `cursor.next`. -/
theorem entry_cont_part (D : Descriptor) (e i : Nat) (s : SlotRef) (st : DState) (h : WEntry D e i s st)
    (hs : (nodeRec D i).sszSize = 0) : WEntry D e i ⟨st.next, st.next, formNested⟩ st :=
  ⟨h.1, Or.inr ⟨hs, Or.inl rfl⟩, h.2.2.1, h.2.2.2.1, fun h1 => absurd h1 (show ¬formNested = formPlace by decide)⟩

/-- Label 41: a fixed-size field in place at `v + mem_offset`. -/
theorem entry_field_fixed (D : Descriptor) (e i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hN : MerkleSeq.AllValid D) (fs : List TypeField) (hfs : D.fieldsOf n = some fs) (f : TypeField) (hf : f ∈ fs)
    (hfx : (nodeRec D f.node).sszSize ≠ 0) (v : Nat) (st : DState) (hpe : st.pos ≤ e) :
    WEntry D e f.node ⟨v + f.memOffset, v, formPlace⟩ st := by
  obtain ⟨dd, hdd, hw⟩ := hwf
  obtain ⟨n', x, hn', _, _, _, _, _, _, _, _, hcont, _, _, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs', hfs', hfn, _⟩ := hcont hk
  rw [hfs] at hfs'; cases hfs'
  exact ⟨(hfn f hf).2, Or.inl rfl, field_wf D i n hn hk dd hdd hw fs hfs f hf, hpe, fun _ h => absurd h hfx⟩

/-- Label 49: a variable-size field's `PartRef` at `v + mem_offset` lies below the parts,
which start at `v + value_fixed`. -/
theorem entry_field_var (D : Descriptor) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (e i : Nat)
    (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) (f : TypeField) (hf : f ∈ fs) (hfv : (nodeRec D f.node).sszSize = 0)
    (v : Nat) (st : DState) (hpe : st.pos ≤ e) (hnx : v + n.valueFixed ≤ st.next) :
    WEntry D e f.node ⟨v + f.memOffset, v, formPlace⟩ st := by
  obtain ⟨dd, hdd, hw⟩ := hwf
  obtain ⟨n', x, hn', _, _, _, _, _, _, _, _, hcont, _, _, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs', hfs', hfn, _⟩ := hcont hk
  rw [hfs] at hfs'; cases hfs'
  obtain ⟨fs2, hfs2, _, hrec, _, hvar⟩ := EncodeComposes.container_facts D hN i n hn hk
  rw [hfs] at hfs2; cases hfs2
  obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨c, hc, _, _, _⟩ := hrec k hk'
  have hcr := EncodeComposes.nodeRec_of hc
  have hs : n.sszSize = 0 := hvar ⟨k, hk', hfv⟩
  obtain ⟨_, b2, _⟩ := ChildBuild.container_field D hN i n hn hk fs hfs k hk' c hc
  have hfd := field_wf D i n hn hk dd hdd hw fs hfs _ hf
  obtain ⟨fd, hfd1, hfd2⟩ := hfd
  have hc0 : c.sszSize = 0 := by rw [← hcr]; exact hfv
  have h16 := (ChildBuild.var_node D hN hE _ c hc hc0
    (var_kinds hN _ _ _ hfd1 hfd2 c hc hc0)).1
  refine ⟨(hfn _ hf).2, Or.inl rfl, ⟨fd, hfd1, hfd2⟩, hpe, fun _ _ => ?_⟩
  have := b2 hs
  dsimp only
  omega

/-- A call the walk accepts leaves `cursor.pos` within the encoding. -/
theorem pos_le_of_walk (D : Descriptor) (m : Memory) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (e F i : Nat) (s : SlotRef) (scope : Nat) (st st' : DState) (h : WEntry D e i s st)
    (hF : needW D i s ≤ F) (hw : decWalk D m e F i s scope st = .ok st') : st'.pos ≤ e := by
  obtain ⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩ := h
  have hres := walkOk_all (m := m) hpe hN hE F i s scope 0 D.fuel st dd hi hF hform hdd hwd (by simp) (by omega)
  rw [hw] at hres
  cases hv : V010.deser dd (dat m st.pos e) 0 scope with
  | error c => rw [hv] at hres; cases hres
  | ok vp =>
    obtain ⟨val, rel'⟩ := vp
    rw [hv] at hres
    obtain ⟨_, h1, hp1, hl1, _⟩ := hres
    cases h1
    omega

/-- A call in place that the walk accepts does not move `cursor.next` back. -/
theorem next_ge_of_walk (D : Descriptor) (m : Memory) (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (e F i : Nat) (s : SlotRef) (scope : Nat) (st st' : DState) (h : WEntry D e i s st) (hpl : s.form = formPlace)
    (hF : needW D i s ≤ F) (hw : decWalk D m e F i s scope st = .ok st') : st.next ≤ st'.next := by
  obtain ⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩ := h
  have hres := walkOk_all (m := m) hpe hN hE F i s scope 0 D.fuel st dd hi hF hform hdd hwd (by simp) (by omega)
  rw [hw] at hres
  cases hv : V010.deser dd (dat m st.pos e) 0 scope with
  | error c => rw [hv] at hres; cases hres
  | ok vp =>
    obtain ⟨val, rel'⟩ := vp
    rw [hv] at hres
    obtain ⟨_, h1, _, _, haft⟩ := hres
    cases h1
    unfold After at haft
    rw [if_pos hpl] at haft
    split at haft
    · have := haft.1; omega
    · obtain ⟨_, _, hnx, _⟩ := haft
      omega

end Ssz.Proofs.Reference.DecodeEntry
