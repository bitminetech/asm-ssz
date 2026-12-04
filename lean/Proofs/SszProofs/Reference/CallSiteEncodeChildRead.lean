import SszProofs.Reference.CallSiteEncodeChildKids

/-!
Call-site lemmas, part 7g: the children of a value that a reader reads and EthLib
encodes. For each parent read that leads to recursive calls, each child is read one
level of fuel down, its EthLib type is the parent's element or field type, and EthLib
encodes it (the parent's encoding is built from the children's encodings):
- `fixed_vector_kids`: the elements of a fixed-size vector in place;
- `fixed_container_kids`: the fields of a fixed-size container in place;
- `part_elem_kids`: the elements of a list or vector in a part, in place or nested;
- `var_field_kids`: the fields of a container with a size header, in place or a
  `PartRef` whose part lies inside the container's bytes.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleBase
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerklePart
  EthLib.Serialization.Ssz

section
variable {D : Descriptor} {m : Memory}

theorem fixed_vector_kids {r g i p : Nat} {n : TypeNode} {x : Value} {d : Desc} {bytes : ByteArray}
    (hn : D.node? i = some n) (hk : n.kind = kindVector)
    (hr : readFixed D m (r + 1) i p = some x) (hd : D.desc (g + 1) i = some d)
    (hser : EthLib.Serialization.Ssz.serialize d x = .ok bytes) :
    ∀ k, k < n.length → ∃ y ed cb, readFixed D m r n.element (p + k * (nodeRec D n.element).memSize) = some y ∧
      D.desc g n.element = some ed ∧ EthLib.Serialization.Ssz.serialize ed y = .ok cb := by
  intro k hkl
  obtain ⟨kb, ku, kbv, kbl, kbt, kbtl⟩ := ChildBuild.kind_ne_basic (Or.inl hk)
  rw [readFixed_succ D m r i p n hn] at hr
  split at hr; · cases hr
  try (rw [if_neg ku, if_neg kb, if_neg kbv, if_neg kbt, if_pos hk] at hr)
  cases hen : D.node? n.element with
  | none => rw [hen] at hr; cases hr
  | some en =>
  rw [hen, Option.bind_some, Option.map_eq_some_iff] at hr
  obtain ⟨vs, hvs, rfl⟩ := hr
  rw [desc_succ D g i n hn, if_neg ku, if_neg kb, if_neg kbv, if_neg kbl, if_neg kbt, if_neg kbtl, if_pos hk,
    Option.map_eq_some_iff] at hd
  obtain ⟨ed, hed, rfl⟩ := hd
  obtain ⟨parts, hpe, _⟩ := EncodeComposes.ser_vector _ _ _ _ hser
  obtain ⟨hpl, hpget⟩ := EncodeComposes.serializeEach_inv _ _ _ hpe
  obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
  simp only [List.length_range] at hvl
  have hrk := hvget k (by simpa using hkl) (by omega)
  simp only [List.getElem_range] at hrk
  exact ⟨vs[k], ed, parts[k], by rw [EncodeComposes.nodeRec_of hen]; exact hrk, hed, hpget k (by omega) (by omega)⟩

theorem fixed_container_kids {r g i p : Nat} {n : TypeNode} {x : Value} {d : Desc} {bytes : ByteArray}
    (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hr : readFixed D m (r + 1) i p = some x) (hd : D.desc (g + 1) i = some d)
    (hser : EthLib.Serialization.Ssz.serialize d x = .ok bytes) :
    ∃ fs, D.fieldsOf n = some fs ∧ ∀ k (h : k < fs.length), ∃ y dk cb,
      readFixed D m r fs[k].node (p + fs[k].memOffset) = some y ∧ D.desc g fs[k].node = some dk ∧
        EthLib.Serialization.Ssz.serialize dk y = .ok cb := by
  obtain ⟨kb, ku, kbv, kbl, kbt, kbtl⟩ := ChildBuild.kind_ne_basic (Or.inr (Or.inr hk))
  have kv : n.kind ≠ kindVector := by rw [hk]; decide
  have kl : n.kind ≠ kindList := by rw [hk]; decide
  rw [readFixed_succ D m r i p n hn] at hr
  split at hr; · cases hr
  try (rw [if_neg ku, if_neg kb, if_neg kbv, if_neg kbt, if_neg kv, if_pos hk] at hr)
  cases hfs : D.fieldsOf n with
  | none => rw [hfs] at hr; cases hr
  | some fs =>
  rw [hfs, Option.bind_some, Option.map_eq_some_iff] at hr
  obtain ⟨vs, hvs, rfl⟩ := hr
  rw [desc_succ D g i n hn, if_neg ku, if_neg kb, if_neg kbv, if_neg kbl, if_neg kbt, if_neg kbtl, if_neg kv,
    if_neg kl, if_pos hk, hfs, Option.bind_some, Option.map_eq_some_iff] at hd
  obtain ⟨ds, hds, rfl⟩ := hd
  obtain ⟨parts, hpf, _⟩ := EncodeComposes.ser_container _ _ _ _ hser
  obtain ⟨hpl, hdl, hpget⟩ := EncodeComposes.serializeFields_inv _ _ _ hpf
  obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
  obtain ⟨hdl', hdget⟩ := option_mapM_spec _ _ ds hds
  refine ⟨fs, rfl, fun k h => ⟨vs[k]'(by omega), ds[k]'(by omega), parts[k]'(by omega), hvget k h _, hdget k h _,
    hpget k (by omega) (by omega) (by omega)⟩⟩

theorem part_elem_kids {r g i a cap cnt : Nat} {n : TypeNode} {x : Value} {d : Desc} {bytes : ByteArray}
    (hn : D.node? i = some n) (hk : n.kind = kindList ∨ n.kind = kindVector)
    (hr : readPart D m (r + 1) i a cap cnt = some x) (hd : D.desc (g + 1) i = some d)
    (hser : EthLib.Serialization.Ssz.serialize d x = .ok bytes) :
    ∃ ed, D.desc g n.element = some ed ∧ ∀ k, k < cnt → ∃ y cb, EthLib.Serialization.Ssz.serialize ed y = .ok cb ∧
      ((nodeRec D n.element).sszSize ≠ 0 →
        readFixed D m r n.element (a + k * (nodeRec D n.element).memSize) = some y) ∧
      ((nodeRec D n.element).sszSize = 0 → ∃ r', r' < r ∧
        readVar D m r' n.element (walkFrom m k a) (u64At m (walkFrom m k a)) = some y ∧
          (nodeRec D n.element).valueFixed ≤ u64At m (walkFrom m k a)) := by
  obtain ⟨kb, ku, kbv, kbl, kbt, kbtl⟩ := ChildBuild.kind_ne_basic (hk.elim (fun h => Or.inr (Or.inl h)) Or.inl)
  rw [readPart_succ D m r i a cap cnt n hn] at hr
  split at hr; · cases hr
  try (rw [if_neg kbl, if_neg kbtl, if_pos hk] at hr)
  rw [desc_succ D g i n hn, if_neg ku, if_neg kb, if_neg kbv, if_neg kbl, if_neg kbt, if_neg kbtl] at hd
  have hdd : ∃ ed, D.desc g n.element = some ed ∧ (d = .list ed n.length ∨ d = .vector ed n.length) := by
    rcases hk with h | h
    · rw [if_neg (by rw [h]; decide), if_pos h, Option.map_eq_some_iff] at hd
      obtain ⟨ed, hed, rfl⟩ := hd
      exact ⟨ed, hed, Or.inl rfl⟩
    · rw [if_pos h, Option.map_eq_some_iff] at hd
      obtain ⟨ed, hed, rfl⟩ := hd
      exact ⟨ed, hed, Or.inr rfl⟩
  obtain ⟨ed, hed, hdk⟩ := hdd
  have hsq : ∀ vs : List Value, EthLib.Serialization.Ssz.serialize d (.seq vs) = .ok bytes →
      ∃ parts : List ByteArray, parts.length = vs.length ∧ ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length),
        EthLib.Serialization.Ssz.serialize ed vs[k] = .ok parts[k] := by
    intro vs h
    have : ∃ parts, serializeEach ed vs = .ok parts := by
      rcases hdk with rfl | rfl
      · obtain ⟨parts, hp, _⟩ := EncodeComposes.ser_list _ _ _ _ h; exact ⟨parts, hp⟩
      · obtain ⟨parts, hp, _⟩ := EncodeComposes.ser_vector _ _ _ _ h; exact ⟨parts, hp⟩
    obtain ⟨parts, hp⟩ := this
    exact ⟨parts, EncodeComposes.serializeEach_inv _ _ _ hp⟩
  refine ⟨ed, hed, ?_⟩
  intro k hkc
  cases hen : D.node? n.element with
  | none => rw [hen] at hr; cases hr
  | some en =>
  have hre : nodeRec D n.element = en := EncodeComposes.nodeRec_of hen
  rw [hen, Option.bind_some] at hr
  split at hr; · cases hr
  split at hr; · cases hr
  rw [hre]
  split at hr
  · rename_i hes
    split at hr
    rotate_left; · cases hr
    rw [Option.map_eq_some_iff] at hr
    obtain ⟨vs, hvs, rfl⟩ := hr
    obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
    simp only [List.length_range] at hvl
    obtain ⟨parts, hpl, hpget⟩ := hsq vs hser
    have hrk := hvget k (by simpa using hkc) (by omega)
    simp only [List.getElem_range] at hrk
    exact ⟨vs[k], parts[k]'(by omega), hpget k (by omega) (by omega), fun _ => hrk, fun h0 => absurd h0 hes⟩
  · rename_i hes
    rw [Option.map_eq_some_iff] at hr
    obtain ⟨vs, hvs, rfl⟩ := hr
    obtain ⟨hvl, hget⟩ := seq_get D m cnt r n.element a cap vs hvs
    obtain ⟨parts, hpl, hpget⟩ := hsq vs hser
    obtain ⟨r', hr', cap', hy⟩ := hget k (by omega)
    obtain ⟨r'', n', hr'', hn', _, _, hvf, _, hvar⟩ := ChildRead.nested_facts D m _ _ _ _ _ _ hy
    rw [hen] at hn'; cases hn'
    exact ⟨vs[k], parts[k]'(by omega), hpget k (by omega) (by omega), fun h0 => absurd (by omega) h0,
      fun _ => ⟨r'', by omega, hvar, hvf⟩⟩

theorem var_field_kids {r g i v s : Nat} {n : TypeNode} {x : Value} {d : Desc} {bytes : ByteArray}
    (hn : D.node? i = some n) (hco : n.kind = kindContainer)
    (hr : readVar D m (r + 1) i v s = some x) (hd : D.desc (g + 1) i = some d)
    (hser : EthLib.Serialization.Ssz.serialize d x = .ok bytes) (hfit : v + s < 2 ^ 64) :
    ∃ fs, D.fieldsOf n = some fs ∧ ∀ k (h : k < fs.length), ∃ y dk cb,
      D.desc g fs[k].node = some dk ∧ EthLib.Serialization.Ssz.serialize dk y = .ok cb ∧
      ((nodeRec D fs[k].node).sszSize ≠ 0 → readFixed D m r fs[k].node (v + fs[k].memOffset) = some y) ∧
      ((nodeRec D fs[k].node).sszSize = 0 → ∃ cap, cap ≤ 2 ^ 64 - (v + partOffset m (v + fs[k].memOffset)) ∧
        readPart D m r fs[k].node (v + partOffset m (v + fs[k].memOffset)) cap (partCount m (v + fs[k].memOffset)) =
          some y) := by
  rw [readVar, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr; · cases hr
  try (rw [if_pos hco] at hr)
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hr
  obtain ⟨fs, hfs, pl, hparts, caps, hcaps, vs, hvs, rfl⟩ := hr
  obtain ⟨kb, ku, kbv, kbl, kbt, kbtl⟩ := ChildBuild.kind_ne_basic (Or.inr (Or.inr hco))
  have kv : n.kind ≠ kindVector := by rw [hco]; decide
  have kl : n.kind ≠ kindList := by rw [hco]; decide
  rw [desc_succ D g i n hn, if_neg ku, if_neg kb, if_neg kbv, if_neg kbl, if_neg kbt, if_neg kbtl, if_neg kv,
    if_neg kl, if_pos hco, hfs, Option.bind_some, Option.map_eq_some_iff] at hd
  obtain ⟨ds, hds, rfl⟩ := hd
  obtain ⟨parts, hpf, _⟩ := EncodeComposes.ser_container _ _ _ _ hser
  obtain ⟨hpl, hdl, hpget⟩ := EncodeComposes.serializeFields_inv _ _ _ hpf
  obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
  obtain ⟨hdl', hdget⟩ := option_mapM_spec _ _ ds hds
  simp only [List.length_zip, List.length_range, Nat.min_self] at hvl
  refine ⟨fs, hfs, fun k hkf => ?_⟩
  have hG := hvget k (by simp; omega) (by omega)
  simp only [List.getElem_zip, List.getElem_range] at hG
  refine ⟨vs[k]'(by omega), ds[k]'(by omega), parts[k]'(by omega), hdget k hkf _,
    hpget k (by omega) (by omega) (by omega), ?_⟩
  cases hc : D.node? fs[k].node with
  | none => rw [hc] at hG; cases hG
  | some c =>
  rw [hc, Option.bind_some] at hG
  rw [EncodeComposes.nodeRec_of hc]
  by_cases hcs : c.sszSize ≠ 0
  · rw [if_pos hcs] at hG
    exact ⟨fun _ => hG, fun h0 => absurd h0 hcs⟩
  refine ⟨fun h0 => absurd h0 hcs, fun _ => ?_⟩
  rw [if_neg hcs] at hG
  simp only [Option.bind_eq_some_iff] at hG
  obtain ⟨z, hz, hrp⟩ := hG
  obtain ⟨zk, zo, zc, zcap⟩ := z
  simp only at hrp
  have hzk : zk = k := by simpa using List.find?_some hz
  have hbd := ChildSlot.partCapacities_bound _ _ _ _ hcaps _ (List.mem_of_find?_eq_some hz)
  obtain ⟨y, hy, hzy1, hzy2, hzy3⟩ := MerkleVar.partCapacities_mem _ _ _ _ hcaps _ (List.mem_of_find?_eq_some hz)
  obtain ⟨xx, hxx, hpx⟩ := MerkleVar.filterMapM_mem _ _ _ hparts y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxx
  simp only [List.getElem_zip, List.getElem_range] at hpx
  have hj' : j < fs.length := by simpa using hj
  cases hcj : D.node? (fs[j]'hj').node with
  | none => simp [hcj] at hpx
  | some cj =>
  simp only [hcj, Option.bind_some] at hpx
  split at hpx
  rotate_left; · cases hpx
  simp only [Option.some.injEq] at hpx
  subst hpx
  simp only at hzy1 hzy2 hzy3
  have hjk : j = k := by omega
  subst hjk
  rw [hzy2, hzy3] at hrp
  simp only at hbd
  rw [hzy2] at hbd
  obtain ⟨_, hbs⟩ := hbd
  exact ⟨zcap, by omega, hrp⟩

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
