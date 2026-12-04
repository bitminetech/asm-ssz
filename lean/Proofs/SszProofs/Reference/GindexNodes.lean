import SszReference.Layout.Descriptor

/-!
Facts about a node of a valid descriptor that the gindex bridge needs, for the progressive
nodes of EIP-7916 and EIP-7495 (a node with `chunks` = `SSZ_CHUNKS_SPINE`): its kind, the EthLib
type it describes, and the bound on every other node's `chunks`.
-/
namespace Ssz.Proofs.Reference.GindexNodes

open Ssz.Layout EthLib.Serialization.Ssz

theorem spine_shape {D : Descriptor} {i : Nat} {n : TypeNode} (hv : D.NodeValid i) (hn : D.node? i = some n)
    (hs : n.chunks = chunksSpine) :
    (n.kind = kindList ∧ n.length = 2 ^ 64 - 1) ∨ (n.kind = kindBitList ∧ n.length = 2 ^ 64 - 8) ∨
      n.kind = kindContainer := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, _, ha, _, _⟩ := hv
  rw [hn] at hn'; cases hn'
  exact ha hs

theorem bounded_chunks {D : Descriptor} {i : Nat} {n : TypeNode} (hv : D.NodeValid i) (hn : D.node? i = some n)
    (hs : n.chunks ≠ chunksSpine) : n.chunks ≤ 2 ^ 63 := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, _, _, hb, _⟩ := hv
  rw [hn] at hn'; cases hn'
  exact hb hs

/-- A node that is not a list, a bit list or a container is not progressive. -/
theorem ne_spine_of_kind {D : Descriptor} {i : Nat} {n : TypeNode} (hv : D.NodeValid i) (hn : D.node? i = some n)
    (h1 : n.kind ≠ kindList) (h2 : n.kind ≠ kindBitList) (h3 : n.kind ≠ kindContainer) :
    n.chunks ≠ chunksSpine := by
  intro hs
  rcases spine_shape hv hn hs with ⟨h, _⟩ | ⟨h, _⟩ | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem positions_valid {D : Descriptor} {i : Nat} {n : TypeNode} (hv : D.NodeValid i) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hs : n.chunks = chunksSpine) (fs : List TypeField)
    (hfs : D.fieldsOf n = some fs) : PositionsValid (fs.map TypeField.position) := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, _, _, _, hc⟩ := hv
  rw [hn] at hn'; cases hn'
  exact hc hk hs fs hfs

theorem desc_list_spine (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindList) (hs : n.chunks = chunksSpine) (d : Desc) (hd : D.desc (g + 1) i = some d) :
    ∃ ed, D.desc g n.element = some ed ∧ d = .progressiveList ed none := by
  unfold Descriptor.desc at hd
  cases he : D.desc g n.element with
  | none => simp [hn, hk, hs, he, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  | some ed =>
    simp [hn, hk, hs, he, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
    exact ⟨ed, rfl, by first | exact hd.symm | exact hd⟩

theorem desc_list_bounded (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindList) (hs : n.chunks ≠ chunksSpine) (d : Desc) (hd : D.desc (g + 1) i = some d) :
    ∃ ed, D.desc g n.element = some ed ∧ d = .list ed n.length := by
  unfold Descriptor.desc at hd
  cases he : D.desc g n.element with
  | none => simp [hn, hk, hs, he, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  | some ed =>
    simp [hn, hk, hs, he, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
    exact ⟨ed, rfl, by first | exact hd.symm | exact hd⟩

theorem desc_bitList_spine (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitList) (hs : n.chunks = chunksSpine) (d : Desc) (hd : D.desc (g + 1) i = some d) :
    d = .progressiveBitList none := by
  unfold Descriptor.desc at hd
  simp [hn, hk, hs, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  exact hd.symm

theorem desc_bitList_bounded (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitList) (hs : n.chunks ≠ chunksSpine) (d : Desc) (hd : D.desc (g + 1) i = some d) :
    d = .bitList n.length := by
  unfold Descriptor.desc at hd
  simp [hn, hk, hs, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  exact hd.symm

theorem desc_container_spine (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hs : n.chunks = chunksSpine) (d : Desc) (hd : D.desc (g + 1) i = some d) :
    ∃ fs ds, D.fieldsOf n = some fs ∧ fs.mapM (fun f => D.desc g f.node) = some ds ∧
      d = .progressiveContainer (Ssz.Reference.activeBits (fs.map TypeField.position)) (fieldNames n.length) ds := by
  unfold Descriptor.desc at hd
  cases hf : D.fieldsOf n with
  | none => simp [hn, hk, hs, hf, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  | some fs =>
    cases hm : fs.mapM (fun f => D.desc g f.node) with
    | none => simp [hn, hk, hs, hf, hm, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
    | some ds =>
      simp [hn, hk, hs, hf, hm, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
      exact ⟨fs, ds, rfl, hm, by first | exact hd.symm | exact hd⟩

theorem desc_container_bounded (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hs : n.chunks ≠ chunksSpine) (d : Desc) (hd : D.desc (g + 1) i = some d) :
    ∃ fs ds, D.fieldsOf n = some fs ∧ fs.mapM (fun f => D.desc g f.node) = some ds ∧
      d = .container (fieldNames n.length) ds := by
  unfold Descriptor.desc at hd
  cases hf : D.fieldsOf n with
  | none => simp [hn, hk, hs, hf, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  | some fs =>
    cases hm : fs.mapM (fun f => D.desc g f.node) with
    | none => simp [hn, hk, hs, hf, hm, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
    | some ds =>
      simp [hn, hk, hs, hf, hm, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
      exact ⟨fs, ds, rfl, hm, by first | exact hd.symm | exact hd⟩

/-! ## The shapes with no progressive form -/

theorem desc_uint (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindUint) (d : Desc) (hd : D.desc (g + 1) i = some d) : d = .uint n.length := by
  unfold Descriptor.desc at hd
  simp [hn, hk, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  exact hd.symm

theorem desc_bool (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBoolean) (d : Desc) (hd : D.desc (g + 1) i = some d) : d = .bool := by
  unfold Descriptor.desc at hd
  simp [hn, hk, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  exact hd.symm

theorem desc_byteVector (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindByteVector) (d : Desc) (hd : D.desc (g + 1) i = some d) : d = .byteVector n.length := by
  unfold Descriptor.desc at hd
  simp [hn, hk, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  exact hd.symm

theorem desc_byteList (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindByteList) (d : Desc) (hd : D.desc (g + 1) i = some d) : d = .byteList n.length := by
  unfold Descriptor.desc at hd
  simp [hn, hk, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  exact hd.symm

theorem desc_bitVector (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitVector) (d : Desc) (hd : D.desc (g + 1) i = some d) : d = .bitVector n.length := by
  unfold Descriptor.desc at hd
  simp [hn, hk, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  exact hd.symm

theorem desc_vector (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector) (d : Desc) (hd : D.desc (g + 1) i = some d) :
    ∃ ed, D.desc g n.element = some ed ∧ d = .vector ed n.length := by
  unfold Descriptor.desc at hd
  cases he : D.desc g n.element with
  | none => simp [hn, hk, he, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
  | some ed =>
    simp [hn, hk, he, kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList,
    kindVector, kindList, kindContainer] at hd
    exact ⟨ed, rfl, by first | exact hd.symm | exact hd⟩

/-- A node with a kind outside 1 to 9 describes no type. -/
theorem desc_other (D : Descriptor) (g i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (h1 : n.kind ≠ kindUint) (h2 : n.kind ≠ kindBoolean) (h3 : n.kind ≠ kindByteVector)
    (h4 : n.kind ≠ kindByteList) (h5 : n.kind ≠ kindBitVector) (h6 : n.kind ≠ kindBitList)
    (h7 : n.kind ≠ kindVector) (h8 : n.kind ≠ kindList) (h9 : n.kind ≠ kindContainer) (d : Desc)
    (hd : D.desc (g + 1) i = some d) : False := by
  unfold Descriptor.desc at hd
  simp [hn, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hd

end Ssz.Proofs.Reference.GindexNodes

