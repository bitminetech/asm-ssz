import SszProofs.Reference.MerkleLevels

/-!
The value readers of `Layout.Value` unfolded one step, and the facts they give.
-/
namespace Ssz.Proofs.Reference.MerkleReaders

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

theorem node_lt {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : i < D.nodesCount := by
  unfold Descriptor.node? at hn
  split at hn
  · assumption
  · cases hn

theorem readFixed_succ (D : Descriptor) (m : Memory) (r i p : Nat) (n : TypeNode) (hn : D.node? i = some n) :
    readFixed D m (r + 1) i p =
      if n.sszSize = 0 then none
      else if n.kind = kindUint then some (.uint (readLE m p n.length))
      else if n.kind = kindBoolean then
        (if byteAt m p = 0 then some (.bool false) else if byteAt m p = 1 then some (.bool true) else none)
      else if n.kind = kindByteVector then some (.bytes (bytesAt m p n.length))
      else if n.kind = kindBitVector then
        (if paddingClear (bytesAt m p ((n.length + 7) / 8)) n.length then
          some (.bits (bitsOf (bytesAt m p ((n.length + 7) / 8)) n.length)) else none)
      else if n.kind = kindVector then
        (D.node? n.element).bind fun e =>
          ((List.range n.length).mapM fun k => readFixed D m r n.element (p + k * e.memSize)).map .seq
      else if n.kind = kindContainer then
        (D.fieldsOf n).bind fun fs => (fs.mapM fun f => readFixed D m r f.node (p + f.memOffset)).map .seq
      else none := by
  rw [readFixed, hn]
  simp only [Option.bind_some, bind, pure]
  split; · rfl
  split; · rfl
  split
  · split <;> (try split) <;> rfl
  split; · rfl
  split
  · split <;> rfl
  split
  · cases D.node? n.element with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      cases (List.range n.length).mapM (fun k => readFixed D m r n.element (p + k * e.memSize)) <;> rfl
  split
  · cases D.fieldsOf n with
    | none => rfl
    | some fs =>
      simp only [Option.bind_some]
      cases fs.mapM (fun f => readFixed D m r f.node (p + f.memOffset)) <;> rfl
  · rfl

theorem readFixed_node (D : Descriptor) (m : Memory) (r j q : Nat) (v : Value)
    (h : readFixed D m r j q = some v) : ∃ en, D.node? j = some en ∧ en.sszSize ≠ 0 := by
  cases r with
  | zero => simp [readFixed] at h
  | succ r =>
    cases hn : D.node? j with
    | none => rw [readFixed, hn] at h; cases h
    | some en =>
      refine ⟨en, rfl, ?_⟩
      intro h0
      rw [readFixed_succ D m r j q en hn, if_pos h0] at h
      cases h

/-- A basic element: its serialization is its bytes in memory. -/
theorem basic_read (D : Descriptor) (m : Memory) (hN : ∀ j, j < D.nodesCount → D.NodeValid j)
    (r g j q : Nat) (en : TypeNode) (v : Value) (ed : Desc) (hn : D.node? j = some en)
    (hb : Descriptor.isBasicKind en.kind = true) (hr : readFixed D m r j q = some v)
    (hd : D.desc g j = some ed) :
    EthLib.Serialization.Ssz.serialize ed v = .ok (bytesAt m q en.sszSize) ∧ en.memSize = en.sszSize ∧
      ed.itemLength = en.sszSize ∧ ed.isBasic = true ∧ en.sszSize ≠ 0 := by
  have hv := hN j (node_lt hn)
  cases r with
  | zero => simp [readFixed] at hr
  | succ r =>
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g j en hn] at hd
  rw [readFixed_succ D m r j q en hn] at hr
  by_cases hu : en.kind = kindUint
  · obtain ⟨hs, hm, _, _, _⟩ := node_uint hv hn hu
    rw [if_pos hu] at hd
    cases hd
    rw [if_neg (by omega), if_pos hu] at hr
    cases hr
    refine ⟨?_, by omega, by simp [Desc.itemLength, hs], rfl, by omega⟩
    rw [hs]; exact MerklePacked.serialize_uint m q en.length
  · have hk : en.kind = kindBoolean := by
      simp [Descriptor.isBasicKind] at hb; rcases hb with hb | hb
      · exact absurd hb hu
      · exact hb
    obtain ⟨hs, hm, _⟩ := node_bool hv hn hk
    rw [if_neg hu, if_pos hk] at hd
    cases hd
    rw [if_neg (by omega), if_neg hu, if_pos hk] at hr
    refine ⟨?_, by omega, by simp [Desc.itemLength, hs], rfl, by omega⟩
    rw [hs]
    by_cases h0 : byteAt m q = 0
    · rw [if_pos h0] at hr; cases hr
      exact MerklePacked.serialize_bool m q false (by simp [h0])
    · rw [if_neg h0] at hr
      by_cases h1 : byteAt m q = 1
      · rw [if_pos h1] at hr; cases hr
        exact MerklePacked.serialize_bool m q true (by simp [h1])
      · rw [if_neg h1] at hr; cases hr

end Ssz.Proofs.Reference.MerkleReaders
