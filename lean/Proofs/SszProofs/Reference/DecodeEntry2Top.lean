import SszProofs.Reference.DecodeEntry2
import SszProofs.Reference.DecodeScope

/-!
The decode contracts meet `CallOk` (`DecodeEntry2`), the no-wrap bounds of every call,
and the agreement with the unchanged EthLib decoder.

- `callOk_of_entry`: the `ssz_decode_value` entry gives `CallOk` for its call, with
  `pos0 = cursor.pos`, and the descriptor facts.
- `top_callOk`, `callOk_of_deserialize`, `callOk_of_deserializeSize`: the `DE_TOP` call of
  `ssz_deserialize` (both passes, any value start) and of `ssz_deserialize_size` meets
  `CallOk`, with `pos0` the start of the encoding.
- `call_nowrap`: every `CallOk` call computes W1 to W4 below 2^64. With `oWalk_eq` every
  call the walk makes is a `CallOk` call, and `child_bounds` gives the new conjuncts of
  the `ssz_decode_value` entry for each child call.
- `deserialize_agrees_ethlib`, `deserializeSize_agrees_ethlib`: under the entry the
  encoding is shorter than 2^32 bytes, so the contract reference accepts exactly when
  EthLib `deserialize` accepts, with the same value.
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2 Ssz.Proofs.Reference.TopComposes

/-! ## Entries -/

theorem ite_le2 (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 2 := by split <;> omega

/-- A node's `ssz_size` is a u64. -/
theorem ssz_lt (D : Descriptor) (j : Nat) : (nodeRec D j).sszSize < 2 ^ 64 := MerkleWalkBounds.u64At_lt _ _

/-- `ssz_decode_value`: the contract entry gives `CallOk` for the call, the cursor's start
being `pos0`, and the descriptor facts. -/
theorem callOk_of_entry (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (w : List (Nat × ByteArray)) :
    let D := Contract.DecodeValue.D m a
    CallOk D (Contract.DecodeValue.endAddr m a) (Contract.DecodeValue.pos m a) (valueFuel D)
        (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, w⟩ ∧
      MerkleSeq.AllValid D ∧ D.NoEmptyVector := by
  intro D
  have hW := wentry_of_entry m a he w
  obtain ⟨⟨hdv, _⟩, hnode, _, _, _, _, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  have hsc : Contract.DecodeValue.scope m a < 2 ^ 64 := MerkleWalkBounds.u64At_lt _ _
  refine ⟨⟨⟨hW, Nat.le_refl _, by omega, hend, Or.inl hsc⟩, ?_⟩, allValid_of m _ hdv, noEmpty_of m _ hdv⟩
  unfold needW
  exact valueFuel_ge _ _ _ (ite_le2 _)

/-- `DE_TOP` for the encoding of `count` bytes (a u64) at `start` with `start + count ≤ 2^56`,
any value start `v` (0 in a measure pass). -/
theorem top_callOk (m : Memory) (d v start count : Nat) (hv : DescriptorValid m d) (hc : count < 2 ^ 64)
    (hend : start + count ≤ 2 ^ 56) :
    let D := descriptorAt m d
    let n := nodeRec D D.root
    CallOk D (start + count) start (valueFuel D) D.root
      (if n.sszSize ≠ 0 then ⟨v, v, formPlace⟩ else ⟨v, v, formTop⟩) count
      ⟨start, if n.sszSize ≠ 0 then v + n.memSize else 0, []⟩ := by
  intro D n
  refine ⟨⟨top_entry m d v start count hv, Nat.le_refl _, by omega, hend, Or.inl hc⟩, ?_⟩
  unfold needW
  exact valueFuel_ge _ _ _ (ite_le2 _)

/-- `ssz_deserialize`: both `DE_TOP` calls (measure at 0, write at `value`) meet `CallOk`. -/
theorem callOk_of_deserialize (m : Memory) (a : Contract.Deserialize.Args) (he : Contract.Deserialize.entry m a)
    (v : Nat) :
    let D := descriptorAt m a.type
    let n := nodeRec D D.root
    let start := a.serialized + byteListOffset m a.serialized
    let count := byteListCount m a.serialized
    CallOk D (start + count) start (valueFuel D) D.root
        (if n.sszSize ≠ 0 then ⟨v, v, formPlace⟩ else ⟨v, v, formTop⟩) count
        ⟨start, if n.sszSize ≠ 0 then v + n.memSize else 0, []⟩ ∧
      MerkleSeq.AllValid D ∧ D.NoEmptyVector := by
  intro D n start count
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  exact ⟨top_callOk m a.type v start count hdv (MerkleWalkBounds.u64At_lt _ _) hend, allValid_of m _ hdv, noEmpty_of m _ hdv⟩

/-- `ssz_deserialize_size`: its `DE_TOP` call (value start 0) meets `CallOk`. -/
theorem callOk_of_deserializeSize (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) :
    let D := descriptorAt m a.type
    let n := nodeRec D D.root
    let start := a.serialized + byteListOffset m a.serialized
    let count := byteListCount m a.serialized
    CallOk D (start + count) start (valueFuel D) D.root
        (if n.sszSize ≠ 0 then ⟨0, 0, formPlace⟩ else ⟨0, 0, formTop⟩) count
        ⟨start, if n.sszSize ≠ 0 then 0 + n.memSize else 0, []⟩ ∧
      MerkleSeq.AllValid D ∧ D.NoEmptyVector := by
  intro D n start count
  obtain ⟨hdv, _, _, _, _, _, _, _, _, _, hend, _⟩ := he
  exact ⟨top_callOk m a.type 0 start count hdv (MerkleWalkBounds.u64At_lt _ _) hend, allValid_of m _ hdv, noEmpty_of m _ hdv⟩

/-! ## Every call: the entry bounds and the compare places -/

/-- A `CallOk` call (so every call the walk makes, `oWalk_eq`) meets the bounds of the
`ssz_decode_value` entry for its own cursor: `cursor.pos ≤ ctx.end ≤ 2^56`, and its scope
is a u64. -/
theorem child_bounds {D : Descriptor} {e pos0 F i : Nat} {s : SlotRef} {scope : Nat} {st : DState}
    (h : CallOk D e pos0 F i s scope st) : st.pos ≤ e ∧ e ≤ 2 ^ 56 ∧ scope < 2 ^ 64 := by
  obtain ⟨⟨⟨_, _, _, hpe, _⟩, _, _, hb2, hsc⟩, _⟩ := h
  refine ⟨hpe, hb2, ?_⟩
  rcases hsc with h | h
  · exact h
  · rw [h]; exact ssz_lt D i

/-- The compare places of a `CallOk` call of node `i`, from its `cursor.pos`. The assembly
compares a length with `ctx.end − cursor.pos`; the walk's check is the same, and after a
check passed the sum is below 2^64:
- label 10: `ssz_size`, then `pos + ssz_size`;
- labels 31, 33: the scope, then `pos + scope`, ROUND8 of the scope and the bit count;
- labels 45, 62: `pos + 4` (for every later `pos ≤ ctx.end` too, `offset4_nowrap`);
- label 60: the scope against `4 × length` as `scope / 4` against `length`, then
  `4 × length` and `pos + 4 × length`;
- label 50: `mem_size × count` with `count = scope / ssz_size` of a fixed-size element is
  at most 8 times the scope. -/
theorem call_nowrap {D : Descriptor} (hN : MerkleSeq.AllValid D) {e pos0 F i : Nat}
    {s : SlotRef} {scope : Nat} {st : DState} (h : CallOk D e pos0 F i s scope st) :
    ((e < st.pos + (nodeRec D i).sszSize ↔ e - st.pos < (nodeRec D i).sszSize) ∧
      (¬e < st.pos + (nodeRec D i).sszSize → st.pos + (nodeRec D i).sszSize < 2 ^ 64)) ∧
    ((e < st.pos + scope ↔ e - st.pos < scope) ∧
      (¬e < st.pos + scope → st.pos + scope < 2 ^ 64 ∧ scope + 7 < 2 ^ 64 ∧
        ∀ d, d < 8 → 8 * (scope - 1) < 2 ^ 64 ∧ d + 8 * (scope - 1) + 7 < 2 ^ 64)) ∧
    st.pos + 4 < 2 ^ 64 ∧
    ((scope < 4 * (nodeRec D i).length ↔ scope / 4 < (nodeRec D i).length) ∧
      (¬scope < 4 * (nodeRec D i).length → 4 * (nodeRec D i).length < 2 ^ 64 ∧
        (e < st.pos + 4 * (nodeRec D i).length ↔ e - st.pos < 4 * (nodeRec D i).length) ∧
        (¬e < st.pos + 4 * (nodeRec D i).length → st.pos + 4 * (nodeRec D i).length < 2 ^ 64))) ∧
    (((nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList) →
      (nodeRec D (nodeRec D i).element).sszSize ≠ 0 →
      (nodeRec D (nodeRec D i).element).memSize * (scope / (nodeRec D (nodeRec D i).element).sszSize) ≤
        8 * scope) := by
  obtain ⟨hpe, he, hsc⟩ := child_bounds h
  have hi : i < D.nodesCount := h.1.1.1
  have hn := node_of_lt hi
  refine ⟨⟨cmp_left _ _ _ hpe, label10_fits _ _ _ he⟩,
    ⟨cmp_left _ _ _ hpe, fun h1 => ⟨(label31_fits _ _ _ he h1).1, (label31_fits _ _ _ he h1).2,
      fun d hd => (label33_fits _ _ _ d he h1 hd).2⟩⟩,
    offset4_nowrap _ _ hpe he,
    ⟨table4_cmp _ _, fun h1 => ⟨(table4_fits st.pos e scope _ he hsc h1).1, cmp_left _ _ _ hpe,
      (table4_fits st.pos e scope _ he hsc h1).2⟩⟩,
    fun hk hes => ?_⟩
  obtain ⟨hlt, hel⟩ := elem_order hN hn (hk.elim Or.inl Or.inr)
  exact (mul_le D hN _ _ (node_of_lt hel) hes scope).1

/-! ## Agreement with EthLib -/

/-- An encoding that `decode_bytes` accepts has a top image (so `Reference.decode` does
not fall to `noCode`). -/
theorem topImageSize_of_decodeBytes (m : Memory) (d start count : Nat) (hv : DescriptorValid m d) (dd : Desc)
    (hdd : (descriptorAt m d).rootDesc = some dd) (val : Value)
    (hdb : V010.decodeBytes dd (bytesAt m start count) = .ok val) :
    ∃ sz, topImageSize (descriptorAt m d) (descriptorAt m d).root val = some sz := by
  generalize hD : descriptorAt m d = D at hdd ⊢
  have hN : MerkleSeq.AllValid D := hD ▸ allValid_of m d hv
  have hE : D.NoEmptyVector := hD ▸ noEmpty_of m d hv
  have hr : D.root < D.nodesCount := hD ▸ hv.2.2.2.2.2.2.2.1
  obtain ⟨dd', hdd', hwd⟩ : ∃ dd, D.rootDesc = some dd ∧ dd.wellFormed = .ok () := hD ▸ hv.2.2.2.2.2.2.2.2.2.2.1
  rw [hdd] at hdd'; cases hdd'
  have hn : D.node? D.root = some (nodeRec D D.root) := node_of_lt hr
  have hd2 : D.desc (D.nodesCount + 1) D.root = some dd := hdd
  rw [desc_succ D D.nodesCount D.root _ hn] at hd2
  have shape := dd_shape D D.nodesCount _ dd hd2
  have hshape : (∃ w, dd = .uint w) ∨ dd = .bool ∨ (∃ l, dd = .byteVector l) ∨ (∃ l, dd = .byteList l) ∨
      (∃ l, dd = .bitVector l) ∨ (∃ l, dd = .bitList l) ∨ (∃ e l, dd = .vector e l) ∨ (∃ e l, dd = .list e l) ∨
      (∃ ns fs, dd = .container ns fs) ∨ dd = .progressiveBitList none ∨
      (∃ e, dd = .progressiveList e none) ∨ (∃ a ns fs, dd = .progressiveContainer a ns fs) := by
    rcases shape with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, e, h⟩ | ⟨_, e, h⟩ | ⟨_, ns, fs, h⟩ |
      ⟨_, h⟩ | ⟨_, e, h⟩ | ⟨_, a, ns, fs, h⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, h⟩))))))))))
  obtain ⟨p, hds⟩ := deser_of_decode dd _ val hdb (db_cond dd _ val hdb hshape)
  rw [bytesAt_size] at hds
  have hdat : dat m start (start + count) = bytesAt m start count := by
    show bytesAt m start (start + count - start) = _; rw [Nat.add_sub_cancel_left]
  have hWk := walkOk_all (m := m) (e := start + count) (pos0 := start) (by omega) hN hE (valueFuel D)
  by_cases hs : (nodeRec D D.root).sszSize = 0
  · have hneed : needW D D.root ⟨0, 0, formTop⟩ ≤ valueFuel D := by
      unfold needW; dsimp only; rw [if_neg (by decide)]; exact valueFuel_ge D D.root 0 (by omega)
    have hres := hWk D.root ⟨0, 0, formTop⟩ count 0 D.fuel ⟨start, 0, []⟩ dd hr hneed
      (Or.inr ⟨hs, Or.inr rfl⟩) hdd hwd (by simp) (by omega)
    rw [hdat, hds] at hres
    obtain ⟨_, _, _, _, haft⟩ := hres
    unfold After at haft
    rw [if_neg (show ¬formTop = formPlace by decide)] at haft
    obtain ⟨img, himg, _, _⟩ := haft
    exact ⟨_, topImageSize_var D D.root _ hn hs val img
      (himg _ (by split <;> exact valueFuel_ge D D.root _ (by omega)))⟩
  · have hneed : needW D D.root ⟨0, 0, formPlace⟩ ≤ valueFuel D := by
      unfold needW; dsimp only; rw [if_pos rfl]; exact valueFuel_ge D D.root 1 (by omega)
    have hres := hWk D.root ⟨0, 0, formPlace⟩ count 0 D.fuel ⟨start, 0, []⟩ dd hr hneed
      (Or.inl rfl) hdd hwd (by simp) (by omega)
    rw [hdat, hds] at hres
    obtain ⟨_, _, _, _, haft⟩ := hres
    unfold After at haft
    rw [if_pos rfl, if_pos hs] at haft
    obtain ⟨_, img, himg, _⟩ := haft
    exact ⟨_, topImageSize_fixed D D.root _ hn hs val img (himg _ (valueFuel_ge D D.root 2 (by omega)))⟩

/-- `Reference.decode` against EthLib `deserialize`, for an encoding shorter than 2^32
bytes: the same verdict, and on acceptance the same value. -/
theorem decode_agrees_ethlib (m : Memory) (d start count : Nat) (hv : DescriptorValid m d) (hc : count < 2 ^ 32) :
    ∃ dd, (descriptorAt m d).rootDesc = some dd ∧
      ((∃ r, Reference.decode (descriptorAt m d) (bytesAt m start count) = .ok r) ↔
        ∃ v, EthLib.Serialization.Ssz.deserialize dd (bytesAt m start count) = .ok v) ∧
      ∀ v size, Reference.decode (descriptorAt m d) (bytesAt m start count) = .ok (v, size) →
        EthLib.Serialization.Ssz.deserialize dd (bytesAt m start count) = .ok v := by
  obtain ⟨dd, hdd, _⟩ : ∃ dd, (descriptorAt m d).rootDesc = some dd ∧ dd.wellFormed = .ok () :=
    hv.2.2.2.2.2.2.2.2.2.2.1
  have small : (bytesAt m start count).size < 2 ^ 32 := by rw [bytesAt_size]; exact hc
  have hacc := DecodeScope.accepts_iff_valid m d dd hv hdd _ small
  have hsame := DecodeScope.same_value_valid m d dd hv hdd _ small
  have hok : ∀ v size, Reference.decode (descriptorAt m d) (bytesAt m start count) = .ok (v, size) →
      V010.decodeBytes dd (bytesAt m start count) = .ok v := by
    intro v size h
    unfold Reference.decode at h
    rw [hdd] at h
    simp only at h
    cases hdb : V010.decodeBytes dd (bytesAt m start count) with
    | error c => rw [hdb] at h; cases h
    | ok v' =>
      rw [hdb] at h
      simp only at h
      cases hts : topImageSize (descriptorAt m d) (descriptorAt m d).root v' with
      | none => rw [hts] at h; cases h
      | some sz =>
        rw [hts] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [h.1]
  refine ⟨dd, hdd, ⟨fun ⟨⟨v, size⟩, h⟩ => hacc.mp ⟨v, hok v size h⟩, fun hE => ?_⟩, fun v size h => ?_⟩
  · obtain ⟨v, hdb⟩ := hacc.mpr hE
    obtain ⟨sz, hts⟩ := topImageSize_of_decodeBytes m d start count hv dd hdd v hdb
    refine ⟨(v, sz), ?_⟩
    unfold Reference.decode
    rw [hdd]
    simp only [hdb, hts]
  · have hdb := hok v size h
    obtain ⟨w, hw⟩ := hacc.mp ⟨v, hdb⟩
    rw [hsame v w hdb hw]; exact hw

/-- Task 4, `ssz_deserialize`: under the entry, for an encoding shorter than 2^32 bytes,
the contract reference accepts exactly when EthLib `deserialize` accepts the encoding, and
on acceptance with the same value. EthLib refuses every longer encoding. -/
theorem deserialize_agrees_ethlib (m : Memory) (a : Contract.Deserialize.Args) (he : Contract.Deserialize.entry m a)
    (hc : byteListCount m a.serialized < 2 ^ 32) :
    ∃ dd, (Contract.Deserialize.D m a).rootDesc = some dd ∧
      ((∃ r, Contract.Deserialize.reference m a = .ok r) ↔
        ∃ v, EthLib.Serialization.Ssz.deserialize dd (Contract.Deserialize.encoding m a) = .ok v) ∧
      ∀ v size, Contract.Deserialize.reference m a = .ok (v, size) →
        EthLib.Serialization.Ssz.deserialize dd (Contract.Deserialize.encoding m a) = .ok v := by
  obtain ⟨hdv, _⟩ := he
  unfold Contract.Deserialize.reference
  exact decode_agrees_ethlib m a.type _ _ hdv hc

/-- Task 4, `ssz_deserialize_size`: the same for its reference. -/
theorem deserializeSize_agrees_ethlib (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) (hc : byteListCount m a.serialized < 2 ^ 32) :
    ∃ dd, (Contract.DeserializeSize.D m a).rootDesc = some dd ∧
      ((∃ r, Contract.DeserializeSize.reference m a = .ok r) ↔
        ∃ v, EthLib.Serialization.Ssz.deserialize dd (Contract.DeserializeSize.encoding m a) = .ok v) ∧
      ∀ v size, Contract.DeserializeSize.reference m a = .ok (v, size) →
        EthLib.Serialization.Ssz.deserialize dd (Contract.DeserializeSize.encoding m a) = .ok v := by
  obtain ⟨hdv, _⟩ := he
  unfold Contract.DeserializeSize.reference
  exact decode_agrees_ethlib m a.type _ _ hdv hc

end Ssz.Proofs.Reference.DecodeEntry2
