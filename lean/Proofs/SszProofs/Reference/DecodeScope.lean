import SszProofs.Reference.Decode
import SszProofs.Reference.MerkleReaders

/-!
Every type a valid `TypeDescriptor` describes is in the decode scope
(`Decode.InScope`), so the decode theorems hold for it with no further
hypothesis.

The only rule of `InScope` that the node records alone do not give is "no
empty vector". `DescriptorValid` gives it through its last condition, that
EthLib accepts the root type as a legal declaration (`Desc.wellFormed`).
-/
namespace Ssz.Proofs.Reference.DecodeScope

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.Decode
  Ssz.Proofs.Reference.MerkleNodes

theorem allWellFormed_mem : ∀ (ds : List Desc), Desc.allWellFormed ds = .ok () →
    ∀ d ∈ ds, d.wellFormed = .ok ()
  | [], _, d, hd => by simp at hd
  | x :: ds, h, d, hd => by
    simp only [Desc.allWellFormed, bind, Except.bind] at h
    cases hx : x.wellFormed with
    | error e => rw [hx] at h; cases h
    | ok u =>
      rw [hx] at h
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hx
      · exact allWellFormed_mem ds h d hd

theorem container_allWF (names : List String) (ds : List Desc)
    (hw : (Desc.container names ds).wellFormed = .ok ()) : Desc.allWellFormed ds = .ok () := by
  cases hc : Desc.allWellFormed ds with
  | ok u => rfl
  | error e =>
    exfalso
    simp only [Desc.wellFormed, hc, bind, Except.bind] at hw
    repeat (first | (split at hw <;> simp_all) | simp_all)
    split at hw
    · split at hw <;> cases hw
    · cases hw

theorem progContainer_allWF (act : List Bool) (names : List String) (ds : List Desc)
    (hw : (Desc.progressiveContainer act names ds).wellFormed = .ok ()) : Desc.allWellFormed ds = .ok () := by
  cases hc : Desc.allWellFormed ds with
  | ok u => rfl
  | error e =>
    exfalso
    simp only [Desc.wellFormed, hc, bind, Except.bind] at hw
    simp only [throw, throwThe, MonadExceptOf.throw] at hw
    split_ifs at hw <;> simp_all

/-- A type that a descriptor node describes and that EthLib accepts is in scope. -/
theorem desc_inScope (D : Descriptor) : ∀ (g i : Nat) (d : Desc), D.desc g i = some d →
    d.wellFormed = .ok () → InScope d
  | 0, i, d, h, _ => by simp [Descriptor.desc] at h
  | g + 1, i, d, h, hw => by
    cases hn : D.node? i with
    | none => rw [Descriptor.desc, hn] at h; cases h
    | some n =>
    rw [desc_succ D g i n hn] at h
    split at h; · cases h; exact .uint _
    split at h; · cases h; exact .bool
    split at h; · cases h; exact .byteVector _
    split at h; · cases h; exact .byteList _
    split at h; · cases h; exact .bitVector _
    split at h
    · split at h
      · cases h; exact .progressiveBitList
      · cases h; exact .bitList _
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, hed, rfl⟩ := h
      simp only [Desc.wellFormed, bind, Except.bind] at hw
      split at hw
      · cases hw
      · rename_i hlen
        refine .vector ed n.length (by simpa using hlen) (desc_inScope D g _ ed hed ?_)
        cases he : ed.wellFormed with
        | error e => rw [he] at hw; cases hw
        | ok u => rfl
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, hed, rfl⟩ := h
      split
      · rename_i hc
        simp only [hc, ↓reduceIte, Desc.wellFormed] at hw
        exact .progressiveList ed (desc_inScope D g _ ed hed hw)
      · rename_i hc
        simp only [hc, ↓reduceIte, Desc.wellFormed] at hw
        exact .list ed n.length (desc_inScope D g _ ed hed hw)
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨fs, _, ds, hds, rfl⟩ := h
      obtain ⟨hl, hget⟩ := MerkleBase.option_mapM_spec _ _ ds hds
      split
      · rename_i hc
        simp only [hc, ↓reduceIte] at hw
        have hall := progContainer_allWF _ _ ds hw
        refine .progressiveContainer _ _ ds (fun f hf => ?_)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact desc_inScope D g _ _ (hget k (by omega) hk) (allWellFormed_mem ds hall _ hf)
      · rename_i hc
        simp only [hc, ↓reduceIte] at hw
        have hall := container_allWF _ ds hw
        refine .container _ ds (fun f hf => ?_)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact desc_inScope D g _ _ (hget k (by omega) hk) (allWellFormed_mem ds hall _ hf)
    · cases h

/-- The type of a valid `TypeDescriptor` is in the decode scope. -/
theorem rootDesc_inScope (m : Memory) (t : Nat) (d : Desc) (hv : DescriptorValid m t)
    (hd : (descriptorAt m t).rootDesc = some d) : InScope d := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨desc, hdesc, hw⟩, _⟩ := hv
  rw [hd] at hdesc
  cases hdesc
  exact desc_inScope _ _ _ d hd hw

/-- (a) for the type of a valid descriptor: the same inputs are accepted. -/
theorem accepts_iff_valid (m : Memory) (t : Nat) (d : Desc) (hv : DescriptorValid m t)
    (hd : (descriptorAt m t).rootDesc = some d) (data : ByteArray) (small : data.size < 2 ^ 32) :
    (∃ v, V010.decodeBytes d data = .ok v) ↔ ∃ v, deserialize d data = .ok v :=
  accepts_iff (rootDesc_inScope m t d hv hd) data small

/-- (b) for the type of a valid descriptor: on acceptance the values are the same. -/
theorem same_value_valid (m : Memory) (t : Nat) (d : Desc) (hv : DescriptorValid m t)
    (hd : (descriptorAt m t).rootDesc = some d) (data : ByteArray) (small : data.size < 2 ^ 32)
    (v w : Value) (hv' : V010.decodeBytes d data = .ok v) (hw : deserialize d data = .ok w) : v = w :=
  same_value (rootDesc_inScope m t d hv hd) data small v w hv' hw

/-- (c) for the type of a valid descriptor: the same inputs are refused. -/
theorem refuses_iff_valid (m : Memory) (t : Nat) (d : Desc) (hv : DescriptorValid m t)
    (hd : (descriptorAt m t).rootDesc = some d) (data : ByteArray) (small : data.size < 2 ^ 32) :
    (∃ f, V010.decodeBytes d data = .error f) ↔ ∃ e, deserialize d data = .error e :=
  refuses_iff (rootDesc_inScope m t d hv hd) data small

/-- Every node of a valid descriptor describes a type in the decode scope, whether or
not the root reaches it. -/
theorem desc_inScope_all (D : Descriptor) (hne : D.NoEmptyVector) : ∀ (g i : Nat) (d : Desc),
    D.desc g i = some d → InScope d
  | 0, i, d, h => by simp [Descriptor.desc] at h
  | g + 1, i, d, h => by
    cases hn : D.node? i with
    | none => rw [Descriptor.desc, hn] at h; cases h
    | some n =>
    have hi : i < D.nodesCount := MerkleReaders.node_lt hn
    rw [desc_succ D g i n hn] at h
    split at h; · cases h; exact .uint _
    split at h; · cases h; exact .bool
    split at h; · cases h; exact .byteVector _
    split at h; · cases h; exact .byteList _
    split at h; · cases h; exact .bitVector _
    split at h
    · split at h
      · cases h; exact .progressiveBitList
      · cases h; exact .bitList _
    split at h
    · rename_i hk
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, hed, rfl⟩ := h
      exact .vector ed n.length (hne i hi n hn hk) (desc_inScope_all D hne g _ ed hed)
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, hed, rfl⟩ := h
      split
      · exact .progressiveList ed (desc_inScope_all D hne g _ ed hed)
      · exact .list ed n.length (desc_inScope_all D hne g _ ed hed)
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨fs, _, ds, hds, rfl⟩ := h
      obtain ⟨hl, hget⟩ := MerkleBase.option_mapM_spec _ _ ds hds
      split
      · refine .progressiveContainer _ _ ds (fun f hf => ?_)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact desc_inScope_all D hne g _ _ (hget k (by omega) hk)
      · refine .container _ ds (fun f hf => ?_)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact desc_inScope_all D hne g _ _ (hget k (by omega) hk)
    · cases h

/-- Every node of a valid descriptor that has an EthLib type is in the decode scope. -/
theorem descOf_inScope (m : Memory) (t i : Nat) (d : Desc) (hv : DescriptorValid m t)
    (hd : (descriptorAt m t).descOf i = some d) : InScope d :=
  desc_inScope_all _ hv.2.2.2.2.2.2.2.2.2.2.2.1 _ i d hd

end Ssz.Proofs.Reference.DecodeScope
