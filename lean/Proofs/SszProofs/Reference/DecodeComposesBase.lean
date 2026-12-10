import SszProofs.Reference.DecodeWalkLink
import SszProofs.Reference.EncodeComposesNodes
import SszProofs.Reference.EncodeComposesSer
import SszProofs.Reference.DecodeProgressive
import SszProofs.Reference.MerklePacked

/-!
Base facts of `DecodeComposes`: the stream `bytesAt m pos0 (e - pos0)` that
`decodeValue` reads, read through memory; the fixed size of the EthLib type of a
valid node (`desc_fixed`); and well-formedness of the types inside a well-formed type.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

/-! ## The stream through memory -/

theorem readUint_zero (b : ByteArray) (s : Nat) : readUint b s 0 = 0 := rfl

theorem readUint_succ (b : ByteArray) (s w : Nat) :
    readUint b s (w + 1) = (b[s]?.getD 0).toNat + 256 * readUint b (s + 1) w := by
  unfold readUint EthLib.Base.ByteOrder.ofLE
  rw [← Array.foldr_toList, ← Array.foldr_toList]
  simp only [Vector.toArray_ofFn, Array.toList_ofFn, List.ofFn_succ, List.foldr_cons, Fin.val_zero,
    Nat.add_zero, Fin.val_succ]
  congr 3
  congr 1
  funext i
  rw [show s + (i.val + 1) = s + 1 + i.val by omega]

theorem readUint_bytesAt (m : Memory) (a n : Nat) :
    ∀ (w s : Nat), s + w ≤ n → readUint (bytesAt m a n) s w = readLE m (a + s) w
  | 0, s, _ => rfl
  | w + 1, s, h => by
    rw [readUint_succ, readUint_bytesAt m a n w (s + 1) (by omega)]
    have hs : s < (bytesAt m a n).size := by rw [bytesAt_size]; omega
    rw [getElem?_pos (bytesAt m a n) s hs, bytesAt_getElem]
    show _ = (byteAt m (a + s)).toNat + 256 * readLE m (a + s + 1) w
    rfl

theorem read_eq (m : Memory) (p0 n rel k : Nat) :
    V010.read (bytesAt m p0 n) rel k = if rel + k ≤ n then some (bytesAt m (p0 + rel) k) else none := by
  unfold V010.read
  rw [bytesAt_size]
  split
  · rename_i h
    rw [bytesAt_extract]
    congr 2
    omega
  · rfl

theorem leNat_bytesAt (m : Memory) (a w : Nat) : V010.leNat (bytesAt m a w) = readLE m a w := by
  unfold V010.leNat
  rw [bytesAt_size, readUint_bytesAt m a w w 0 (by omega), Nat.add_zero]

/-! ## Well-formed types -/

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

theorem wf_vector {ed : Desc} {n : Nat} (h : (Desc.vector ed n).wellFormed = .ok ()) :
    n ≠ 0 ∧ ed.wellFormed = .ok () := by
  simp only [Desc.wellFormed, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hn
    refine ⟨by simpa using hn, ?_⟩
    cases he : ed.wellFormed with
    | error x => rw [he] at h; cases h
    | ok u => rfl

theorem wf_list {ed : Desc} {n : Nat} (h : (Desc.list ed n).wellFormed = .ok ()) : ed.wellFormed = .ok () := h

theorem wf_byteVector {n : Nat} (h : (Desc.byteVector n).wellFormed = .ok ()) : n ≠ 0 := by
  simp only [Desc.wellFormed] at h
  split at h
  · cases h
  · rename_i hn; simpa using hn

theorem wf_bitVector {n : Nat} (h : (Desc.bitVector n).wellFormed = .ok ()) : n ≠ 0 := by
  simp only [Desc.wellFormed] at h
  split at h
  · cases h
  · rename_i hn; simpa using hn

theorem wf_container {names : List String} {ds : List Desc}
    (h : (Desc.container names ds).wellFormed = .ok ()) : ∀ d ∈ ds, d.wellFormed = .ok () := by
  have hall : Desc.allWellFormed ds = .ok () := by
    cases hc : Desc.allWellFormed ds with
    | ok u => rfl
    | error x =>
      exfalso
      simp only [Desc.wellFormed, hc, bind, Except.bind] at h
      repeat (first | (split at h <;> simp_all) | simp_all)
      split at h
      · split at h <;> cases h
      · cases h
  exact allWellFormed_mem ds hall

theorem spine_len {D : Descriptor} {i : Nat} {n : TypeNode} (hv : D.NodeValid i) (hn : D.node? i = some n) (hs : n.chunks = chunksSpine) :
    (n.kind = kindList → n.length = 2 ^ 64 - 1) ∧ (n.kind = kindBitList → n.length = 2 ^ 64 - 8) := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, _, hprog, _, _⟩ := hv
  rw [hn] at hn'; cases hn'
  rcases hprog hs with ⟨hk, hl⟩ | ⟨hk, hl⟩ | hk
  · exact ⟨fun _ => hl, fun h => absurd (hk.symm.trans h) (by decide)⟩
  · exact ⟨fun h => absurd (hk.symm.trans h) (by decide), fun _ => hl⟩
  · exact ⟨fun h => absurd (hk.symm.trans h) (by decide), fun h => absurd (hk.symm.trans h) (by decide)⟩

theorem wf_progContainer {act : List Bool} {names : List String} {ds : List Desc}
    (h : (Desc.progressiveContainer act names ds).wellFormed = .ok ()) : ∀ d ∈ ds, d.wellFormed = .ok () := by
  have hall : Desc.allWellFormed ds = .ok () := by
    cases hc : Desc.allWellFormed ds with
    | ok u => rfl
    | error x =>
      exfalso
      simp only [Desc.wellFormed, hc, bind, Except.bind] at h
      simp only [throw, throwThe, MonadExceptOf.throw] at h
      split_ifs at h <;> simp_all
  exact allWellFormed_mem ds hall

theorem wf_container_of_prog {act : List Bool} {names : List String} {ds : List Desc}
    (h : (Desc.progressiveContainer act names ds).wellFormed = .ok ()) :
    (Desc.container names ds).wellFormed = .ok () := by
  simp only [Desc.wellFormed, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem wf_cIte_container {s : Prop} [Decidable s] {act : List Bool} {names : List String} {ds : List Desc}
    (h : (if s then Desc.progressiveContainer act names ds else Desc.container names ds).wellFormed = .ok ()) :
    (Desc.container names ds).wellFormed = .ok () := by
  split at h
  · exact wf_container_of_prog h
  · exact h

theorem wf_lIte_list {s : Prop} [Decidable s] {ed : Desc} {n : Nat}
    (h : (if s then Desc.progressiveList ed none else Desc.list ed n).wellFormed = .ok ()) :
    (Desc.list ed n).wellFormed = .ok () := by
  split at h <;> exact h

theorem wf_cIte {s : Prop} [Decidable s] {act : List Bool} {names : List String} {ds : List Desc}
    (h : (if s then Desc.progressiveContainer act names ds else Desc.container names ds).wellFormed = .ok ()) :
    ∀ d ∈ ds, d.wellFormed = .ok () := by
  split at h
  · exact wf_progContainer h
  · exact wf_container h

theorem wf_lIte {s : Prop} [Decidable s] {ed : Desc} {n : Nat} {l : Option Nat}
    (h : (if s then Desc.progressiveList ed l else Desc.list ed n).wellFormed = .ok ()) :
    ed.wellFormed = .ok () := by
  split at h <;> exact h

/-! ## The fixed size of a node's type -/

/-- The SSZ size of a node as an EthLib fixed size. -/
def szOf (s : Nat) : Option Nat := if s = 0 then none else some s

theorem fieldsFixed_eq (D : Descriptor) (g : Nat) :
    ∀ (fs : List TypeField) (ds : List Desc), fs.mapM (fun f => D.desc g f.node) = some ds →
      (∀ f ∈ fs, ∀ d, D.desc g f.node = some d → d.fixedSize = szOf (nodeRec D f.node).sszSize) →
      Desc.fieldsFixedSize ds =
        if ∀ f ∈ fs, (nodeRec D f.node).sszSize ≠ 0 then some (fs.map (EncodeComposes.fw D)).sum else none
  | [], ds, h, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp [Desc.fieldsFixedSize]
  | f :: fs, ds, h, hf => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    have ih := fieldsFixed_eq D g fs ds' hds' (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    simp only [Desc.fieldsFixedSize]
    rw [hf f (List.mem_cons_self ..) d hd, ih]
    unfold szOf
    by_cases h0 : (nodeRec D f.node).sszSize = 0
    · simp [h0]
    · rw [if_neg h0]
      by_cases hall : ∀ g ∈ fs, (nodeRec D g.node).sszSize ≠ 0
      · rw [if_pos hall, if_pos (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
                                    · exact h0
                                    · exact hall x hx)]
        simp [EncodeComposes.fw, EncodeComposes.headOf, h0]
      · rw [if_neg hall, if_neg (by intro h'; exact hall (fun x hx => h' x (List.mem_cons_of_mem _ hx)))]

theorem sum_pos_of (D : Descriptor) : ∀ (fs : List TypeField), fs ≠ [] →
    (∀ f ∈ fs, (nodeRec D f.node).sszSize ≠ 0) → (fs.map (EncodeComposes.fw D)).sum ≠ 0
  | [], h, _ => absurd rfl h
  | f :: _, _, hall => by
    have := hall f (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, EncodeComposes.fw, EncodeComposes.headOf, if_neg this]
    omega

/-- The EthLib fixed size of a valid node's type is its SSZ size (none for 0). -/
theorem desc_fixed (D : Descriptor) (hN : MerkleSeq.AllValid D) :
    ∀ (g i : Nat) (d : Desc), D.desc g i = some d → d.wellFormed = .ok () →
      d.fixedSize = szOf (nodeRec D i).sszSize
  | 0, i, d, h, _ => by simp [Descriptor.desc] at h
  | g + 1, i, d, h, hw => by
    cases hn : D.node? i with
    | none => rw [Descriptor.desc, hn] at h; cases h
    | some n =>
    have hv := hN i (MerkleReaders.node_lt hn)
    rw [EncodeComposes.nodeRec_of hn]
    rw [desc_succ D g i n hn] at h
    unfold szOf
    split at h
    · rename_i hk; cases h; have := node_uint hv hn hk; simp [Desc.fixedSize, this.1]; omega
    split at h
    · rename_i hk; cases h; have := node_bool hv hn hk; simp [Desc.fixedSize, this.1]
    split at h
    · rename_i hk; cases h; have := node_byteVector hv hn hk; have h0 := wf_byteVector hw
      simp [Desc.fixedSize, this.1, h0]
    split at h
    · rename_i hk; cases h; have := node_byteList hv hn hk; simp [Desc.fixedSize, this.1]
    split at h
    · rename_i hk; cases h; have := node_bitVector hv hn hk; have h0 := wf_bitVector hw
      simp only [Desc.fixedSize, this.1]
      rw [if_neg (by omega)]
    split at h
    · rename_i hk; cases h; have := node_bitList hv hn hk
      simp only [this.1, ↓reduceIte]; split <;> rfl
    split at h
    · rename_i hk
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, hed, rfl⟩ := h
      obtain ⟨_, hew⟩ := wf_vector hw
      obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i n hn hk
      have ih := desc_fixed D hN g n.element ed hed hew
      rw [EncodeComposes.nodeRec_of hen] at ih
      simp only [Desc.fixedSize, ih, szOf]
      rw [hsz]
      by_cases h0 : en.sszSize = 0
      · simp [h0]
      · have hl : n.length ≠ 0 := hN i (MerkleReaders.node_lt hn) |> fun _ => (wf_vector hw).1
        simp only [h0, if_false, ne_eq, not_false_eq_true, if_true, Option.map_some, Nat.mul_comm]
        rw [if_neg (Nat.mul_ne_zero hl h0)]
    split at h
    · rename_i _ hk
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ed, _, rfl⟩ := h
      have h0 := node_list hv hn hk
      simp only [h0, ↓reduceIte]; split <;> rfl
    split at h
    · rename_i _ _ hk
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨fs, hfs, ds, hds, rfl⟩ := h
      obtain ⟨fs', hfs', hne, hrec, hfixed, hvar⟩ := EncodeComposes.container_facts D hN i n hn hk
      rw [hfs] at hfs'; cases hfs'
      have hdw := wf_cIte hw
      obtain ⟨hl, hget⟩ := option_mapM_spec _ _ ds hds
      have hf : ∀ f : TypeField, ∀ d', f ∈ fs → D.desc g f.node = some d' →
          d'.fixedSize = szOf (nodeRec D f.node).sszSize := by
        intro f d' hfm hd'
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfm
        have hk2 : k < ds.length := by omega
        have := hget k hk hk2
        rw [hd'] at this; cases this
        exact desc_fixed D hN g _ _ hd' (hdw _ (List.getElem_mem hk2))
      rw [EncodeComposes.fixedSize_cIte]
      simp only [Desc.fixedSize]
      rw [fieldsFixed_eq D g fs ds hds (fun f hfm d' hd' => hf f d' hfm hd')]
      by_cases hall : ∀ f ∈ fs, (nodeRec D f.node).sszSize ≠ 0
      · have hs := hfixed (fun k hk => hall _ (List.getElem_mem hk))
        rw [if_pos hall, hs, if_neg (sum_pos_of D fs hne hall)]
      · have hs : n.sszSize = 0 := by
          apply hvar
          obtain ⟨f, hf'⟩ := Classical.not_forall.mp hall
          have hfm : f ∈ fs := Classical.byContradiction fun h => hf' (fun h' => absurd h' h)
          have h0 : (nodeRec D f.node).sszSize = 0 := Classical.byContradiction fun h => hf' (fun _ => h)
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfm
          exact ⟨k, hk, h0⟩
        rw [if_neg hall, hs, if_pos rfl]
    · cases h

end Ssz.Proofs.Reference.DecodeComposes
