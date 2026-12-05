import SszProofs.Reference.DecodeStoresDefs
import SszProofs.Reference.MerkleBits

/-!
Stores of label 10 (a uint, boolean, byte vector or bit vector in place): the one store
`(slot.p, the ssz_size bytes read)` realizes the in-place image of the value v0.1.0
decodes from those bytes.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

theorem decLeaf_writes {n : TypeNode} {p scope : Nat} {st st' : DState} (h : decLeaf m n p scope e st = .ok st') :
    st'.writes = st.writes ++ [(p, bytesAt m st.pos n.sszSize)] := by
  unfold decLeaf at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h; rfl

/-- A leaf in place whose in-place image is the bytes read. -/
theorem leaf_sres {i : Nat} {n : TypeNode} {s : SlotRef} {scope : Nat} {st st' : DState} {v : Value}
    (hn : D.node? i = some n) (hs : s.form = formPlace) (hsz : n.sszSize ≠ 0)
    (hw : decLeaf m n s.p scope e st = .ok st') (himg : ImgF D i v (Image.data (bytesAt m st.pos n.sszSize))) :
    ∃ ws, st'.writes = st.writes ++ ws ∧ SRes D i s st.next v ws := by
  refine ⟨_, decLeaf_writes hw, ?_⟩
  unfold SRes
  rw [if_pos hs, if_pos (by rw [EncodeComposes.nodeRec_of hn]; exact hsz)]
  intro img h
  rw [← imgF_uniq himg h]
  exact ⟨good_data _, realizes_single _ _⟩

/-! ## The value v0.1.0 decodes -/

theorem deser_uint {w rel scope : Nat} {v : Value} {rel' : Nat}
    (hv : V010.deser (.uint w) (dat m pos0 e) rel scope = .ok (v, rel')) :
    v = .uint (readLE m (pos0 + rel) w) := by
  rw [V010.deser] at hv
  split at hv; · cases hv
  rw [read_eq] at hv
  by_cases hc : rel + w ≤ e - pos0
  · rw [if_pos hc] at hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at hv
    rw [← hv.1, leNat_bytesAt]
  · rw [if_neg hc] at hv; cases hv

theorem deser_byteVector {l rel scope : Nat} {v : Value} {rel' : Nat}
    (hv : V010.deser (.byteVector l) (dat m pos0 e) rel scope = .ok (v, rel')) :
    scope = l ∧ v = .bytes (bytesAt m (pos0 + rel) l) := by
  rw [V010.deser] at hv
  split at hv; · cases hv
  rename_i h0
  have hl : scope = l := by simpa using h0
  subst hl
  rw [read_eq] at hv
  by_cases hc : rel + scope ≤ e - pos0
  · rw [if_pos hc] at hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at hv
    exact ⟨rfl, hv.1.symm⟩
  · rw [if_neg hc] at hv; cases hv

theorem bytesAt_one (a : Nat) : bytesAt m a 1 = ⟨#[byteAt m a]⟩ := by
  simp [bytesAt]

theorem deser_bool {rel scope : Nat} {v : Value} {rel' : Nat}
    (hv : V010.deser .bool (dat m pos0 e) rel scope = .ok (v, rel')) (hfit : rel + 1 ≤ e - pos0) :
    ∃ b, v = .bool b ∧ (⟨#[if b then 1 else 0]⟩ : ByteArray) = bytesAt m (pos0 + rel) 1 := by
  rw [V010.deser] at hv
  split at hv; · cases hv
  have hg : (dat m pos0 e).extract rel (min (rel + 1) (dat m pos0 e).size) = bytesAt m (pos0 + rel) 1 := by
    rw [bytesAt_size, Nat.min_eq_left hfit, bytesAt_extract]; congr 1; omega
  rw [hg] at hv
  unfold V010.boolBytes at hv
  dsimp only at hv
  rw [bytesAt_size, if_neg (show ¬(1 : Nat) ≠ 1 by decide), bytesAt_one] at hv
  have h0 : (⟨#[byteAt m (pos0 + rel)]⟩ : ByteArray)[0]! = byteAt m (pos0 + rel) := rfl
  rw [h0] at hv
  by_cases h3 : byteAt m (pos0 + rel) = 0
  · rw [if_pos h3] at hv
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
    refine ⟨false, hv.1.symm, ?_⟩
    rw [bytesAt_one, h3]; rfl
  · rw [if_neg h3] at hv
    by_cases h4 : byteAt m (pos0 + rel) = 1
    · rw [if_pos h4] at hv
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
      refine ⟨true, hv.1.symm, ?_⟩
      rw [bytesAt_one, h4]; rfl
    · rw [if_neg h4] at hv; cases hv

theorem deser_bitVector {l rel scope : Nat} {v : Value} {rel' : Nat}
    (hv : V010.deser (.bitVector l) (dat m pos0 e) rel scope = .ok (v, rel')) :
    scope = (l + 7) / 8 ∧ v = .bits (unpackBits (bytesAt m (pos0 + rel) scope) l) ∧
      paddingClear (bytesAt m (pos0 + rel) scope) l = true := by
  rw [V010.deser] at hv
  split at hv; · cases hv
  rename_i h0
  have hl : scope = (l + 7) / 8 := by simpa using h0
  rw [read_eq] at hv
  by_cases hc : rel + scope ≤ e - pos0
  · rw [if_pos hc] at hv
    dsimp only at hv
    unfold V010.bitVectorBytes at hv
    split at hv; · cases hv
    rename_i hp
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
    refine ⟨hl, hv.1.symm, ?_⟩
    unfold paddingClear
    by_cases h8 : l % 8 = 0
    · simp [h8]
    · have hp' : (bytesAt m (pos0 + rel) scope)[(bytesAt m (pos0 + rel) scope).size - 1]! >>>
          UInt8.ofNat (l % 8) = 0 := by
        exact Classical.byContradiction fun hne => hp ⟨h8, hne⟩
      rw [bytesAt_size] at hp'
      have hgs : (bytesAt m (pos0 + rel) scope)[(l + 7) / 8 - 1]?.getD 0 =
          (bytesAt m (pos0 + rel) scope)[scope - 1]! := by
        rw [← hl, getElem!_pos _ (scope - 1) (by rw [bytesAt_size]; omega),
          getElem?_pos _ (scope - 1) (by rw [bytesAt_size]; omega)]
        rfl
      rw [hgs, hp']
      simp
  · rw [if_neg hc] at hv; cases hv

/-! ## Each leaf kind -/

theorem stores_uint {i : Nat} {n : TypeNode} {s : SlotRef} {scope rel : Nat} {st st' : DState} {v : Value}
    {rel' : Nat} (hn : D.node? i = some n) (hk : n.kind = kindUint) (hsz : n.sszSize = n.length) (hl : 1 ≤ n.length)
    (hs : s.form = formPlace) (hpos : st.pos = pos0 + rel)
    (hv : V010.deser (.uint n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hw : decLeaf m n s.p scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ SRes D i s st.next v ws := by
  have hv' := deser_uint hv
  subst hv'
  apply leaf_sres hn hs (by omega) hw
  rw [hpos, hsz, ← MerklePacked.uintBytes_readLE]
  exact imgF_uint hn hk (by omega) _

theorem stores_byteVector {i : Nat} {n : TypeNode} {s : SlotRef} {scope rel : Nat} {st st' : DState} {v : Value}
    {rel' : Nat} (hn : D.node? i = some n) (hk : n.kind = kindByteVector) (hsz : n.sszSize = n.length)
    (hl : n.length ≠ 0) (hs : s.form = formPlace) (hpos : st.pos = pos0 + rel)
    (hv : V010.deser (.byteVector n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hw : decLeaf m n s.p scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ SRes D i s st.next v ws := by
  obtain ⟨_, rfl⟩ := deser_byteVector hv
  apply leaf_sres hn hs (by omega) hw
  rw [hsz, hpos]
  exact imgF_byteVector hn hk (by omega) _

theorem stores_bool {i : Nat} {n : TypeNode} {s : SlotRef} {scope rel : Nat} {st st' : DState} {v : Value}
    {rel' : Nat} (hn : D.node? i = some n) (hk : n.kind = kindBoolean) (hsz : n.sszSize = 1)
    (hs : s.form = formPlace) (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0)
    (hv : V010.deser .bool (dat m pos0 e) rel scope = .ok (v, rel'))
    (hw : decLeaf m n s.p scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ SRes D i s st.next v ws := by
  have hfit : rel + 1 ≤ e - pos0 := by
    unfold decLeaf at hw
    split at hw; · cases hw
    split at hw; · cases hw
    rename_i _ h2; omega
  obtain ⟨b, rfl, hb⟩ := deser_bool hv hfit
  apply leaf_sres hn hs (by omega) hw
  rw [hsz, hpos, ← hb]
  exact imgF_bool hn hk (by omega) _

theorem stores_bitVector {i : Nat} {n : TypeNode} {s : SlotRef} {scope rel : Nat} {st st' : DState} {v : Value}
    {rel' : Nat} (hn : D.node? i = some n) (hk : n.kind = kindBitVector) (hsz : n.sszSize = (n.length + 7) / 8)
    (hl : n.length ≠ 0) (hs : s.form = formPlace) (hpos : st.pos = pos0 + rel)
    (hv : V010.deser (.bitVector n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hw : decLeaf m n s.p scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ SRes D i s st.next v ws := by
  obtain ⟨hsc, rfl, hpc⟩ := deser_bitVector hv
  subst hsc
  apply leaf_sres hn hs (by omega) hw
  have := imgF_bitVector hn hk (by omega) (unpackBits (bytesAt m (pos0 + rel) ((n.length + 7) / 8)) n.length)
  rw [MerkleBits.packBits_unpack _ _ (by rw [bytesAt_size]) hpc] at this
  rw [hsz, hpos]
  exact this

end Ssz.Proofs.Reference.DecodeStores
