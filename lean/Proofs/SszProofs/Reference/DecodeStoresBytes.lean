import SszProofs.Reference.DecodeStoresLeaf

/-!
Stores of label 30 for a `ByteList` and a `BitList`: the `PartRef` at `r`, then the bytes
at `cursor.next` (for a bit list the first `ceil(bits / 8)` bytes, the delimiter bit
cleared in the last one) realize the part image and its `PartRef` (`partAt`).
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-- The bytes of a part `pc` at `nx` and its `PartRef` at `r` (offset from `b`). -/
def partAt (r b nx : Nat) (pc : Image × Nat) (p : Nat) : Option UInt8 :=
  (imgT nx pc.1 p).or (imgT r (Image.data (partRefBytes (nx - b) pc.2)) p)

theorem partT_eq (s : SlotRef) (nx : Nat) (pc : Image × Nat) (p : Nat) : partT s nx pc p = partAt s.p s.b nx pc p := rfl

/-- The stores of a part of node `i` whose `PartRef` is at `r`, from `cursor.next = nx`. -/
def PStores (D : Descriptor) (i r b nx : Nat) (v : Value) (ws : List (Nat × ByteArray)) : Prop :=
  ∀ pc, ImgP D i v pc → Good pc.1 ∧ Realizes ws (partAt r b nx pc)

theorem partRefWrite_eq (r part b count : Nat) : partRefWrite r part b count = (r, partRefBytes (part - b) count) := rfl

/-! ## `ByteList` -/

theorem deser_byteList {l rel scope : Nat} {v : Value} {rel' : Nat}
    (hv : V010.deser (.byteList l) (dat m pos0 e) rel scope = .ok (v, rel')) :
    v = .bytes (bytesAt m (pos0 + rel) scope) := by
  rw [V010.deser] at hv
  split at hv; · cases hv
  rw [read_eq] at hv
  by_cases hc : rel + scope ≤ e - pos0
  · rw [if_pos hc] at hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at hv
    exact hv.1.symm
  · rw [if_neg hc] at hv; cases hv

theorem stores_byteList {i : Nat} {n : TypeNode} (hn : D.node? i = some n) (hk : n.kind = kindByteList)
    (hs : n.sszSize = 0) (child : DecChild) {r b scope rel : Nat} {st st' : DState} {v : Value} {rel' : Nat}
    (hpos : st.pos = pos0 + rel)
    (hv : V010.deser (.byteList n.length) (dat m pos0 e) rel scope = .ok (v, rel'))
    (hw : decPart D m child i n r b scope e st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws ∧ PStores D i r b st.next v ws := by
  have hv' := deser_byteList hv
  subst hv'
  unfold decPart at hw
  rw [if_neg (show ¬n.kind = kindContainer by rw [hk]; decide), if_pos hk] at hw
  split at hw; · cases hw
  split at hw; · cases hw
  cases hw
  refine ⟨[partRefWrite r st.next b scope] ++ [(st.next, bytesAt m st.pos scope)], by simp [DState.store], ?_⟩
  intro pc hpc
  rw [← imgP_uniq (DecodeComposes.imgP_byteList hn hk hs _) hpc, ← hpos]
  refine ⟨good_data _, ?_⟩
  refine realizes_congr (realizes_append (realizes_single r (partRefBytes (st.next - b) scope))
    (realizes_single st.next (bytesAt m st.pos scope))) (fun p => ?_)
  unfold partAt
  rw [bytesAt_size]

end Ssz.Proofs.Reference.DecodeStores
