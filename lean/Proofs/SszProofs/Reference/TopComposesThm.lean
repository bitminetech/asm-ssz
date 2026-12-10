import SszProofs.Reference.TopComposesMain

/-!
`TopComposes`, verdict and size, for every valid descriptor and encoding.
-/
namespace Ssz.Proofs.Reference.TopComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeComposes

theorem map_dbTail (n : Nat) (R : Except Nat (Value × Nat)) (h : ∀ v p, R = .ok (v, p) → p = n) :
    R.map (·.1) = dbTail n R := by
  unfold dbTail
  cases R with
  | error c => rfl
  | ok vp => obtain ⟨v, p⟩ := vp; rw [h v p rfl]; simp [Except.map]

theorem db_composite (dd : Desc) (data : ByteArray)
    (h : (∃ e k, dd = .vector e k) ∨ (∃ e k, dd = .list e k) ∨ (∃ ns fs, dd = .container ns fs)) :
    V010.decodeBytes dd data = dbTail data.size (V010.deser dd data 0 data.size) := by
  rcases h with ⟨e, k, rfl⟩ | ⟨e, k, rfl⟩ | ⟨ns, fs, rfl⟩ <;> rfl

theorem deser_bytes_end (data : ByteArray) (dd : Desc) (h : (∃ l, dd = .byteList l) ∨ (∃ l, dd = .bitList l) ∨ dd = .progressiveBitList none) :
    ∀ v p, V010.deser dd data 0 data.size = .ok (v, p) → p = data.size := by
  intro v p hd
  rcases h with ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl
  · rw [V010.deser] at hd
    split at hd
    · cases hd
    · split at hd
      · cases hd
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hd; omega
  · rw [V010.deser] at hd
    split at hd
    · cases hd
    · simp only [Except.map] at hd
      split at hd
      · cases hd
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hd; omega
  · rw [DecodeProgressive.deser_progressiveBitList, V010.deser] at hd
    split at hd
    · cases hd
    · simp only [Except.map] at hd
      split at hd
      · cases hd
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hd; omega

theorem fixed_end (dd : Desc) (w : Nat) (hw : dd.fixedSize = some w) (data : ByteArray) :
    ∀ v p, V010.deser dd data 0 data.size = .ok (v, p) → p = data.size := by
  intro v p hd
  have := consumes dd w hw data 0 data.size v p hd
  omega

theorem db_eq (dd : Desc) (data : ByteArray)
    (h : ∀ w, dd.fixedSize = some w → (∃ e k, dd = .vector e k) ∨ (∃ ns fs, dd = .container ns fs) ∨
      (∃ a ns fs, dd = .progressiveContainer a ns fs) ∨ w = data.size) :
    V010.decodeBytes dd data = dbTail data.size (V010.deser dd data 0 data.size) := by
  cases dd with
  | uint w =>
    have hw := h w rfl
    rcases hw with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, _, hc⟩ | hw; · cases hc
    · cases hc
    · cases hc
    rw [decodeBytes_uint w data hw.symm]; exact map_dbTail _ _ (fixed_end _ w rfl data)
  | bool =>
    have hw := h 1 rfl
    rcases hw with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, _, hc⟩ | hw; · cases hc
    · cases hc
    · cases hc
    rw [decodeBytes_bool data hw.symm]; exact map_dbTail _ _ (fixed_end _ 1 rfl data)
  | byteVector w =>
    have hw := h w rfl
    rcases hw with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, _, hc⟩ | hw; · cases hc
    · cases hc
    · cases hc
    rw [decodeBytes_byteVector w data hw.symm]; exact map_dbTail _ _ (fixed_end _ w rfl data)
  | bitVector w =>
    have hw := h ((w + 7) / 8) rfl
    rcases hw with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, _, hc⟩ | hw; · cases hc
    · cases hc
    · cases hc
    rw [decodeBytes_bitVector w data hw.symm]; exact map_dbTail _ _ (fixed_end _ _ rfl data)
  | byteList l =>
    rw [decodeBytes_byteList]; exact map_dbTail _ _ (deser_bytes_end data _ (Or.inl ⟨l, rfl⟩))
  | bitList l =>
    rw [decodeBytes_bitList]; exact map_dbTail _ _ (deser_bytes_end data _ (Or.inr (Or.inl ⟨l, rfl⟩)))
  | vector e k => rfl
  | list e k => rfl
  | container ns fs => rfl
  | progressiveBitList _ => rfl
  | progressiveList _ _ => rfl
  | progressiveContainer _ _ _ => rfl
  | compatibleUnion _ _ => rfl

/-- The EthLib type of a node, by kind. -/
theorem dd_shape (D : Descriptor) (g : Nat) (n : TypeNode) (dd : Desc)
    (h : (if n.kind = kindUint then some (.uint n.length)
      else if n.kind = kindBoolean then some .bool
      else if n.kind = kindByteVector then some (.byteVector n.length)
      else if n.kind = kindByteList then some (.byteList n.length)
      else if n.kind = kindBitVector then some (.bitVector n.length)
      else if n.kind = kindBitList then
        some (if n.chunks = chunksSpine then .progressiveBitList none else .bitList n.length)
      else if n.kind = kindVector then (D.desc g n.element).map (fun e => .vector e n.length)
      else if n.kind = kindList then
        (D.desc g n.element).map (fun e => if n.chunks = chunksSpine then .progressiveList e none else .list e n.length)
      else if n.kind = kindContainer then
        (D.fieldsOf n).bind fun fs => (fs.mapM fun f => D.desc g f.node).map
          (fun ds => if n.chunks = chunksSpine then
            .progressiveContainer (Ssz.Reference.activeBits (fs.map TypeField.position)) (fieldNames n.length) ds
            else .container (fieldNames n.length) ds)
      else none) = some dd) :
    (n.kind = kindUint ∧ dd = .uint n.length) ∨ (n.kind = kindBoolean ∧ dd = .bool) ∨
    (n.kind = kindByteVector ∧ dd = .byteVector n.length) ∨ (n.kind = kindByteList ∧ dd = .byteList n.length) ∨
    (n.kind = kindBitVector ∧ dd = .bitVector n.length) ∨ (n.kind = kindBitList ∧ dd = .bitList n.length) ∨
    (n.kind = kindVector ∧ ∃ e, dd = .vector e n.length) ∨ (n.kind = kindList ∧ ∃ e, dd = .list e n.length) ∨
    (n.kind = kindContainer ∧ ∃ ns fs, dd = .container ns fs) ∨
    (n.kind = kindBitList ∧ dd = .progressiveBitList none) ∨
    (n.kind = kindList ∧ ∃ e, dd = .progressiveList e none) ∨
    (n.kind = kindContainer ∧ ∃ a ns fs, dd = .progressiveContainer a ns fs) := by
  split at h; · cases h; exact Or.inl ⟨by assumption, rfl⟩
  split at h; · cases h; exact Or.inr (Or.inl ⟨by assumption, rfl⟩)
  split at h; · cases h; exact Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩))
  split at h; · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩)))
  split at h; · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩))))
  split at h
  · rename_i hk
    split at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩)))))))))
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, rfl⟩)))))
  split at h
  · simp only [Option.map_eq_some_iff] at h; obtain ⟨e, _, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, e, rfl⟩))))))
  split at h
  · rename_i hk
    simp only [Option.map_eq_some_iff] at h; obtain ⟨e, _, h⟩ := h
    split at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, e, rfl⟩))))))))))
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, e, rfl⟩)))))))
  split at h
  · rename_i hk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨_, _, ds, _, h⟩ := h
    split at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, _, _, ds, rfl⟩))))))))))
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, _, ds, rfl⟩))))))))
  · cases h

end Ssz.Proofs.Reference.TopComposes
