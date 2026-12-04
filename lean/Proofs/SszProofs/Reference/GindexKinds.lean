import SszProofs.Reference.GindexStep

/-!
Every loop turn of `Reference.gindexWalk` agrees with EthLib's step on the type
that a valid descriptor node describes (`step_rel`).
-/
namespace Ssz.Proofs.Reference.GindexKinds

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.GindexArith Ssz.Proofs.Reference.GindexEth Ssz.Proofs.Reference.MerkleNodes
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.GindexStep
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleFixed

/-- The element size the assembly uses is EthLib's item length. -/
theorem elem_size (D : Descriptor) (hN : AllValid D) (g j : Nat) (en : TypeNode) (ed : Desc)
    (hen : D.node? j = some en) (hd : D.desc g j = some ed) :
    (if en.kind ≤ kindBoolean then en.sszSize else 32) = ed.itemLength ∧ 1 ≤ ed.itemLength ∧
      ed.itemLength ≤ 32 ∧ Descriptor.isBasicKind en.kind = decide (en.kind ≤ kindBoolean) := by
  have hv := hN j (node_lt hen)
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g j en hen] at hd
  by_cases k1 : en.kind = kindUint
  · rw [if_pos k1] at hd; cases hd
    obtain ⟨hs, _, _, h1, h2⟩ := node_uint hv hen k1
    simp [k1, kindUint, kindBoolean, Desc.itemLength, hs, Descriptor.isBasicKind]
    omega
  rw [if_neg k1] at hd
  by_cases k2 : en.kind = kindBoolean
  · rw [if_pos k2] at hd; cases hd
    obtain ⟨hs, _⟩ := node_bool hv hen k2
    simp [k2, kindBoolean, Desc.itemLength, hs, Descriptor.isBasicKind]
  rw [if_neg k2] at hd
  have hne : ¬en.kind ≤ kindBoolean := by
    intro h
    have : en.kind = 0 := by simp [kindBoolean, kindUint] at h k1 k2; omega
    rw [this] at hd
    simp [kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector, kindList, kindContainer] at hd
  have hb : Descriptor.isBasicKind en.kind = false := by
    simp [Descriptor.isBasicKind, k1, k2]
  rw [if_neg hne, hb]
  simp only [hne, decide_false]
  have h32 : ed.itemLength = 32 := by
    split at hd; · cases hd; first | rfl | (split <;> rfl)
    split at hd; · cases hd; first | rfl | (split <;> rfl)
    split at hd; · cases hd; first | rfl | (split <;> rfl)
    split at hd; · cases hd; first | rfl | (split <;> rfl)
    split at hd
    · obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp hd; first | rfl | (split <;> rfl)
    split at hd
    · obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp hd; first | rfl | (split <;> rfl)
    split at hd
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hd
      obtain ⟨_, _, _, _, rfl⟩ := hd; first | rfl | (split <;> rfl)
    · cases hd
  rw [h32]
  exact ⟨rfl, by decide, by decide, trivial⟩

theorem not_basic {k : Nat} (h : k ≠ kindUint ∧ k ≠ kindBoolean) (h0 : k ≠ 0) : ¬k ≤ kindBoolean := by
  simp [kindUint, kindBoolean] at h ⊢; omega

end Ssz.Proofs.Reference.GindexKinds
