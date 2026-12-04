import SszProofs.X86_64.ssz_value_level.Out20

/-! What a valid slot gives the run: the `PartRef` of a part kind is readable and
below 2^64, and the node kind is one a part can hold. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

abbrev P (m : Bytes) (a : Args) : Nat := u64At m a.slot
abbrev B (m : Bytes) (a : Args) : Nat := u64At m (a.slot + 8)
abbrev F (m : Bytes) (a : Args) : Nat := u64At m (a.slot + 16)

theorem slotRef_eq : slotRef m a = ⟨P m a, B m a, F m a⟩ := rfl

/-- A slot not in place: a variable-size value with its size header at `p`. -/
theorem slot_nested (hF : F m a ≠ 0) :
    (nodeAt m a.node).sszSize = 0 ∧ P m a + u64At m (P m a) ≤ 2 ^ 64 ∧
      (∀ q, Within (P m a) (u64At m (P m a)) q → readable m a q) ∧
      (K m a ≠ 9 → 24 ≤ u64At m (P m a) ∧ (K m a = 4 ∨ K m a = 6 ∨ K m a = 7 ∨ K m a = 8)) := by
  obtain ⟨_, hsome, _, hfits⟩ := h.slotValid
  have hn := h.node_some
  have hf : (slotRef m a).form ≠ formPlace := hF
  unfold slotValue at hsome
  rw [hn] at hsome
  simp only [if_neg hf] at hsome
  split at hsome
  rotate_left; · simp at hsome
  rename_i hv
  split at hsome
  rotate_left; · simp at hsome
  rename_i hvf
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  have hfit : P m a + u64At m (P m a) ≤ 2 ^ 64 := by
    unfold SlotFits at hfits; rw [h.node_eq] at hfits; simp only [if_neg hf] at hfits; exact hfits.1
  refine ⟨hv.1, hfit, fun q hq => Or.inr (Or.inr ?_), fun hk9 => ?_⟩
  · unfold slotSpan; simp only [if_neg hf]; exact hq
  · obtain ⟨r', a', cap, cnt, y, hy⟩ := Ssz.Proofs.Reference.ChildShape.var_part _ m _ _ _ _ x _ hn hk9 hx
    obtain ⟨_, hk⟩ := Ssz.Proofs.Reference.ChildFields.part_kind _ m _ _ _ _ _ _ _ hn hy
    have hk' : K m a = 4 ∨ K m a = 6 ∨ K m a = 7 ∨ K m a = 8 := by
      rcases hk with k | k | k | k | k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr k))
      · exact absurd k hk9
    have v24 := var_vf24 h.allValid _ _ hn hv.1 (by
      rcases hk' with k | k | k | k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr k)))
    refine ⟨?_, hk'⟩
    have : (nodeAt m a.node).valueFixed ≤ u64At m (P m a) := hvf
    omega

/-- A slot in place of a variable-size type: a `PartRef` at `p`. -/
theorem slot_place_part (hF : F m a = 0) (hS : (nodeAt m a.node).sszSize = 0) :
    P m a + 16 ≤ 2 ^ 64 ∧ (∀ q, Within (P m a) 16 q → readable m a q) ∧
      (K m a = 4 ∨ K m a = 6 ∨ K m a = 7 ∨ K m a = 8 ∨ K m a = 9) := by
  obtain ⟨_, hsome, _, hfits⟩ := h.slotValid
  have hn := h.node_some
  have hf : (slotRef m a).form = formPlace := hF
  have hs' : ¬(nodeAt m a.node).sszSize ≠ 0 := by simp [hS]
  unfold slotValue at hsome
  rw [hn] at hsome
  simp only [if_pos hf, if_neg hs'] at hsome
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨_, hk⟩ := Ssz.Proofs.Reference.ChildFields.part_kind _ m _ _ _ _ _ _ _ hn hx
  have hfit : P m a + 16 ≤ 2 ^ 64 := by
    unfold SlotFits at hfits; rw [h.node_eq] at hfits; simp only [if_pos hf, if_neg hs'] at hfits; exact hfits.1
  refine ⟨hfit, fun q hq => Or.inr (Or.inr ?_), hk⟩
  unfold slotSpan; rw [h.node_eq]; simp only [if_pos hf, if_neg hs']; exact Or.inl hq

/-- A container node has a field and its field records lie in the field table. (From `NodeValid`;
the non-emptiness is in `Builder.info`, which refuses a container with no fields.) -/
theorem container_fields (hk : K m a = 9) :
    1 ≤ u64At m (a.node + 8) ∧ u64At m (a.node + 16) + u64At m (a.node + 8) ≤ (D m a).fieldsCount := by
  -- contracts-merkle's `Descriptor.NodeValid.container_fields` (staged, posted in NOTES.md)
  sorry -- TODO when contracts-merkle lands: exact Descriptor.NodeValid.container_fields (h.allValid _ h.node_index.1) h.node_some hk

end Setup

end Ssz.X86_64.ssz_value_level
