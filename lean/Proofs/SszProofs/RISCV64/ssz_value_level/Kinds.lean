import SszProofs.RISCV64.ssz_value_level.Safe

/-! What a valid slot says about its node: the kinds a `PartRef` can name, the
`value_fixed` of a variable-size type other than a container, the offset of a nested
value's part, and the element node of a vector or list. -/

namespace Ssz.RISCV64.ssz_value_level

open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference
open Ssz.Proofs.Reference

/-- The kinds of a variable-size node whose part a reader accepts. -/
theorem rp_kinds {D : Descriptor} {m : Bytes} {f i x cap cnt : Nat} {n : TypeNode} (hn : D.node? i = some n)
    (h : (readPart D m (f + 1) i x cap cnt).isSome = true) :
    n.sszSize = 0 ∧ (n.kind = 4 ∨ n.kind = 6 ∨ n.kind = 7 ∨ n.kind = 8 ∨ n.kind = 9) := by
  rw [readPart] at h
  simp only [hn, Option.bind_eq_bind, Option.bind_some] at h
  refine ⟨?_, ?_⟩
  · by_contra hs; simp [hs] at h
  · by_contra hk
    simp only [not_or] at hk
    obtain ⟨k4, k6, k7, k8, k9⟩ := hk
    simp [kindByteList, kindBitList, kindList, kindVector, kindContainer, k4, k6, k7, k8, k9] at h

theorem fuel_succ (D : Descriptor) : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega

/-- A valid slot of node `i`: the kinds of a part, and the size and part of a nested value. -/
theorem sv_facts {D : Descriptor} {m : Bytes} {i : Nat} {s : SlotRef} {n : TypeNode} (hn : D.node? i = some n)
    (hs : (slotValue D m i s).isSome = true) :
    (s.form = formPlace → n.sszSize = 0 →
      (n.kind = 4 ∨ n.kind = 6 ∨ n.kind = 7 ∨ n.kind = 8 ∨ n.kind = 9)) ∧
    (s.form ≠ formPlace → n.sszSize = 0 ∧ n.valueFixed ≤ u64At m s.p ∧
      (n.kind ≠ 9 → partOffset m (s.p + 8) ≤ u64At m s.p ∧ (n.kind = 4 ∨ n.kind = 6 ∨ n.kind = 7 ∨ n.kind = 8))) := by
  unfold slotValue at hs
  rw [hn] at hs
  dsimp only at hs
  refine ⟨fun hf hz => ?_, fun hf => ?_⟩
  · rw [if_pos hf, if_neg (by simpa using hz), fuel_succ] at hs
    exact (rp_kinds hn hs).2
  · rw [if_neg hf] at hs
    split at hs
    · next hc =>
      split at hs
      · next hv =>
        refine ⟨hc.1, hv, fun hk => ?_⟩
        rw [fuel_succ, readVar] at hs
        simp only [hn, Option.bind_eq_bind, Option.bind_some] at hs
        rw [if_neg (by simpa using hc.1), if_neg (by simpa [kindContainer] using hk)] at hs
        split at hs
        · next ho =>
          rw [show 4 * D.nodesCount + 7 = (4 * D.nodesCount + 6) + 1 by omega] at hs
          have := (rp_kinds hn hs).2
          refine ⟨ho.2.2, ?_⟩
          omega
        · simp at hs
      · simp at hs
    · simp at hs

/-- A variable-size node other than a container has `value_fixed` 24. -/
theorem vf24 {D : Descriptor} (hN : Ssz.Proofs.ValueCover.AllValid D) {j : Nat} {c : TypeNode} (hc : D.node? j = some c)
    (hs : c.sszSize = 0) (hk : c.kind ≠ 9) : c.valueFixed = 24 := by
  obtain ⟨x, hx, h1, -, h3⟩ := Ssz.Proofs.ValueCover.node_info D hN j c hc
  rw [h3]
  rw [Ssz.Proofs.ValueCover.info_succ D _ j c hc] at hx
  by_cases k1 : c.kind = kindBoolean
  · rw [if_pos k1] at hx; cases hx; simp [Builder.finish] at h1 ⊢; omega
  rw [if_neg k1] at hx
  by_cases k2 : c.kind = kindUint
  · rw [if_pos k2] at hx
    split at hx
    · cases hx; simp only [Builder.finish] at h1 ⊢; simp [← h1, hs]
    · cases hx
  rw [if_neg k2] at hx
  by_cases k3 : c.kind = kindByteVector
  · rw [if_pos k3] at hx; cases hx; simp only [Builder.finish] at h1 ⊢; simp [← h1, hs]
  rw [if_neg k3] at hx
  by_cases k4 : c.kind = kindByteList
  · rw [if_pos k4] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k4] at hx
  by_cases k5 : c.kind = kindBitVector
  · rw [if_pos k5] at hx; cases hx; simp only [Builder.finish] at h1 ⊢; simp [← h1, hs]
  rw [if_neg k5] at hx
  by_cases k6 : c.kind = kindBitList
  · rw [if_pos k6] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k6] at hx
  by_cases k7 : c.kind = kindVector ∨ c.kind = kindList
  · rw [if_pos k7] at hx
    cases hen : D.node? c.element with
    | none => simp [hen, bind] at hx
    | some en =>
    cases he : Builder.info D D.nodesCount c.element with
    | none => simp [hen, he, bind] at hx
    | some e =>
    simp only [hen, he, bind, Option.bind_some, pure] at hx
    split at hx
    · cases hx; simp only [Builder.finish] at h1 ⊢; simp [← h1, hs]
    · cases hx; simp [Builder.finish]
  rw [if_neg k7, if_neg (by simpa [kindContainer] using hk)] at hx
  cases hx

/-- The element of a vector or list node is a node of the descriptor. -/
theorem elem_lt {D : Descriptor} (hN : Ssz.Proofs.ValueCover.AllValid D) {j : Nat} {c : TypeNode} (hc : D.node? j = some c)
    (hk : c.kind = 7 ∨ c.kind = 8) : c.element < D.nodesCount := by
  obtain ⟨c', x, hc', -, -, -, -, -, -, -, hvl, -⟩ := hN j (Ssz.Proofs.ValueCover.node_lt hc)
  rw [hc] at hc'; cases hc'
  exact (hvl (by simpa [kindVector, kindList] using hk)).2

end Ssz.RISCV64.ssz_value_level
