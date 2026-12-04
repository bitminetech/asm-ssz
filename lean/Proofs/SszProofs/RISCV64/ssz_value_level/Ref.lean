import SszProofs.RISCV64.ssz_value_level.Ram

/-! The `Level` the RISC-V code computes (`asmLevel`, 64-bit arithmetic) is the
branch-level reference `valueLevelWalk`, when no 64-bit sum wraps.

The sums are bounded by the entry and the RAM window of the board. `PartBelow`
(the part address of an in-place variable-size slot is below 2^64) follows from the
strict `SlotFits` of the entry: `LevelBounds.value_level_partBelow`. -/

namespace Ssz.RISCV64.ssz_value_level

open Ssz.Contract.ValueLevel
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.Proofs.Reference

local notation "ofN" => BitVec.ofNat 64

/-- The part address of a `SSZ_FORM_PLACE` slot of a variable-size type is below 2^64. -/
def PartBelow (m : Bytes) (a : Args) : Prop :=
  (slotRef m a).form = formPlace → (((D m a).node? (nodeIndex m a)).getD default).sszSize = 0 →
    (slotRef m a).b + partOffset m (slotRef m a).p < 2 ^ 64

theorem pk_eq (L : Level) (addr len : Nat) (h : len ≤ 2 ^ 32) : pk L addr len = vlPacked L addr len := by
  unfold pk vlPacked modePacked
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Label 30 against `vlElements`. -/
theorem el_eq {m : Bytes} {a : Args} {i : Nat} (F : DFacts m a i) (L : Level) (start cnt : Nat)
    (hk : (nodeAt m a.node).kind = 7 ∨ (nodeAt m a.node).kind = 8)
    (hu : usesElem (pubOf m a).form (pubOf m a).kind (pubOf m a).ssz)
    (hb : (vlElements (D m a) L (nodeAt m a.node).element start cnt).mode = modePacked →
      (vlElements (D m a) L (nodeAt m a.node).element start cnt).b ≤ 2 ^ 32) :
    el m (pubOf m a) L (eAddr (pubOf m a).nodes (pubOf m a).elem) start cnt =
      vlElements (D m a) L (nodeAt m a.node).element start cnt := by
  have he := elem_lt F.all (node_eq F) hk
  obtain ⟨-, -, -, pe, -, -, pn, -, -⟩ := pub_node (m := m) (a := a)
  have hea : eAddr (pubOf m a).nodes (pubOf m a).elem = (D m a).nodeAddr (nodeAt m a.node).element := by
    rw [pn, pe, F.nodes]; unfold eAddr Descriptor.nodeAddr nodeStride; rfl
  have hen : (D m a).node? (nodeAt m a.node).element = some (nodeAt m ((D m a).nodeAddr (nodeAt m a.node).element)) := by
    unfold Descriptor.node?; rw [if_pos he]; rfl
  have hes : (pubOf m a).eSsz = (nodeAt m ((D m a).nodeAddr (nodeAt m a.node).element)).sszSize ∧
      (pubOf m a).eKind = (nodeAt m ((D m a).nodeAddr (nodeAt m a.node).element)).kind := by
    rw [← hea]
    have hu' := hu
    unfold pubOf at hu' ⊢
    dsimp only at hu' ⊢
    rw [if_pos hu', if_pos hu']
    exact ⟨rfl, rfl⟩
  rw [hea]
  unfold vlElements at hb ⊢
  rw [hen] at hb ⊢
  simp only [Option.getD_some] at hb ⊢
  unfold el
  rw [hes.1, hes.2]
  rw [show u64At m ((D m a).nodeAddr (nodeAt m a.node).element + 32) =
    (nodeAt m ((D m a).nodeAddr (nodeAt m a.node).element)).memSize from rfl]
  generalize nodeAt m ((D m a).nodeAddr (nodeAt m a.node).element) = en at *
  by_cases h0 : en.sszSize = 0
  · simp only [h0, if_true]; rfl
  · simp only [h0, if_false] at hb ⊢
    by_cases h2 : en.kind ≤ 2
    · simp only [kindBoolean, h2, if_true] at hb ⊢
      have hb' : cnt * en.sszSize ≤ 2 ^ 32 := by
        have := hb (by simp [vlPacked, modePacked]); simpa [vlPacked] using this
      rw [Nat.mod_eq_of_lt (by omega)]
      exact pk_eq _ _ _ hb'
    · simp only [kindBoolean, h2, if_false]
      rfl

theorem levelDepth_spine : levelDepth chunksSpine = depthSpine := by
  unfold levelDepth bitLength chunksSpine depthSpine
  decide +kernel

theorem levelDepth_le (c : Nat) (h : c ≤ 2 ^ 63) : levelDepth c ≤ 63 := by
  unfold levelDepth bitLength
  split
  · omega
  · rename_i h0
    have := (Nat.log2_lt h0).2 (by omega : c - 1 < 2 ^ 63)
    omega

/-- A valid node that is not progressive has at most `2 ^ 63` chunks (`NodeValid`, conjunct (b)). -/
theorem node_chunks_le {D : Descriptor} {i : Nat} (hv : D.NodeValid i) {n : TypeNode}
    (hn : D.node? i = some n) (hs : n.chunks ≠ chunksSpine) : n.chunks ≤ 2 ^ 63 := by
  obtain ⟨n', info, hn', -, -, -, -, -, -, -, -, -, -, hb, -⟩ := hv
  rw [hn] at hn'; cases hn'
  exact hb hs

/-- The node of a valid descriptor: a progressive node has `chunks = chunksSpine`, any other
node has at most `2 ^ 63` chunks. -/
theorem chunks_dichotomy {m : Bytes} {a : Args} {i : Nat} (F : DFacts m a i) :
    (nodeAt m a.node).chunks = chunksSpine ∨ (nodeAt m a.node).chunks ≤ 2 ^ 63 := by
  by_cases hs : (nodeAt m a.node).chunks = chunksSpine
  · exact Or.inl hs
  · exact Or.inr (node_chunks_le (F.all i F.hi) (node_eq F) hs)

/-- Label 40 against `vlContainer`: a progressive container (`chunks = SSZ_CHUNKS_SPINE`, depth 64)
goes to positions mode, any other to fields mode. -/
theorem flx_eq {m : Bytes} {a : Args} {i : Nat} (F : DFacts m a i) (L : Level) (addr : Nat)
    (hk : (nodeAt m a.node).kind = 9) (hd : L.depth = levelDepth (nodeAt m a.node).chunks) :
    flx m a (pubOf m a) L addr = vlContainer (D m a) L i addr := by
  obtain ⟨pk, ps, pc, pe, pp, pf, pn, pl, pfl⟩ := pub_node (m := m) (a := a)
  unfold vlContainer flx
  rw [node_eq F]
  simp only [Option.getD_some]
  rw [pc]
  by_cases hs : (nodeAt m a.node).chunks = spineChunks
  · have hd64 : L.depth = depthSpine := by rw [hd, hs]; exact levelDepth_spine
    rw [if_pos hs, if_pos hd64]
    obtain ⟨hlen, hend⟩ := (F.all i F.hi).container_fields (node_eq F) (by rw [hk]; rfl)
    have hlast : (D m a).lastPosition (nodeAt m a.node) =
        u64At m (lastFlag (pubOf m a)) / 256 := by
      unfold Descriptor.lastPosition Descriptor.field? lastFlag
      rw [if_pos (by omega), pl, pe, pfl, F.fields]
      simp only [Option.getD_some, TypeField.position, fieldAt, fieldPositionShift, Descriptor.fieldAddr]
      rfl
    unfold sp vlPositions
    rw [hlast, F.node]
    rfl
  · have hd63 : L.depth ≠ depthSpine := by
      have := levelDepth_le _ (by
        rcases chunks_dichotomy F with h | h
        · exact absurd h hs
        · exact h)
      rw [hd]; unfold depthSpine; omega
    rw [if_neg hs, if_neg hd63]
    unfold fl vlFields; rw [← F.node]; rfl

theorem pk_kinds {m : Bytes} {a : Args} : (pubOf m a).kind = (nodeAt m a.node).kind := (pub_node).1

/-- Label 20 against `vlPart`. -/
theorem pt_eq {m : Bytes} {a : Args} {i : Nat} (F : DFacts m a i) (L : Level) (r bb : Nat)
    (hd : L.depth = levelDepth (nodeAt m a.node).chunks)
    (hlt : bb + u64At m r < 2 ^ 64)
    (hu : (nodeAt m a.node).kind ≠ 9 → (nodeAt m a.node).kind ≠ 4 → (nodeAt m a.node).kind ≠ 6 →
      usesElem (pubOf m a).form (pubOf m a).kind (pubOf m a).ssz)
    (h78 : (nodeAt m a.node).kind ≠ 9 → (nodeAt m a.node).kind ≠ 4 → (nodeAt m a.node).kind ≠ 6 →
      (nodeAt m a.node).kind = 7 ∨ (nodeAt m a.node).kind = 8)
    (hb : (vlPart (D m a) L i (bb + u64At m r) (u64At m (r + 8))).mode = modePacked →
      (vlPart (D m a) L i (bb + u64At m r) (u64At m (r + 8))).b ≤ 2 ^ 32) :
    pt m a (pubOf m a) L r bb = vlPart (D m a) L i (bb + u64At m r) (u64At m (r + 8)) := by
  unfold pt
  unfold vlPart at hb ⊢
  rw [node_eq F] at hb ⊢
  simp only [Option.getD_some] at hb ⊢
  rw [Nat.mod_eq_of_lt hlt, pk_kinds]
  simp only [kindContainer, kindByteList, kindBitList, kindList] at hb ⊢
  by_cases k9 : (nodeAt m a.node).kind = 9
  · simp only [k9, if_true]; exact flx_eq F L _ k9 hd
  simp only [k9, if_false] at hb ⊢
  by_cases k4 : (nodeAt m a.node).kind = 4
  · simp only [k4, if_true] at hb ⊢
    have := hb (by simp [vlPacked, modePacked]); simp only [vlPacked] at this
    exact pk_eq _ _ _ this
  simp only [k4, if_false] at hb ⊢
  by_cases k6 : (nodeAt m a.node).kind = 6
  · simp only [k6, if_true] at hb ⊢
    have := hb (by simp [vlPacked, modePacked]); simp only [vlPacked] at this
    rw [Nat.mod_eq_of_lt (by omega)]
    exact pk_eq _ _ _ this
  simp only [k6, if_false] at hb ⊢
  have hu' := hu k9 k4 k6
  have hk := h78 k9 k4 k6
  by_cases k8 : (nodeAt m a.node).kind = 8
  · simp only [k8, if_true] at hb ⊢
    exact el_eq F _ _ _ hk hu' hb
  · simp only [k8, if_false] at hb ⊢
    exact el_eq F _ _ _ hk hu' hb

end Ssz.RISCV64.ssz_value_level
