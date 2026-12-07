import SszProofs.RISCV64.ssz_encode_value.Delim
import SszProofs.RISCV64.ssz_encode_value.Fields

/-! Whether the whole call accepts (`OkTop`), in terms of the checked folds of the branch the
call takes. The refusing loops of the machine proof (`Acc70`, `AccP2`) are exactly these. -/

set_option maxHeartbeats 4000000

namespace Ssz.RISCV64.ssz_encode_value

open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.CallSite.EncodeChild

/-- The reference accepts the call. -/
def OkTop (C : Call) : Prop :=
  ∃ r, encodeValue (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .ok r

section
variable {C : Call}

theorem okTop_step (href : entry C.m C.a) :
    OkTop C ↔ ∃ r, encStepC (D C.m C.a) C.m (encWalkC (D C.m C.a) C.m (fuelC (D C.m C.a)))
      (nodeIndex C.m C.a) (slotRef C.m C.a) .empty = .ok r := by
  obtain ⟨hv, hsv⟩ := entry_parts href
  have hw := (Ssz.Proofs.Reference.EncodeComposes.encodeComposes C.m C.a.desc _ _ hv hsv.1 hsv.2.1).1
  have hw' : encStepC (D C.m C.a) C.m (encWalkC (D C.m C.a) C.m (fuelC (D C.m C.a)))
      (nodeIndex C.m C.a) (slotRef C.m C.a) .empty = encodeValue (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) := by
    have h := hw
    unfold encodeWalkC at h
    rw [valueFuel_eq] at h
    exact h
  unfold OkTop
  rw [hw']

/-- A part of a byte list or bit list, and every other leaf, accepts. -/
theorem partLeaf {D : Descriptor} {m : Crypto.Baseline.Memory} {childC : EncChildC} {n : TypeNode} {r b : Nat}
    (h : partBody m n r b = .leaf) (out : ByteArray) : ∃ x, encPartC D m childC n r b out = .ok x := by
  unfold partBody at h
  by_cases h1 : n.kind = kindContainer
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h4 : n.kind = kindByteList
  · exact ⟨_, by unfold encPartC; dsimp only; rw [if_neg h1, if_pos h4]⟩
  rw [if_neg h4] at h
  by_cases h6 : n.kind = kindBitList
  · exact ⟨_, by unfold encPartC; dsimp only; rw [if_neg h1, if_neg h4, if_pos h6]⟩
  rw [if_neg h6] at h; cases h

theorem okTop_leaf (href : entry C.m C.a)
    (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .leaf) : OkTop C := by
  rw [okTop_step href]
  unfold encBody at hb
  unfold encStepC; dsimp only
  by_cases hf : (slotRef C.m C.a).form ≠ formPlace
  · rw [if_pos hf] at hb ⊢
    by_cases hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
    · rw [if_pos hk] at hb; cases hb
    · rw [if_neg hk] at hb ⊢; exact partLeaf hb _
  · rw [if_neg hf] at hb ⊢
    by_cases hs : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize = 0
    · rw [if_pos hs] at hb ⊢; exact partLeaf hb _
    · rw [if_neg hs] at hb ⊢
      by_cases hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
      · rw [if_pos hk] at hb; cases hb
      · rw [if_neg hk] at hb ⊢
        by_cases hv : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindVector
        · rw [if_pos hv] at hb; cases hb
        · rw [if_neg hv]; exact ⟨_, rfl⟩

/-- A call of a vector or list accepts when its entries do. -/
theorem okTop_elems (href : entry C.m C.a) {e0 c a : Nat}
    (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .elems e0 c a) :
    OkTop C ↔ Ok60 C e0 c a := by
  rw [okTop_step href, stepC_elems hb]
  obtain ⟨hv, hsv⟩ := entry_parts href
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) := hv.2.2.2.2.2.2.2.2.1
  have hne : (D C.m C.a).NoEmptyVector := hv.2.2.2.2.2.2.2.2.2.2.2.1
  unfold encElemsC Ok60
  dsimp only
  by_cases hs : (nodeRec (D C.m C.a) e0).sszSize = 0
  · rw [if_neg (not_not.mpr hs)]
    have e : (List.range c) = List.range' 0 (c - 0) := by simp [List.range_eq_range']
    constructor
    · intro h _
      unfold Acc70
      rw [← e]
      exact h
    · intro h
      have := h hs
      unfold Acc70 at this
      rw [← e] at this
      exact this
  · rw [if_pos hs]
    refine ⟨fun _ h => absurd h hs, fun _ => ?_⟩
    split
    · exact ⟨_, rfl⟩
    · refine foldlM_ok_mem _ _ _ (fun o k hk => ?_)
      have hk' : k < c := List.mem_range.mp hk
      obtain ⟨cb, hok⟩ := (elems_ok hN hne hsv hb hk').2.2.1 hs
      exact ⟨o ++ cb, (hok.2.2.1 o).trans rfl⟩

/-- Pass 1 accepts: its children are of fixed-size types. -/
theorem pass1_ok (href : entry C.m C.a) {v : Nat}
    (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v) :
    ∃ r, encFixedPassC (encWalkC (D C.m C.a) C.m (fuelC (D C.m C.a))) v (fsOf C) .empty = .ok r := by
  obtain ⟨hv, hsv⟩ := entry_parts href
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) := hv.2.2.2.2.2.2.2.2.1
  have hne : (D C.m C.a).NoEmptyVector := hv.2.2.2.2.2.2.2.2.2.2.2.1
  unfold encFixedPassC
  refine foldlM_ok_mem _ _ _ (fun o f hf => ?_)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  by_cases hvar : fieldVariable (fsOf C)[k] = true
  · exact ⟨_, by beta_reduce; rw [if_pos hvar]⟩
  · obtain ⟨cb, ok, hok, hfx⟩ := fields_ok hN hne hsv hb k hk
    obtain ⟨cnode, hcn, hfv⟩ := field_node hN hsv.1 hb hk
    have hcs : cnode.sszSize ≠ 0 := by
      have h0 : fieldVariable (fsOf C)[k] = false := by simpa using hvar
      have := hfv; rw [h0] at this
      intro h0'; rw [h0'] at this; simp at this
    have hfs : (nodeRec (D C.m C.a) (fsOf C)[k].node).sszSize ≠ 0 := by
      rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hcn]; exact hcs
    have hok' := hfx hfs
    subst hok'
    refine ⟨o ++ cb, ?_⟩
    beta_reduce
    rw [if_neg hvar]
    exact (hok.2.2.1 o).trans rfl

/-- A call of a container accepts when pass 2 does. -/
theorem okTop_fields (href : entry C.m C.a) {v : Nat}
    (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v) :
    OkTop C ↔ AccP2 C v 0 := by
  rw [okTop_step href, stepC_fields hb]
  obtain ⟨r1, h1⟩ := pass1_ok href hb
  have hr1 : r1 = P2 C v 0 := by
    have e : P2 C v 0 = encFixedPass (FW C) v (fsOf C) .empty := by
      simp only [P2, varBefore, List.take_zero, List.foldl_nil]
    rw [e]
    unfold encFixedPassC at h1
    unfold encFixedPass
    refine Ssz.Proofs.Reference.EncodeWalk.foldlM_ok_eq _ _ (fun o x o' ho => ?_) _ _ _ h1
    by_cases hx : fieldVariable x = true
    · rw [if_pos hx] at ho ⊢; simp only [Except.ok.injEq] at ho; exact ho.symm
    · rw [if_neg hx] at ho ⊢; exact Ssz.Proofs.Reference.EncodeWalk.encWalkC_ok _ _ _ _ _ _ _ ho
  unfold encFieldsC
  dsimp only
  simp only [h1]
  unfold AccP2
  rw [← hr1, List.drop_zero]
  exact Iff.rfl

end

end Ssz.RISCV64.ssz_encode_value
