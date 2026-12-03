import SszProofs.RISCV64.ssz_child_level.Fin
import SszProofs.Reference.FrameContractLevel
import SszProofs.Reference.ChildShape
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.LevelBelow

/-! The reference side of `ssz_child_level`: the public values the code computes are the
child slot of the reference (`childSlot`), its node, and the walk fields of `childLevel`;
and the entry gives the load side conditions `Safe`. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0
open Ssz.Contract.ChildLevel
open Ssz.Proofs.Reference
open Ssz.Proofs.Reference.ChildSlot (childSlot)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 1000000

theorem walkEnd_eq (m : Bytes) : ∀ n v, walkEnd m n v = walkFrom m n v
  | 0, _ => rfl
  | n + 1, v => walkEnd_eq m n (v + u64At m v)

theorem mem_walkList (m : Bytes) : ∀ n v x, x ∈ walkList m n v → ∃ j, j < n ∧ x = walkFrom m j v
  | 0, _, x, h => by simp [walkList] at h
  | n + 1, v, x, h => by
    simp only [walkList, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_walkList m n _ x h
      exact ⟨j + 1, by omega, rfl⟩

/-- The walk start: `v0` is the walk value at `i0`. -/
theorem start_walk {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) :
    i0Of m a ≤ idx m a ∧ v0Of m a = walkFrom m (i0Of m a) (L m a).b := by
  have hL := he.2.1
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  unfold i0Of v0Of
  rw [hlv, hix, if_pos hm, if_pos hm]
  by_cases hc : idx m a < (L m a).walkI
  · rw [if_pos hc, if_pos hc]; exact ⟨by omega, rfl⟩
  · rw [if_neg hc, if_neg hc]
    exact ⟨by omega, Frame.walk_of_levelOf hL (idx m a) hm (by omega)⟩

/-- In variable mode the scan ends at nested value `index`. -/
theorem end_walk {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) :
    endOf m a = walkFrom m (idx m a) (L m a).b := by
  obtain ⟨hi, hv⟩ := start_walk he hm
  unfold endOf
  rw [walkEnd_eq, hv, idxOf_eq, ← MerkleLevels.walkFrom_add]
  congr 1
  change i0Of m a + (idx m a - i0Of m a) = idx m a
  omega

/-- The facts of a fields-mode level. -/
theorem fields_facts {m : Bytes} {a : Args} (he : entry m a) (h1 : (L m a).mode ≠ modeFixed)
    (h2 : (L m a).mode ≠ modeVariable) :
    ∃ n, (D m a).node? a.node = some n ∧ (L m a).a = (D m a).nodeAddr a.node ∧ (L m a).count = n.length ∧
      (L m a).mode = modeFields ∧
      a.node < (D m a).nodesCount ∧ n = nodeAt m ((D m a).nodeAddr a.node) ∧
      n.element + n.length ≤ (D m a).fieldsCount := by
  obtain ⟨⟨hv, -⟩, hL, -, -, -, -, hmode, -⟩ := he
  have hN : MerkleSeq.AllValid (D m a) := hv.2.2.2.2.2.2.2.2.1
  obtain ⟨e1, e2, e3, -⟩ := Frame.levelOf_shape hL
  have hmW : (valueLevel (D m a) m a.node a.slot).mode ≠ modePacked := by rw [← e1]; exact hmode
  obtain ⟨n, hn, hsh⟩ := ChildShape.level_shape (D m a) m hN a.node a.slot hL.1 hmW
  rcases hsh with ⟨hk, hmF, ha, hc⟩ | ⟨-, hmf, -, -⟩
  · have hi : a.node < (D m a).nodesCount := by
      unfold Descriptor.node? at hn; split at hn
      · assumption
      · cases hn
    obtain ⟨n', info, hn', -, -, -, -, -, -, -, -, hcont⟩ := hN a.node hi
    rw [hn] at hn'; cases hn'
    have hnat : n = nodeAt m ((D m a).nodeAddr a.node) := by
      unfold Descriptor.node? at hn; rw [if_pos hi] at hn; cases hn; rfl
    exact ⟨n, hn, by rw [e3, ha], by rw [e2, hc], by rw [e1, hmF], hi, hnat, (hcont hk).1⟩
  · rw [← e1] at hmf; rcases hmf with h | h
    · exact absurd h h1
    · exact absurd h h2

/-- The child slot and node the code computes are the reference's, and they fit in a u64. -/
theorem slot_ref {m : Bytes} {a : Args} (he : entry m a) :
    nodeOf m a = (D m a).nodeAddr (childSlot (D m a) m (L m a) (idx m a)).1 ∧
      sp0Of m a = (childSlot (D m a) m (L m a) (idx m a)).2.p ∧
      sbOf m a = (childSlot (D m a) m (L m a) (idx m a)).2.b ∧
      sformOf m a = (childSlot (D m a) m (L m a) (idx m a)).2.form ∧
      (childSlot (D m a) m (L m a) (idx m a)).2.p < 2 ^ 64 ∧ (childSlot (D m a) m (L m a) (idx m a)).2.b < 2 ^ 64 ∧
      (D m a).nodeAddr (childSlot (D m a) m (L m a) (idx m a)).1 < 2 ^ 64 ∧
      (childLevel (D m a) m (L m a) (idx m a)).2 =
        (if (L m a).mode = modeVariable then (idx m a, sp0Of m a) else ((L m a).walkI, (L m a).walkV)) := by
  have he0 := he
  have hnw := MerkleWalkBounds.ChildLevel.child_nowrap m a he
  obtain ⟨⟨hv, hctx⟩, hL, -, -, -, -, hmode, hk, -⟩ := he
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  have hlt : ∀ x, u64At m x < 2 ^ 64 := fun x => u64_lt m x
  obtain ⟨hna, -, hne⟩ := ChildShape.child_isNodeAddr m a.desc a.node a.slot (L m a) (idx m a) hv hL hmode hk
  have hnaL : (D m a).nodeAddr (childSlot (D m a) m (L m a) (idx m a)).1 < 2 ^ 64 := by
    obtain ⟨j, hj, he'⟩ := hna
    have e2 : (D m a).nodeAddr (childSlot (D m a) m (L m a) (idx m a)).1 = (D m a).nodeAddr j := he'
    rw [e2]
    obtain ⟨dA, dF, -, -, h1, -, h2, -⟩ := hv
    unfold Fits at dF
    simp only [fieldStride, nodeStride] at h1 h2
    unfold Descriptor.nodeAddr nodeStride
    have hb : (D m a).base = a.desc := rfl
    rw [hb]; unfold D at *; omega
  have hne' : (L m a).mode = modeFixed ∨ (L m a).mode = modeVariable →
      (L m a).a = (D m a).nodeAddr (childSlot (D m a) m (L m a) (idx m a)).1 := hne
  have hnw2 : (L m a).mode = modeFields → (childSlot (D m a) m (L m a) (idx m a)).2.p < 2 ^ 64 := hnw.2.1
  have hcf := ChildSlot.childSlot_fixed (D m a) m (L m a) (idx m a)
  have hcv := ChildSlot.childSlot_var (D m a) m (L m a) (idx m a)
  have hcF := ChildSlot.childSlot_fields (D m a) m (L m a) (idx m a)
  generalize childSlot (D m a) m (L m a) (idx m a) = c at hnaL hne' hnw2 hcf hcv hcF ⊢
  by_cases h1 : (L m a).mode = modeFixed
  · have hc := hcf h1
    have hnv : (L m a).mode ≠ modeVariable := by rw [h1]; decide
    have hF : ¬IsF m a := fun h => h.1 (by rw [hlv]; exact h1)
    have hp := hnw.1 h1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnaL, ?_⟩
    · unfold nodeOf; rw [if_neg hF, hlv]; exact hne' (Or.inl h1)
    · unfold sp0Of; rw [hlv, hix, if_pos h1, hc]
    · unfold sbOf; rw [hlv, hix, if_pos h1, hc]
    · unfold sformOf; rw [hlv, if_neg hnv, hc]
    · rw [hc]; exact hp
    · rw [hc]; exact hp
    · unfold childLevel; rw [if_pos h1, if_neg hnv]
  by_cases h2 : (L m a).mode = modeVariable
  · have hc := hcv h2
    have hF : ¬IsF m a := fun h => h.2 (by rw [hlv]; exact h2)
    have hp := (hnw.2.2 h2 (idx m a) hk).1
    have hend := end_walk he0 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnaL, ?_⟩
    · unfold nodeOf; rw [if_neg hF, hlv]; exact hne' (Or.inr h2)
    · unfold sp0Of; rw [hlv, if_neg h1, if_pos h2, hc]; exact hend
    · unfold sbOf; rw [hlv, if_neg h1, if_pos h2, hc]; exact hend
    · unfold sformOf; rw [hlv, if_pos h2, hc]
    · rw [hc]; exact hp
    · rw [hc]; exact hp
    · rw [if_pos h2, Frame.childLevel_snd_var _ m _ _ h2 (Frame.walk_of_levelOf hL (idx m a) h2)]
      unfold sp0Of; rw [hlv, if_neg h1, if_pos h2, hend]
  · obtain ⟨n, hn, ha, hcnt, hmF, hi, hnat, hfc⟩ := fields_facts he0 h1 h2
    have hF : IsF m a := ⟨by rw [hlv]; exact h1, by rw [hlv]; exact h2⟩
    have hkf : n.element + idx m a < (D m a).fieldsCount := by omega
    have hnI : (D m a).nodeIndex (L m a).a = a.node := by rw [ha, MerkleLevels.nodeIndex_nodeAddr]
    have hf : ((D m a).field? (n.element + idx m a)).getD default =
        fieldAt m ((D m a).fieldAddr (n.element + idx m a)) := by
      unfold Descriptor.field?; rw [if_pos hkf]; rfl
    have hc : c = ((fieldAt m ((D m a).fieldAddr (n.element + idx m a))).node,
        ⟨(L m a).b + (fieldAt m ((D m a).fieldAddr (n.element + idx m a))).memOffset, (L m a).b, formPlace⟩) := by
      rw [hcF hmF]
      simp only [hnI, hn, Option.getD_some, hf]
    have hel : elemOf m a = n.element := by
      unfold elemOf; rw [if_pos hF, hlv, ha, hnat]; rfl
    have hfr : frOf m a = (D m a).fieldAddr (n.element + idx m a) := by
      unfold frOf fldsOf; rw [if_pos hF, hel, hix, hctx.2.2.2.1]
      unfold Descriptor.fieldAddr fieldStride; rfl
    have hmo : moOf m a = (fieldAt m ((D m a).fieldAddr (n.element + idx m a))).memOffset := by
      unfold moOf; rw [if_pos hF, hfr]; rfl
    have hfn : fnodeOf m a = (fieldAt m ((D m a).fieldAddr (n.element + idx m a))).node := by
      unfold fnodeOf; rw [if_pos hF, hfr]; rfl
    have hp := hnw2 hmF
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnaL, ?_⟩
    · unfold nodeOf nodesOf; rw [if_pos hF, if_pos hF, hfn, hctx.2.2.1, hc]
      unfold Descriptor.nodeAddr nodeStride; rfl
    · unfold sp0Of; rw [hlv, if_neg h1, if_neg h2, hmo, hc]
    · unfold sbOf; rw [hlv, if_neg h1, if_neg h2, hc]
    · unfold sformOf; rw [hlv, if_neg h2, hc]
    · exact hp
    · rw [hc]; exact hlt _
    · unfold childLevel; rw [if_neg h1, if_neg h2, if_neg h2]

/-! ## Load side conditions from the entry -/

theorem rd_bytes {m : Bytes} {a : Args} {x B n : Nat} (hx : x % 8 = 0) (hB : B ≤ x) (hn : x + 8 ≤ B + n)
    (hfit : B + n ≤ 2 ^ 64) (hrd : ∀ p, Within B n p → readable m a p) : ReadOk m a x :=
  ⟨hx, by omega, fun i hi => hrd _ (by unfold Within; rw [toNat_of (by omega)]; omega)⟩

theorem rd_desc {m : Bytes} {a : Args} (he : entry m a) {x : Nat} (hx : x % 8 = 0) (hB : a.desc ≤ x)
    (hn : x + 8 ≤ a.desc + (D m a).size) : ReadOk m a x := by
  have hF := he.1.1.2.1
  unfold Fits at hF
  exact rd_bytes hx hB hn hF fun p hp => Or.inl (Or.inl hp)

theorem rd_ctx {m : Bytes} {a : Args} (he : entry m a) {k : Nat} (hk : k ≤ 56) (hk8 : k % 8 = 0) :
    ReadOk m a (a.ctx + k) := by
  obtain ⟨cA, cF, -⟩ := he.1.2
  unfold Fits at cF
  exact rd_bytes (by omega) (by omega) (by omega) cF fun p hp => Or.inl (Or.inr (Or.inl hp))

/-- A size header that the scan reads. -/
theorem rd_walk {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) {j : Nat}
    (hj : j < (L m a).count) : ReadOk m a (walkFrom m j (L m a).b) := by
  obtain ⟨⟨hv, -⟩, hL, -, -, -, -, hmode, -⟩ := he
  have hN : MerkleSeq.AllValid (D m a) := hv.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hsv, hsp⟩ := ChildMain.child_slot m a.desc a.node a.slot (L m a) j hv hL hmode hj
  rw [ChildSlot.childSlot_var _ m _ _ hm] at hsv hsp
  generalize walkFrom m j (L m a).b = w at hsv hsp ⊢
  dsimp only at hsv hsp
  obtain ⟨hi, hsome, hal, hfits⟩ := hsv
  obtain ⟨c, hc⟩ := MerkleLinks.node_some (descriptorAt m a.desc) _ hi
  generalize (descriptorAt m a.desc).nodeIndex (L m a).a = i at hc hsome hal hfits hsp
  have hne : formNested ≠ formPlace := by decide
  unfold SlotAligned at hal
  rw [if_neg (fun h => hne h.1)] at hal
  unfold SlotFits at hfits
  simp only [hc, Option.getD_some, if_neg hne] at hfits
  unfold slotValue at hsome
  rw [hc] at hsome
  simp only [if_neg hne] at hsome
  split at hsome
  · next hs =>
    split at hsome
    · next hvf =>
      have h8 := MerkleWalkBounds.node_vf_ge (descriptorAt m a.desc) hN i c hc hs.1
      unfold Fits at hfits
      refine rd_bytes (B := w) (n := u64At m w) hal.1 (le_refl _) (by omega) hfits.1 fun p hp => ?_
      right; right; right
      apply hsp
      unfold slotSpan
      simp only [hc, Option.getD_some, if_neg hne]
      exact hp
    · simp at hsome
  · simp at hsome

theorem rd_field {e : Machine.Env} {m : Bytes} {a : Args} (he : entry m a) (h1 : (L m a).mode ≠ modeFixed)
    (h2 : (L m a).mode ≠ modeVariable) {k : Nat} (hk : k ≤ 24) (hk8 : k % 8 = 0) :
    ReadOk m a ((pubOf e m a).flds + 32 * ((pubOf e m a).elem + (pubOf e m a).idx) + k) := by
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  obtain ⟨n, -, ha, hcnt, -, -, hnat, hfc⟩ := fields_facts he h1 h2
  have hkc : idx m a < (L m a).count := he.2.2.2.2.2.2.2.1
  have hF : IsF m a := ⟨by rw [hlv]; exact h1, by rw [hlv]; exact h2⟩
  have hel : elemOf m a = n.element := by
    unfold elemOf; rw [if_pos hF, hlv, ha, hnat]; rfl
  have hfr : (pubOf e m a).flds + 32 * ((pubOf e m a).elem + (pubOf e m a).idx) =
      a.desc + (D m a).fieldsOffset + 32 * (n.element + idx m a) := by
    show fldsOf m a + 32 * (elemOf m a + idxOf m a) = _
    unfold fldsOf; rw [if_pos hF, hel, hix, he.1.2.2.2.2.1]; rfl
  rw [hfr]
  obtain ⟨dA, dF, -, noA, h1', foA, h2', -⟩ := he.1.1
  simp only [nodeStride, fieldStride] at h1' h2'
  unfold D at *
  exact rd_desc he (by omega) (by omega) (by show _ ≤ a.desc + (descriptorAt m a.desc).size; omega)

theorem safe_of {e : Machine.Env} {m : Bytes} {a : Args} (he : entry m a) : Safe m a (pubOf e m a) := by
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  have hk : idx m a < (L m a).count := he.2.2.2.2.2.2.2.1
  have hv := he.1.1
  obtain ⟨dA, dF, -, noA, h1, foA, h2, -⟩ := hv
  simp only [nodeStride, fieldStride] at h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm x hx
    have hm' : (L m a).mode = modeVariable := by rw [← hlv]; exact hm
    obtain ⟨hi, hv0⟩ := start_walk he hm'
    have hx' : x ∈ walkList m (idxOf m a - i0Of m a) (v0Of m a) := by
      have : (pubOf e m a).vs = vsOf m a := rfl
      rw [this] at hx; unfold vsOf at hx; rw [hlv, if_pos hm'] at hx; exact hx
    obtain ⟨j, hj, rfl⟩ := mem_walkList m _ _ x hx'
    rw [hv0, ← MerkleLevels.walkFrom_add]
    rw [hix] at hj
    exact rd_walk he hm' (by omega)
  · intro m1 m2
    obtain ⟨n, -, ha, hcnt, -, hi, -, -⟩ := fields_facts he (by rw [← hlv]; exact m1) (by rw [← hlv]; exact m2)
    show ReadOk m a ((lvOf m a).a + 16)
    rw [hlv, ha]
    unfold Descriptor.nodeAddr nodeStride
    have hb : (D m a).base = a.desc := rfl
    have : 72 * a.node + 72 ≤ 72 * (D m a).nodesCount := by omega
    exact rd_desc he (by rw [hb]; unfold D at *; omega) (by rw [hb]; omega) (by rw [hb]; unfold D at *; omega)
  · intro _ _; simpa using rd_ctx he (k := 0) (by decide) (by decide)
  · intro _ _; exact rd_ctx he (k := 8) (by decide) (by decide)
  · intro m1 m2
    simpa using rd_field (e := e) he (by rw [← hlv]; exact m1) (by rw [← hlv]; exact m2) (k := 0) (by decide) (by decide)
  · intro m1 m2
    exact rd_field (e := e) he (by rw [← hlv]; exact m1) (by rw [← hlv]; exact m2) (k := 8) (by decide) (by decide)

end Ssz.RISCV64.ssz_child_level
