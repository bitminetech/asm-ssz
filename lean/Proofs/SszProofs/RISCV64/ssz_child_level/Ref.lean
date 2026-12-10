import SszProofs.RISCV64.ssz_child_level.Fin
import SszProofs.RISCV64.ssz_child_level.Shape

/-! The reference side of `ssz_child_level`: the public values the code computes are the
child slot of the reference (`csOf`), its node, and the walk fields of `childLevel`;
and the entry gives the load side conditions `Safe`. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0
open Ssz.Contract.ChildLevel
open Ssz.Proofs.Reference.ChildPositions (nodeIndex_addr)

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

theorem node_nat {m : Bytes} {a : Args} {i : Nat} {n : TypeNode} (hn : (D m a).node? i = some n)
    (hi : i < (D m a).nodesCount) : n = nodeAt m ((D m a).nodeAddr i) := by
  have h0 := hn
  unfold Descriptor.node? at h0
  rw [if_pos hi] at h0
  exact (Option.some.inj h0).symm

theorem childGap_false_of_ne {D : Descriptor} {L : Level} {k : Nat} (h : L.mode ≠ modePositions) :
    childGap D L k = false := by
  unfold childGap
  have : (L.mode == modePositions) = false := by simpa using h
  rw [this, Bool.false_and]

/-- In variable mode the level's walk is consistent. -/
theorem walk_fact {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) :
    (L m a).walkV = walkFrom m (L m a).walkI (L m a).b := by
  obtain ⟨n, -, h⟩ := lv_shape he
  rcases h with h | h | h | h | h
  · rw [h] at hm; exact absurd hm (by decide)
  · rw [h.1] at hm; exact absurd hm (by decide)
  · exact h.2.2
  · rw [h.1] at hm; exact absurd hm (by decide)
  · rw [h.1] at hm; exact absurd hm (by decide)

/-- The address of a FIXED or VARIABLE level is a node address. -/
theorem fv_addr {m : Bytes} {a : Args} (he : entry m a)
    (h : (L m a).mode = modeFixed ∨ (L m a).mode = modeVariable) :
    ∃ e, (L m a).a = (D m a).nodeAddr e := by
  obtain ⟨n, -, hs⟩ := lv_shape he
  rcases hs with hs | hs | hs | hs | hs
  · rcases h with h | h <;> (rw [h] at hs; exact absurd hs (by decide))
  · exact ⟨_, hs.2⟩
  · exact ⟨_, hs.2.1⟩
  · rcases h with h | h <;> (rw [h] at hs; exact absurd hs.1 (by decide))
  · rcases h with h | h <;> (rw [h] at hs; exact absurd hs.1 (by decide))

/-- The walk start: `v0` is the walk value at `i0`. -/
theorem start_walk {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) :
    i0Of m a ≤ idx m a ∧ v0Of m a = walkFrom m (i0Of m a) (L m a).b := by
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  unfold i0Of v0Of
  rw [hlv, hix, if_pos hm, if_pos hm]
  by_cases hc : idx m a < (L m a).walkI
  · rw [if_pos hc, if_pos hc]; exact ⟨by omega, rfl⟩
  · rw [if_neg hc, if_neg hc]
    exact ⟨by omega, walk_fact he hm⟩

/-- In variable mode the scan ends at nested value `index`. -/
theorem end_walk {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) :
    endOf m a = walkFrom m (idx m a) (L m a).b := by
  obtain ⟨hi, hv⟩ := start_walk he hm
  unfold endOf
  rw [walkEnd_eq, hv, idxOf_eq, ← walkFrom_add']
  congr 1
  change i0Of m a + (idx m a - i0Of m a) = idx m a
  omega

/-- The walk fields after the call. -/
theorem child_snd {m : Bytes} {a : Args} (he : entry m a) :
    (childLevel (D m a) m (L m a) (idx m a)).2 =
      (if (L m a).mode = modeVariable then (idx m a, sp0Of m a) else ((L m a).walkI, (L m a).walkV)) := by
  by_cases h1 : (L m a).mode = modeFixed
  · have hnv : (L m a).mode ≠ modeVariable := by rw [h1]; decide
    unfold childLevel
    rw [if_pos h1, if_neg hnv] <;> rfl
  by_cases h2 : (L m a).mode = modeVariable
  · rw [if_pos h2]
    have hend := end_walk he h2
    have hl : lvOf m a = L m a := lvOf_eq m a
    have hs : sp0Of m a = endOf m a := by unfold sp0Of; rw [hl, if_neg h1, if_pos h2]
    rw [hs, hend]
    have hw := walk_fact he h2
    unfold childLevel
    rw [if_neg h1, if_pos h2]
    by_cases hc : (L m a).walkI ≤ idx m a
    · simp only [if_pos hc]
      rw [hw, ← walkFrom_add']
      have : (L m a).walkI + (idx m a - (L m a).walkI) = idx m a := by omega
      rw [this]
    · simp only [if_neg hc]
      simp
  · rw [if_neg h2]
    unfold childLevel
    rw [if_neg h1, if_neg h2]
    dsimp only
    split_ifs
    · split <;> rfl
    · rfl

/-- The record a fields or positions level takes its child from. -/
theorem rec_vals {m : Bytes} {a : Args} (he : entry m a) (h1 : (L m a).mode ≠ modeFixed)
    (h2 : (L m a).mode ≠ modeVariable) (hng : ¬IsGap m a) :
    ∃ n, (D m a).node? a.node = some n ∧ n.kind = kindContainer ∧ (L m a).a = (D m a).nodeAddr a.node ∧
      a.node < (D m a).nodesCount ∧ n = nodeAt m ((D m a).nodeAddr a.node) ∧
      elemOf m a = n.element ∧ ridxOf m a < n.length ∧ n.element + n.length ≤ (D m a).fieldsCount ∧
      fldsOf m a = a.desc + (D m a).fieldsOffset ∧
      (((L m a).mode = modeFields ∧ ridxOf m a = idx m a) ∨
        ((L m a).mode = modePositions ∧ hitOf m a < lenOf m a ∧ ridxOf m a = hitOf m a)) := by
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  have hF : IsF m a := ⟨by rw [hlv]; exact h1, by rw [hlv]; exact h2⟩
  by_cases hm : (L m a).mode = modePositions
  · obtain ⟨n, hn, hk, hs, hi, ha, hc, hl, hf, hlen, hel, hfl, hle, -, -, -⟩ := pos_vals he hm
    have hgap : hitOf m a ≠ lenOf m a := fun h => hng ⟨by rw [hlv]; exact hm, h⟩
    have hlt : hitOf m a < lenOf m a := by omega
    have hmp : (lvOf m a).mode = modePositions := by rw [hlv]; exact hm
    have hr : ridxOf m a = hitOf m a := by unfold ridxOf; rw [if_pos hmp]
    refine ⟨n, hn, hk, ha, hi, node_nat hn hi, hel, ?_, hf, hfl, Or.inr ⟨hm, hlt, hr⟩⟩
    rw [hr]; omega
  · obtain ⟨-, -, -, -, -, -, -, -, hN, -⟩ := he.1.1
    obtain ⟨n, hn, h⟩ := lv_shape he
    rcases h with h | h | h | h | h
    · exact absurd h he.2.2.2.2.2.2.1
    · exact absurd h.1 h1
    · exact absurd h.1 h2
    · obtain ⟨hm', hk, hs, ha, hc⟩ := h
      have hi : a.node < (D m a).nodesCount := he.2.1.1.1
      have hnat := node_nat hn hi
      obtain ⟨hl, hf⟩ := (hN a.node hi).container_fields hn hk
      have hel : elemOf m a = n.element := by
        unfold elemOf; rw [if_pos hF, hlv, ha, hnat]; rfl
      have hfl : fldsOf m a = a.desc + (D m a).fieldsOffset := by
        unfold fldsOf; rw [if_pos hF]; exact he.1.2.2.2.2.1
      have hmpn : ¬ (lvOf m a).mode = modePositions := by rw [hlv]; exact hm
      have hr : ridxOf m a = idx m a := by unfold ridxOf; rw [if_neg hmpn, hix]
      have hk' : idx m a < (L m a).count := he.2.2.2.2.2.2.2.1
      refine ⟨n, hn, hk, ha, hi, hnat, hel, ?_, hf, hfl, Or.inl ⟨hm', hr⟩⟩
      rw [hr]; omega
    · exact absurd h.1 hm

/-- The child slot and node the code computes are the reference's, and they fit in a u64. -/
theorem slot_ref {m : Bytes} {a : Args} (he : entry m a) (hng : ¬IsGap m a) :
    nodeOf m a = (D m a).nodeAddr (csOf (D m a) m (L m a) (idx m a)).1 ∧
      sp0Of m a = (csOf (D m a) m (L m a) (idx m a)).2.p ∧
      sbOf m a = (csOf (D m a) m (L m a) (idx m a)).2.b ∧
      sformOf m a = (csOf (D m a) m (L m a) (idx m a)).2.form ∧
      (csOf (D m a) m (L m a) (idx m a)).2.p < 2 ^ 64 ∧ (csOf (D m a) m (L m a) (idx m a)).2.b < 2 ^ 64 ∧
      (D m a).nodeAddr (csOf (D m a) m (L m a) (idx m a)).1 < 2 ^ 64 := by
  have he0 := he
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  have hgapF : childGap (D m a) (L m a) (idx m a) = false := by
    cases h : childGap (D m a) (L m a) (idx m a)
    · rfl
    · exact absurd ((childGap_iff he).mp h) hng
  obtain ⟨⟨hv, hctx⟩, hL, -, -, -, -, hmode, hk, -⟩ := he
  obtain ⟨hcl, hsv, hsp⟩ := child_slot_all m a.desc a.node a.slot (L m a) (idx m a) hv hL hmode hk hgapF
  have hp : (csOf (D m a) m (L m a) (idx m a)).2.p < 2 ^ 64 := slotValid_p_lt hsv
  have hnaL : (D m a).nodeAddr (csOf (D m a) m (L m a) (idx m a)).1 < 2 ^ 64 := by
    have hlt : (csOf (D m a) m (L m a) (idx m a)).1 < (D m a).nodesCount := hsv.1
    obtain ⟨dA, dF, -, -, h1, -, h2, -⟩ := hv
    unfold Fits at dF
    simp only [fieldStride, nodeStride] at h1 h2
    unfold Descriptor.nodeAddr nodeStride
    have hb : (D m a).base = a.desc := rfl
    rw [hb]; unfold D at *; omega
  have hlt64 : ∀ x, u64At m x < 2 ^ 64 := fun x => u64_lt m x
  by_cases h1 : (L m a).mode = modeFixed
  · have hcs := csOf_fixed (D m a) m (L m a) (idx m a) h1
    obtain ⟨e, ha⟩ := fv_addr he0 (Or.inl h1)
    have hnv : (L m a).mode ≠ modeVariable := by rw [h1]; decide
    have hF : ¬IsF m a := fun h => h.1 (by rw [hlv]; exact h1)
    rw [hcs] at hp ⊢
    refine ⟨?_, ?_, ?_, ?_, hp, hp, by rw [hcs] at hnaL; exact hnaL⟩
    · unfold nodeOf; rw [if_neg hF, hlv, ha, nodeIndex_addr]
    · unfold sp0Of; rw [hlv, hix, if_pos h1]
    · unfold sbOf; rw [hlv, hix, if_pos h1]
    · unfold sformOf; rw [hlv, if_neg hnv]
  by_cases h2 : (L m a).mode = modeVariable
  · have hcs := csOf_var (D m a) m (L m a) (idx m a) h2
    obtain ⟨e, ha⟩ := fv_addr he0 (Or.inr h2)
    have hF : ¬IsF m a := fun h => h.2 (by rw [hlv]; exact h2)
    have hend := end_walk he0 h2
    rw [hcs] at hp ⊢
    refine ⟨?_, ?_, ?_, ?_, hp, hp, by rw [hcs] at hnaL; exact hnaL⟩
    · unfold nodeOf; rw [if_neg hF, hlv, ha, nodeIndex_addr]
    · unfold sp0Of; rw [hlv, if_neg h1, if_pos h2]; exact hend
    · unfold sbOf; rw [hlv, if_neg h1, if_pos h2]; exact hend
    · unfold sformOf; rw [hlv, if_pos h2]
  · obtain ⟨n, hn, hk', ha, hi, hnat, hel, hr, hf, hfl, hcase⟩ := rec_vals he0 h1 h2 hng
    have hF : IsF m a := ⟨by rw [hlv]; exact h1, by rw [hlv]; exact h2⟩
    have hH : HasRec m a := ⟨hF, hng⟩
    have hnI : (D m a).nodeIndex (L m a).a = a.node := by rw [ha, nodeIndex_addr]
    have hkf : n.element + ridxOf m a < (D m a).fieldsCount := by omega
    have hfd : ((D m a).field? (n.element + ridxOf m a)).getD default =
        fieldAt m ((D m a).fieldAddr (n.element + ridxOf m a)) := by
      unfold Descriptor.field?; rw [if_pos hkf]; rfl
    have hc : csOf (D m a) m (L m a) (idx m a) =
        ((fieldAt m ((D m a).fieldAddr (n.element + ridxOf m a))).node,
          ⟨(L m a).b + (fieldAt m ((D m a).fieldAddr (n.element + ridxOf m a))).memOffset, (L m a).b, formPlace⟩) := by
      rcases hcase with ⟨hm, hr'⟩ | ⟨hm, hlt, hr'⟩
      · rw [csOf_fields _ _ _ _ h1 h2 (by rw [hm]; decide), hnI, hn, Option.getD_some, ← hr', hfd]
      · obtain ⟨n2, hn2, _, _, _, _, _, _, _, _, _, _, _, _, hsome, _⟩ := pos_vals he0 hm
        have hnn : n2 = n := by
          have h3 : (D m a).node? a.node = some n := hn
          rw [h3] at hn2; exact (Option.some.inj hn2).symm
        subst hnn
        rw [csOf_pos _ _ _ _ hm, hnI, hn, Option.getD_some, hsome hlt, Option.getD_some, ← hr', hfd]
    have hfr : frOf m a = (D m a).fieldAddr (n.element + ridxOf m a) := by
      unfold frOf; rw [hfl, hel]; unfold Descriptor.fieldAddr fieldStride; rfl
    have hmo : moOf m a = (fieldAt m ((D m a).fieldAddr (n.element + ridxOf m a))).memOffset := by
      unfold moOf; rw [if_pos hH, hfr]; rfl
    have hfn : fnodeOf m a = (fieldAt m ((D m a).fieldAddr (n.element + ridxOf m a))).node := by
      unfold fnodeOf; rw [if_pos hH, hfr]; rfl
    have hbL : (L m a).b < 2 ^ 64 := hlt64 _
    rw [hc] at hp ⊢
    refine ⟨?_, ?_, ?_, ?_, hp, hbL, by rw [hc] at hnaL; exact hnaL⟩
    · unfold nodeOf nodesOf; rw [if_pos hF, if_pos hH, hfn, hctx.2.2.1]
      unfold Descriptor.nodeAddr nodeStride; rfl
    · unfold sp0Of; rw [hlv, if_neg h1, if_neg h2, hmo]
    · unfold sbOf; rw [hlv, if_neg h1, if_neg h2]
    · unfold sformOf; rw [hlv, if_neg h2]

/-- The walk words the reference gives `level` after the call. -/
theorem child_walk {m : Bytes} {a : Args} (he : entry m a) :
    (childLevel (D m a) m (L m a) (idx m a)).2 =
      (if (L m a).mode = modeVariable then (idx m a, sp0Of m a) else ((L m a).walkI, (L m a).walkV)) := by
  have hlv : lvOf m a = L m a := lvOf_eq m a
  by_cases h2 : (L m a).mode = modeVariable
  · have hend := end_walk he h2
    have h1 : (L m a).mode ≠ modeFixed := by rw [h2]; decide
    rw [if_pos h2, Ssz.Proofs.Reference.Frame.childLevel_snd_var _ m _ _ h2
      (Ssz.Proofs.Reference.Frame.walk_of_levelOf he.2.1 (idx m a) h2)]
    unfold sp0Of; rw [hlv, if_neg h1, if_pos h2, hend]
  · rw [if_neg h2]
    exact Ssz.Proofs.Reference.ChildSlot.childLevel_walk_ne _ m _ _ h2

/-! ## Load side conditions from the entry -/

/-- A size header that the scan reads. -/
theorem rd_walk {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modeVariable) {j : Nat}
    (hj : j < (L m a).count) : ReadOk m a (walkFrom m j (L m a).b) := by
  obtain ⟨⟨hv, -⟩, hL, -, -, -, -, hmode, -⟩ := he
  have hN : ∀ i, i < (D m a).nodesCount → (D m a).NodeValid i := by
    obtain ⟨-, -, -, -, -, -, -, -, hN, -⟩ := hv; exact hN
  have hnp : (L m a).mode ≠ modePositions := by rw [hm]; decide
  obtain ⟨-, hsv, hsp⟩ := child_slot_all m a.desc a.node a.slot (L m a) j hv hL hmode hj
    (childGap_false_of_ne hnp)
  rw [csOf_var _ m _ _ hm] at hsv hsp
  generalize walkFrom m j (L m a).b = w at hsv hsp ⊢
  dsimp only at hsv hsp
  obtain ⟨hi, hsome, hal, hfits⟩ := hsv
  obtain ⟨c, hc⟩ : ∃ c, (descriptorAt m a.desc).node? ((descriptorAt m a.desc).nodeIndex (L m a).a) = some c := by
    unfold Descriptor.node?; simp [hi]
  generalize (descriptorAt m a.desc).nodeIndex (L m a).a = i at hc hsome hal hfits hsp hi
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
      have h8 := node_vf_ge' (descriptorAt m a.desc) hN i c hc hs.1
      unfold Fits at hfits
      refine rd_bytes (B := w) (n := u64At m w) hal.1 (le_refl _) (by omega) hfits.1 fun p hp => ?_
      right; right; right
      apply hsp
      unfold slotSpan
      simp only [hc, Option.getD_some, if_neg hne]
      exact hp
    · simp at hsome
  · simp at hsome

/-- The record `ridx` of a fields or positions level lies in the table. -/
theorem rd_field {e : Machine.Env} {m : Bytes} {a : Args} (he : entry m a) (h1 : (L m a).mode ≠ modeFixed)
    (h2 : (L m a).mode ≠ modeVariable) (hng : ¬IsGap m a) {k : Nat} (hk : k ≤ 24) (hk8 : k % 8 = 0) :
    ReadOk m a ((pubOf e m a).flds + 32 * ((pubOf e m a).elem + (pubOf e m a).ridx) + k) := by
  obtain ⟨n, -, -, -, -, -, hel, hr, hf, hfl, -⟩ := rec_vals he h1 h2 hng
  have hP : (pubOf e m a).flds + 32 * ((pubOf e m a).elem + (pubOf e m a).ridx) =
      a.desc + (D m a).fieldsOffset + 32 * (n.element + ridxOf m a) := by
    show fldsOf m a + 32 * (elemOf m a + ridxOf m a) = _
    rw [hfl, hel]
  rw [hP]
  exact rd_rec he (by omega) hk hk8

theorem safe_of {e : Machine.Env} {m : Bytes} {a : Args} (he : entry m a) (adm : Adm e m a) :
    Safe m a (pubOf e m a) := by
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  have hk : idx m a < (L m a).count := he.2.2.2.2.2.2.2.1
  have hv := he.1.1
  obtain ⟨dA, dF, -, noA, h1, foA, h2, -⟩ := hv
  simp only [nodeStride, fieldStride] at h1 h2
  -- the level's node record is readable (fields and positions modes)
  have nodeRd : ∀ k, k ≤ 16 → k % 8 = 0 → (L m a).mode ≠ modeFixed → (L m a).mode ≠ modeVariable →
      ReadOk m a ((lvOf m a).a + k) := by
    intro k hk16 hk8 m1 m2
    obtain ⟨n, hn, h⟩ := lv_shape he
    have hi : a.node < (D m a).nodesCount := he.2.1.1.1
    have ha : (L m a).a = (D m a).nodeAddr a.node := by
      rcases h with h | h | h | h | h
      · exact absurd h he.2.2.2.2.2.2.1
      · exact absurd h.1 m1
      · exact absurd h.1 m2
      · exact h.2.2.2.1
      · exact h.2.2.2.1
    rw [hlv, ha]
    unfold Descriptor.nodeAddr nodeStride
    have hb : (D m a).base = a.desc := rfl
    have : 72 * a.node + 72 ≤ 72 * (D m a).nodesCount := by omega
    exact rd_desc he (by rw [hb]; unfold D at *; omega) (by rw [hb]; omega) (by rw [hb]; unfold D at *; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm x hx
    have hm' : (L m a).mode = modeVariable := by rw [← hlv]; exact hm
    obtain ⟨hi, hv0⟩ := start_walk he hm'
    have hx' : x ∈ walkList m (idxOf m a - i0Of m a) (v0Of m a) := by
      have : (pubOf e m a).vs = vsOf m a := rfl
      rw [this] at hx; unfold vsOf at hx; rw [hlv, if_pos hm'] at hx; exact hx
    obtain ⟨j, hj, rfl⟩ := mem_walkList m _ _ x hx'
    rw [hv0, ← walkFrom_add']
    rw [hix] at hj
    exact rd_walk he hm' (by omega)
  · intro m1 m2
    exact nodeRd 16 (by omega) (by omega) (by rw [← hlv]; exact m1) (by rw [← hlv]; exact m2)
  · intro _ _; exact rd_ctx he (k := 8) (by decide) (by decide)
  · intro hm
    have hm' : (L m a).mode = modePositions := by rw [← hlv]; exact hm
    exact nodeRd 8 (by omega) (by omega) (by rw [hm']; decide) (by rw [hm']; decide)
  · intro hm
    have hm' : (L m a).mode = modePositions := by rw [← hlv]; exact hm
    obtain ⟨n, -, -, -, -, -, hc, hl, hf, hlen, hel, hfl, -⟩ := pos_vals he hm'
    show fldsOf m a + 32 * (elemOf m a + lenOf m a) < 2 ^ 64
    rw [hfl, hel, hlen]
    have hkf : n.element + n.length - 1 < (D m a).fieldsCount := by omega
    have R := rd_rec he hkf (t := 24) (by omega) (by omega)
    have R7 := R.rd 7 (by omega)
    have ram := ram_of_read adm R7
    have R8 := R.fit
    have hb : (ofN (a.desc + (D m a).fieldsOffset + 32 * (n.element + n.length - 1) + 24 + 7)).toNat =
        a.desc + (D m a).fieldsOffset + 32 * (n.element + n.length - 1) + 24 + 7 := by
      rw [toNat_of (by omega)]
    have : (ofN (a.desc + (D m a).fieldsOffset + 32 * (n.element + n.length - 1) + 24 + 7)).toNat <
        0x100000000 := by
      first | exact ram | simpa [BitVec.ofNat_add] using ram
    omega
  · intro hm x hx
    have hm' : (L m a).mode = modePositions := by rw [← hlv]; exact hm
    obtain ⟨n, -, -, -, -, -, -, hl, hf, hlen, hel, hfl, -, -, -, hps⟩ := pos_vals he hm'
    have hx' : x ∈ psOf m a := hx
    obtain ⟨j, hj, rfl⟩ := hps x hx'
    exact rd_rec he (by omega) (k := n.element + j) (t := 24) (by omega) (by omega)
  · intro m1 m2 hng
    simpa using rd_ctx he (k := 0) (by decide) (by decide)
  · intro m1 m2 hng
    have hng' : ¬IsGap m a := fun h => hng ⟨by first | exact h.1 | (rw [← hlv]; exact h.1), h.2⟩
    simpa using rd_field (e := e) he (by rw [← hlv]; exact m1) (by rw [← hlv]; exact m2) hng' (k := 0)
      (by decide) (by decide)
  · intro m1 m2 hng
    have hng' : ¬IsGap m a := fun h => hng ⟨by first | exact h.1 | (rw [← hlv]; exact h.1), h.2⟩
    exact rd_field (e := e) he (by rw [← hlv]; exact m1) (by rw [← hlv]; exact m2) hng' (k := 8)
      (by decide) (by decide)

end Ssz.RISCV64.ssz_child_level
