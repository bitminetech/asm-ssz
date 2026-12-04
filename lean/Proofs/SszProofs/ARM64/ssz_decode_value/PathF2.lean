import SszProofs.ARM64.ssz_decode_value.PathF1

/-!
Group (f), the walk side of pass 1 (label 41).

- `ffacts`: field `k` of a container: its node is a node of the descriptor, it is variable
  exactly when its node has `ssz_size` 0, and its `ssz_offset` is the sum of the widths
  (`fw`) of the fields before it.
- `pass_succ`, `pass_err`: one more field of pass 1; an error of a prefix is the error of
  the pass.
- `wv_fields`: the verdict of a container call is `decFinish` of `decFields`.
- `fv_succ`, `fv_spec`, `fv_lt`: the word at `S0 + 176`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Layout (u64At TypeField)
open Ssz.Reference (DState DecChild nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt step_fields)
open Ssz.Proofs.Reference.EncodeComposes (fw headOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pass_succ {D : Ssz.Layout.Descriptor} {c : DecChild} {v e : Nat} {fs : List TypeField} {k : Nat}
    (hk : k < fs.length) {st0 st : DState} (h : decFixedPass D c v e (fs.take k) st0 = .ok st) :
    decFixedPass D c v e (fs.take (k + 1)) st0 =
      (if fieldVariable fs[k] then
        (if e < st.pos + 4 then .error Ssz.Status.TRUNCATED else .ok { st with pos := st.pos + 4 })
      else c fs[k].node ⟨v + fs[k].memOffset, v, Ssz.Layout.formPlace⟩ (nodeRec D fs[k].node).sszSize st) := by
  unfold decFixedPass at h ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldlM_append, h]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  rfl

theorem pass_err {D : Ssz.Layout.Descriptor} {c : DecChild} {v e : Nat} {fs : List TypeField} {k : Nat}
    {st0 : DState} {x : Nat} (h : decFixedPass D c v e (fs.take k) st0 = .error x) :
    decFixedPass D c v e fs st0 = .error x := by
  unfold decFixedPass at h ⊢
  conv => lhs; rw [← List.take_append_drop k fs]
  rw [List.foldlM_append, h]
  rfl

theorem sum_succ (D : Ssz.Layout.Descriptor) {fs : List TypeField} {k : Nat} (hk : k < fs.length) :
    ((fs.take (k + 1)).map (fw D)).sum = ((fs.take k).map (fw D)).sum + fw D fs[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
  simp

section
variable {e : Env} {m : Bytes} {a : Args}

theorem wv_fields {v : Nat} {stf : DState} (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf) :
    wv m a = decFinish (slotRef m a) (decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf) := by
  rw [wv_eq, step_fields hF]

theorem node_lt_of {D : Ssz.Layout.Descriptor} {j : Nat} {c : Ssz.Layout.TypeNode} (h : D.node? j = some c) :
    j < D.nodesCount := by
  unfold Ssz.Layout.Descriptor.node? at h
  split at h
  · assumption
  · cases h

/-- Field `k` of a container call. -/
theorem ffacts (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) {k : Nat}
    (hkl : k < (fsl m a).length) :
    (fsl m a)[k].node < (D m a).nodesCount ∧
      fieldVariable (fsl m a)[k] = decide ((nodeRec (D m a) (fsl m a)[k].node).sszSize = 0) ∧
      (fsl m a)[k].sszOffset = (((fsl m a).take k).map (fw (D m a))).sum := by
  obtain ⟨_, hN, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hi := (node_of he).1
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := D m a) hi
  obtain ⟨fs, hfs, _, hall, _, _⟩ := Ssz.Proofs.Reference.EncodeComposes.container_facts (D m a) hN _ _ hn hk
  have e1 : fsl m a = fs := Ssz.Proofs.Reference.EncodeComposes.fieldRecs_eq _ _ _ hfs
  have hk' : k < fs.length := e1 ▸ hkl
  have g : (fsl m a)[k] = fs[k] := List.getElem_of_eq e1 hkl
  obtain ⟨c, hc, _, hv, ho⟩ := hall k hk'
  refine ⟨by rw [g]; exact node_lt_of hc, ?_, ?_⟩
  · rw [g, hv, Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hc]
  · rw [g, ho, e1]

theorem fw_eq (D : Ssz.Layout.Descriptor) (f : TypeField) :
    fw D f = if (nodeRec D f.node).sszSize = 0 then 4 else (nodeRec D f.node).sszSize := rfl

theorem fv_succ {k : Nat} (hk : k < (fsl m a).length) :
    fv m a (k + 1) = if fv m a k = 0 ∧ fieldVariable (fsl m a)[k] = true then fa m a k else fv m a k := by
  show (if fv m a k = 0 ∧ fieldVariable ((fsl m a).getD k default) = true then fa m a k else fv m a k) = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The word at `S0 + 176` after `k` fields. -/
theorem fv_spec (he : entry m a) : ∀ k, (hk : k ≤ (fsl m a).length) →
    (fv m a k = 0 ∧ ∀ i (hi : i < k), fieldVariable ((fsl m a)[i]'(by omega)) = false) ∨
      (∃ i, ∃ hi : i < k, fieldVariable ((fsl m a)[i]'(by omega)) = true ∧
        (∀ i' (hi' : i' < i), fieldVariable ((fsl m a)[i']'(by omega)) = false) ∧ fv m a k = fa m a i)
  | 0, _ => Or.inl ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | k + 1, hk => by
    rw [fv_succ (by omega)]
    have hg := fa_ge he
    rcases fv_spec he k (by omega) with ⟨h0, hall⟩ | ⟨i, hi, hv, hb, hfv⟩
    · by_cases hv : fieldVariable ((fsl m a)[k]'(by omega)) = true
      · rw [if_pos ⟨h0, hv⟩]
        exact Or.inr ⟨k, by omega, hv, fun i' hi' => hall i' hi', rfl⟩
      · rw [if_neg (fun h => hv h.2)]
        refine Or.inl ⟨h0, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hall i h
        · simpa using hv
    · have hne : fv m a k ≠ 0 := by rw [hfv]; have := hg i; omega
      rw [if_neg (fun h => hne h.1)]
      exact Or.inr ⟨i, by omega, hv, hb, hfv⟩

theorem fv_lt (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) {k : Nat}
    (hkl : k ≤ (fsl m a).length) : fv m a k < 2 ^ 64 := by
  rcases fv_spec he k hkl with ⟨h0, _⟩ | ⟨i, hi, _, _, hfv⟩
  · rw [h0]; decide
  · rw [hfv]
    have h1 := fa_fit he hk (k := i + 1) (by rw [← fsl_len]; omega)
    have h2 : fa m a (i + 1) = fa m a i + 32 := by
      unfold fa Ssz.Layout.Descriptor.fieldAddr; simp only [Ssz.Layout.fieldStride]; omega
    omega

end

end Ssz.ARM64.ssz_decode_value
