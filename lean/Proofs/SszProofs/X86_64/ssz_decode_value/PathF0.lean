import SszProofs.X86_64.ssz_decode_value.PathD
import SszProofs.Reference.EncodeComposesNodes
import SszProofs.Reference.DecodeRequests2

/-! Group (f) on x86-64 (label 40, offsets 842 to 1359), the walk side: facts about the
field records of a container call. Everything here is in the namespace `PF` (names of this
group only).

- `fsl m a`: the field records the walk uses; `fa m a k`: the address of record `k`;
  `fsl_len`, `fsl_get`, `fcount`, `fa_ge`, `fa_fit`, `fa_lt_end`, `fl_lt`.
- `walk_fields`: the walk of a container call (label 40) is `decFinish` of `decFields`.
- `pass_succ`, `pass_err`, `sum_succ`: one more field of pass 1.
- `ffacts`: field `k`: its node is a node of the descriptor, it is variable exactly when its
  node has `ssz_size` 0, its `ssz_offset` is the sum of the widths before it.
- `fv`: the record address of the first variable field among the first `k`, or 0 (local 0x60).
- `stopOf`, `vs_get`, `chk_*`, `bod_*`, `PosF`: the spans and bodies (labels 47, 49). -/
namespace Ssz.X86_64.ssz_decode_value.PF
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt step_fields)
open Ssz.Proofs.Reference.EncodeComposes (fw headOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The field records of the call's node. -/
abbrev fsl (m : Bytes) (a : Args) : List TypeField := fieldRecs (D m a) (nd m a)

/-- The address of field record `k` of the call's node. -/
def fa (m : Bytes) (a : Args) (k : Nat) : Nat := (D m a).fieldAddr ((nd m a).element + k)

section
variable {m : Bytes} {a : Args}

theorem fsl_len : (fsl m a).length = (nd m a).length := by simp [fsl, fieldRecs]

theorem fsl_get {k : Nat} (hk : k < (fsl m a).length) : (fsl m a)[k] = fieldAt m (fa m a k) := by
  simp [fsl, fieldRecs, fieldRec, fa]; rfl

/-- A container's field records lie in the descriptor's field table. -/
theorem fcount (he : entry m a) (hk : (nd m a).kind = kindContainer) :
    (nd m a).element + (nd m a).length ≤ (D m a).fieldsCount := by
  obtain ⟨_, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := D m a) hi
  unfold nd at hk ⊢
  generalize nodeRec (D m a) (nodeIndex m a) = n at hn hk ⊢
  obtain ⟨fs, hfs, hne, _⟩ := Ssz.Proofs.Reference.EncodeComposes.container_facts (D m a) hN _ _ hn hk
  have hfl := Ssz.Proofs.Reference.MerkleNodes.fieldsOf_length (D m a) _ fs hfs
  have hpos : 1 ≤ n.length := by
    cases fs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hfl; omega
  obtain ⟨hl, hget⟩ := Ssz.Proofs.Reference.MerkleBase.option_mapM_spec _ _ fs hfs
  have h := hget (n.length - 1) (by simp only [List.length_range]; omega) (by omega)
  simp only [List.getElem_range] at h
  unfold Descriptor.field? at h
  split at h
  · omega
  · cases h

theorem fa_ge (he : entry m a) (k : Nat) : a.desc + 48 + 32 * k ≤ fa m a k := by
  obtain ⟨_, _, h1, _, h2, _⟩ := he.1.1
  have e2 : fieldStride = 32 := rfl
  have e3 : descFixed = 48 := rfl
  have hb : (descriptorAt m a.desc).base = a.desc := rfl
  show a.desc + 48 + 32 * k ≤ (descriptorAt m a.desc).fieldAddr _
  unfold Descriptor.fieldAddr
  rw [hb, e2]; rw [e3] at h1
  have : 32 * k ≤ 32 * ((nd m a).element + k) := by omega
  omega

/-- The record of field `k ≤ length` of a container ends within the descriptor. -/
theorem fa_fit (he : entry m a) (hk : (nd m a).kind = kindContainer) {k : Nat}
    (hkl : k ≤ (nd m a).length) : fa m a k ≤ a.desc + (D m a).size ∧ a.desc + (D m a).size ≤ 2 ^ 64 := by
  obtain ⟨_, hfit, _, _, _, _, h2, _⟩ := he.1.1
  have hc := fcount he hk
  have e2 : fieldStride = 32 := rfl
  have hb : (descriptorAt m a.desc).base = a.desc := rfl
  refine ⟨?_, hfit⟩
  show (descriptorAt m a.desc).fieldAddr _ ≤ a.desc + (descriptorAt m a.desc).size
  unfold Descriptor.fieldAddr
  rw [hb, e2]; simp only [e2] at h2
  have : 32 * ((nd m a).element + k) ≤ 32 * (descriptorAt m a.desc).fieldsCount := by
    have : (nd m a).element + k ≤ (descriptorAt m a.desc).fieldsCount := by
      show _ ≤ (D m a).fieldsCount; omega
    omega
  omega

theorem fa_succ (k : Nat) : fa m a (k + 1) = fa m a k + 32 := by
  unfold fa Descriptor.fieldAddr; simp only [fieldStride]; omega

theorem fa_lt_end (he : entry m a) (hk : (nd m a).kind = kindContainer) {k : Nat}
    (hkl : k < (nd m a).length) : fa m a k + 32 ≤ fa m a (nd m a).length := by
  unfold fa Descriptor.fieldAddr; simp only [fieldStride]
  have : 32 * ((nd m a).element + k) + 32 ≤ 32 * ((nd m a).element + (nd m a).length) := by omega
  omega

/-- The record addresses of a container call are below 2^64 and a field table is short. -/
theorem fend (he : entry m a) (hk : (nd m a).kind = kindContainer) :
    fa m a (nd m a).length < 2 ^ 64 ∧ (nd m a).element + (nd m a).length < 2 ^ 59 ∧
      ctxFields m a.ctx + 32 * ((nd m a).element + (nd m a).length) < 2 ^ 64 ∧
      fa m a (nd m a).length = ctxFields m a.ctx + 32 * ((nd m a).element + (nd m a).length) := by
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  obtain ⟨_, h2, h3, h4⟩ := Ssz.Proofs.Reference.DecodeRequests.fields_end_lt m a he (nodeIndex m a) hi hk
  have h2' : fa m a (nd m a).length < 2 ^ 64 := h2
  have h3' : ctxFields m a.ctx + 32 * ((nd m a).element + (nd m a).length) < 2 ^ 64 := h3
  have h4' : fa m a (nd m a).length = ctxFields m a.ctx + 32 * ((nd m a).element + (nd m a).length) := h4
  refine ⟨h2', by omega, h3', h4'⟩

theorem fl_lt (he : entry m a) (hk : (nd m a).kind = kindContainer) : (nd m a).length < 2 ^ 59 := by
  have := (fend he hk).2.1; omega

end

/-! ## Walk side of pass 1 -/

theorem pass_succ {D : Descriptor} {c : DecChild} {v e : Nat} {fs : List TypeField} {k : Nat}
    (hk : k < fs.length) {st0 st : DState} (h : decFixedPass D c v e (fs.take k) st0 = .ok st) :
    decFixedPass D c v e (fs.take (k + 1)) st0 =
      (if fieldVariable fs[k] then
        (if e < st.pos + 4 then .error Ssz.Status.TRUNCATED else .ok { st with pos := st.pos + 4 })
      else c fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ (nodeRec D fs[k].node).sszSize st) := by
  unfold decFixedPass at h ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldlM_append, h]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  rfl

theorem pass_err {D : Descriptor} {c : DecChild} {v e : Nat} {fs : List TypeField} {k : Nat}
    {st0 : DState} {x : Nat} (h : decFixedPass D c v e (fs.take k) st0 = .error x) :
    decFixedPass D c v e fs st0 = .error x := by
  unfold decFixedPass at h ⊢
  conv => lhs; rw [← List.take_append_drop k fs]
  rw [List.foldlM_append, h]
  rfl

theorem sum_succ (D : Descriptor) {fs : List TypeField} {k : Nat} (hk : k < fs.length) :
    ((fs.take (k + 1)).map (fw D)).sum = ((fs.take k).map (fw D)).sum + fw D fs[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
  simp

section
variable {m : Bytes} {a : Args}

theorem walk_fields {v : Nat} {stf : DState} (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf) :
    walk m a = decFinish (slotRef m a) (decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf) := by
  rw [walk_step, step_fields hF]

theorem node_lt_of {D : Descriptor} {j : Nat} {c : TypeNode} (h : D.node? j = some c) :
    j < D.nodesCount := by
  unfold Descriptor.node? at h
  split at h
  · assumption
  · cases h

/-- Field `k` of a container call. -/
theorem ffacts (he : entry m a) (hk : (nd m a).kind = kindContainer) {k : Nat}
    (hkl : k < (fsl m a).length) :
    (fsl m a)[k].node < (D m a).nodesCount ∧
      fieldVariable (fsl m a)[k] = decide ((nodeRec (D m a) (fsl m a)[k].node).sszSize = 0) ∧
      (fsl m a)[k].sszOffset = (((fsl m a).take k).map (fw (D m a))).sum := by
  obtain ⟨_, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := D m a) hi
  obtain ⟨fs, hfs, _, hall, _, _⟩ := Ssz.Proofs.Reference.EncodeComposes.container_facts (D m a) hN _ _ hn hk
  have e1 : fsl m a = fs := Ssz.Proofs.Reference.EncodeComposes.fieldRecs_eq _ _ _ hfs
  have hk' : k < fs.length := e1 ▸ hkl
  have g : (fsl m a)[k] = fs[k] := List.getElem_of_eq e1 hkl
  obtain ⟨c, hc, _, hv, ho⟩ := hall k hk'
  refine ⟨by rw [g]; exact node_lt_of hc, ?_, ?_⟩
  · rw [g, hv, Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hc]
  · rw [g, ho, e1]

theorem fw_eq (D : Descriptor) (f : TypeField) :
    fw D f = if (nodeRec D f.node).sszSize = 0 then 4 else (nodeRec D f.node).sszSize := rfl

/-- The record address of the first variable field among the first `k`, or 0. -/
def fv (m : Bytes) (a : Args) : Nat → Nat
  | 0 => 0
  | k + 1 => if fv m a k = 0 ∧ fieldVariable ((fsl m a).getD k default) = true then fa m a k else fv m a k

theorem fv_succ {k : Nat} (hk : k < (fsl m a).length) :
    fv m a (k + 1) = if fv m a k = 0 ∧ fieldVariable (fsl m a)[k] = true then fa m a k else fv m a k := by
  show (if fv m a k = 0 ∧ fieldVariable ((fsl m a).getD k default) = true then fa m a k else fv m a k) = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The word of local 0x60 after `k` fields. -/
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

theorem fv_lt (he : entry m a) (hk : (nd m a).kind = kindContainer) {k : Nat}
    (hkl : k ≤ (fsl m a).length) : fv m a k < 2 ^ 64 := by
  rcases fv_spec he k hkl with ⟨h0, _⟩ | ⟨i, hi, _, _, hfv⟩
  · rw [h0]; decide
  · rw [hfv]
    have h1 := fa_fit he hk (k := i + 1) (by rw [← fsl_len]; omega)
    have h2 := fa_succ (m := m) (a := a) i
    omega

end

end Ssz.X86_64.ssz_decode_value.PF
