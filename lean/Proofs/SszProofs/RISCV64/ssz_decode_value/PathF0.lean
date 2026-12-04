import SszProofs.RISCV64.ssz_decode_value.Paths
import SszProofs.Reference.EncodeComposesNodes
import SszProofs.Reference.CallSiteDecodeRel

/-! Group F, the walk side (no machine): the field records of a container call and the
passes of `decFields` as loops.

- `fRecs C`, `fAddr C k`: the field records of the call's node and the address of record `k`;
  `fRecs_len`, `fRecs_get`, `fCount` (a container's records lie in the field table),
  `fAddr_ge`, `fAddr_fit`, `fAddr_succ`.
- `fFacts`: field `k` of a container (node, variable iff `ssz_size` 0, `ssz_offset`).
- `fPass_succ`, `fPass_err`: one more field of pass 1; an error of a prefix is the pass's error.
- `fv C k`: the record address of the first variable field among the first `k`, or 0 (the
  word at `sp + 80`); `fv_succ`, `fv_spec`, `fv_lt`.
-/

namespace Ssz.RISCV64.ssz_decode_value

open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The field records of the call's node. -/
abbrev fRecs (C : Call) : List TypeField := fieldRecs (D C.m C.a) (nd C)

/-- The address of field record `k` of the call's node. -/
def fAddr (C : Call) (k : Nat) : Nat := (D C.m C.a).fieldAddr ((nd C).element + k)

theorem fAddr_succ (C : Call) (k : Nat) : fAddr C (k + 1) = fAddr C k + 32 := by
  unfold fAddr Descriptor.fieldAddr; simp only [fieldStride]; omega

theorem fAddr_k (C : Call) (k : Nat) : fAddr C k = fAddr C 0 + 32 * k := by
  unfold fAddr Descriptor.fieldAddr; simp only [fieldStride]; ring

theorem fRecs_len (C : Call) : (fRecs C).length = (nd C).length := by simp [fRecs, fieldRecs]

theorem fRecs_get (C : Call) {k : Nat} (hk : k < (fRecs C).length) :
    (fRecs C)[k] = fieldAt C.m (fAddr C k) := by
  simp [fRecs, fieldRecs, fieldRec, fAddr]; rfl

section
variable {C : Call}

theorem nodeIdx_lt (he : entry C.m C.a) : nodeIndex C.m C.a < (D C.m C.a).nodesCount := by
  obtain ⟨-, ⟨j, hj, hn⟩, -⟩ := he
  have : nodeIndex C.m C.a = j := by
    unfold nodeIndex; rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  rw [this]; exact hj

/-- A container's field records lie in the descriptor's field table. -/
theorem fCount (he : entry C.m C.a) (hk : (nd C).kind = kindContainer) :
    (nd C).element + (nd C).length ≤ (D C.m C.a).fieldsCount ∧ 1 ≤ (nd C).length := by
  obtain ⟨_, hN, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a he []
  have hi := nodeIdx_lt he
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := D C.m C.a) hi
  unfold nd at hk ⊢
  generalize nodeRec (D C.m C.a) (nodeIndex C.m C.a) = n at hn hk ⊢
  obtain ⟨fs, hfs, hne, _⟩ := Ssz.Proofs.Reference.EncodeComposes.container_facts (D C.m C.a) hN _ _ hn hk
  have hfl := Ssz.Proofs.Reference.MerkleNodes.fieldsOf_length (D C.m C.a) _ fs hfs
  have hpos : 1 ≤ n.length := by
    cases fs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hfl; omega
  refine ⟨?_, hpos⟩
  obtain ⟨hl, hget⟩ := Ssz.Proofs.Reference.MerkleBase.option_mapM_spec _ _ fs hfs
  have h := hget (n.length - 1) (by simp only [List.length_range]; omega) (by omega)
  simp only [List.getElem_range] at h
  unfold Descriptor.field? at h
  split at h
  · omega
  · cases h

theorem fAddr_ge (he : entry C.m C.a) (k : Nat) : C.a.desc + 48 + 32 * k ≤ fAddr C k := by
  obtain ⟨_, _, h1, _, h2, _⟩ := he.1.1
  have e2 : fieldStride = 32 := rfl
  have e3 : descFixed = 48 := rfl
  have hb : (descriptorAt C.m C.a.desc).base = C.a.desc := rfl
  show C.a.desc + 48 + 32 * k ≤ (descriptorAt C.m C.a.desc).fieldAddr _
  unfold Descriptor.fieldAddr
  rw [hb, e2]; rw [e3] at h1
  have : 32 * k ≤ 32 * ((nd C).element + k) := by omega
  omega

/-- The record of field `k ≤ length` of a container starts within the descriptor. -/
theorem fAddr_fit (he : entry C.m C.a) (hk : (nd C).kind = kindContainer) {k : Nat}
    (hkl : k ≤ (nd C).length) : fAddr C k ≤ C.a.desc + (D C.m C.a).size ∧ C.a.desc + (D C.m C.a).size ≤ 2 ^ 64 := by
  obtain ⟨_, hfit, _, _, _, _, h2, _⟩ := he.1.1
  have hc := (fCount he hk).1
  have e2 : fieldStride = 32 := rfl
  have hb : (descriptorAt C.m C.a.desc).base = C.a.desc := rfl
  refine ⟨?_, hfit⟩
  show (descriptorAt C.m C.a.desc).fieldAddr _ ≤ C.a.desc + (descriptorAt C.m C.a.desc).size
  unfold Descriptor.fieldAddr
  rw [hb, e2]; simp only [e2] at h2
  have : 32 * ((nd C).element + k) ≤ 32 * (descriptorAt C.m C.a.desc).fieldsCount := by
    have : (nd C).element + k ≤ (descriptorAt C.m C.a.desc).fieldsCount := by
      show _ ≤ (D C.m C.a).fieldsCount; omega
    omega
  omega

theorem node_lt_of' {D : Descriptor} {j : Nat} {c : TypeNode} (h : D.node? j = some c) : j < D.nodesCount := by
  unfold Descriptor.node? at h
  split at h
  · assumption
  · cases h

/-- Field `k` of a container call. -/
theorem fFacts (he : entry C.m C.a) (hk : (nd C).kind = kindContainer) {k : Nat}
    (hkl : k < (fRecs C).length) :
    (fRecs C)[k].node < (D C.m C.a).nodesCount ∧
      fieldVariable (fRecs C)[k] = decide ((nodeRec (D C.m C.a) (fRecs C)[k].node).sszSize = 0) ∧
      (fRecs C)[k].sszOffset = (((fRecs C).take k).map (fw (D C.m C.a))).sum := by
  obtain ⟨_, hN, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a he []
  have hi := nodeIdx_lt he
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := D C.m C.a) hi
  obtain ⟨fs, hfs, _, hall, _, _⟩ := Ssz.Proofs.Reference.EncodeComposes.container_facts (D C.m C.a) hN _ _ hn hk
  have e1 : fRecs C = fs := Ssz.Proofs.Reference.EncodeComposes.fieldRecs_eq _ _ _ hfs
  have hk' : k < fs.length := e1 ▸ hkl
  have g : (fRecs C)[k] = fs[k] := List.getElem_of_eq e1 hkl
  obtain ⟨c, hc, _, hv, ho⟩ := hall k hk'
  refine ⟨by rw [g]; exact node_lt_of' hc, ?_, ?_⟩
  · rw [g, hv, Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hc]
  · rw [g, ho, e1]

end

/-! ## Pass 1 as a loop -/

theorem fPass_succ {D : Descriptor} {c : DecChild} {v e : Nat} {fs : List TypeField} {k : Nat}
    (hk : k < fs.length) {st0 st : DState} (h : decFixedPass D c v e (fs.take k) st0 = .ok st) :
    decFixedPass D c v e (fs.take (k + 1)) st0 =
      (if fieldVariable fs[k] then
        (if e < st.pos + 4 then .error Status.TRUNCATED else .ok { st with pos := st.pos + 4 })
      else c fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ (nodeRec D fs[k].node).sszSize st) := by
  unfold decFixedPass at h ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldlM_append, h]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  rfl

theorem fPass_err {D : Descriptor} {c : DecChild} {v e : Nat} {fs : List TypeField} {k : Nat}
    {st0 : DState} {x : Nat} (h : decFixedPass D c v e (fs.take k) st0 = .error x) :
    decFixedPass D c v e fs st0 = .error x := by
  unfold decFixedPass at h ⊢
  conv => lhs; rw [← List.take_append_drop k fs]
  rw [List.foldlM_append, h]
  rfl

/-! ## The first variable field (`sp + 80`) -/

/-- The record address of the first variable field among the first `k`, or 0. -/
def fv (C : Call) : Nat → Nat
  | 0 => 0
  | k + 1 => if fv C k = 0 ∧ fieldVariable ((fRecs C).getD k default) = true then fAddr C k else fv C k

section
variable {C : Call}

theorem fv_succ {k : Nat} (hk : k < (fRecs C).length) :
    fv C (k + 1) = if fv C k = 0 ∧ fieldVariable (fRecs C)[k] = true then fAddr C k else fv C k := by
  show (if fv C k = 0 ∧ fieldVariable ((fRecs C).getD k default) = true then fAddr C k else fv C k) = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The word at `sp + 80` after `k` fields. -/
theorem fv_spec (he : entry C.m C.a) : ∀ k, (hk : k ≤ (fRecs C).length) →
    (fv C k = 0 ∧ ∀ i (hi : i < k), fieldVariable ((fRecs C)[i]'(by omega)) = false) ∨
      (∃ i, ∃ hi : i < k, fieldVariable ((fRecs C)[i]'(by omega)) = true ∧
        (∀ i' (hi' : i' < i), fieldVariable ((fRecs C)[i']'(by omega)) = false) ∧ fv C k = fAddr C i)
  | 0, _ => Or.inl ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | k + 1, hk => by
    rw [fv_succ (by omega)]
    have hg := fAddr_ge he
    rcases fv_spec he k (by omega) with ⟨h0, hall⟩ | ⟨i, hi, hv, hb, hfv⟩
    · by_cases hv : fieldVariable ((fRecs C)[k]'(by omega)) = true
      · rw [if_pos ⟨h0, hv⟩]
        exact Or.inr ⟨k, by omega, hv, fun i' hi' => hall i' hi', rfl⟩
      · rw [if_neg (fun h => hv h.2)]
        refine Or.inl ⟨h0, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hall i h
        · simpa using hv
    · have hne : fv C k ≠ 0 := by rw [hfv]; have := hg i; omega
      rw [if_neg (fun h => hne h.1)]
      exact Or.inr ⟨i, by omega, hv, hb, hfv⟩

theorem fv_lt (he : entry C.m C.a) (hk : (nd C).kind = kindContainer) {k : Nat}
    (hkl : k ≤ (fRecs C).length) : fv C k < 2 ^ 64 := by
  rcases fv_spec he k hkl with ⟨h0, _⟩ | ⟨i, hi, _, _, hfv⟩
  · rw [h0]; decide
  · rw [hfv]
    have h1 := fAddr_fit he hk (k := i + 1) (by rw [← fRecs_len]; omega)
    rw [fAddr_succ] at h1
    omega

end

end Ssz.RISCV64.ssz_decode_value
