import SszProofs.ARM64.ssz_encode_value.Fld
import SszProofs.ARM64.ssz_encode_value.Fits

/-!
Label 40, reference side: the walk states of the two passes (`fP`, `vB`, `vP`), their
steps, the offset holes (`H1` pass 1, `H2` pass 2), the step reserve of a field (`rr`,
`Rs`), and `outH_ext` (appending holes).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.Layout (u64At descriptorAt TypeField byteAt)
open Ssz.Reference (nodeRec fieldRecs fieldVariable holeBytes patchOffset encFixedPass encVarPass)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre varBefore varPre fixedStep varStep fieldSlot)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev fP (m : Bytes) (a : Args) (v k : Nat) : ByteArray := fixedPre (cw m a) v (fsl m a) k ByteArray.empty
abbrev vB (m : Bytes) (a : Args) (v k : Nat) : ByteArray := varBefore (cw m a) v (fsl m a) k ByteArray.empty
abbrev vP (m : Bytes) (a : Args) (v k : Nat) : ByteArray := varPre (cw m a) v (fsl m a) k ByteArray.empty

/-- The steps reserved for a field: pass 2 and the child's overhead of a variable field. -/
def rr (f : TypeField) : Nat := if fieldVariable f then 200 else 10

def Rs (fs : List TypeField) (k : Nat) : Nat := ((fs.take k).map rr).sum

/-- The holes of pass 1 after `k` fields: the offsets of the variable fields before `k`. -/
def H1 (fs : List TypeField) (k : Nat) (i : Nat) : Prop :=
  ∃ j, j < k ∧ ∃ hj : j < fs.length, fieldVariable fs[j] = true ∧ fs[j].sszOffset ≤ i ∧ i < fs[j].sszOffset + 4

/-- The holes of pass 2 at field `k`: the offsets of the variable fields from `k`. -/
def H2 (fs : List TypeField) (k : Nat) (i : Nat) : Prop :=
  ∃ j, k ≤ j ∧ ∃ hj : j < fs.length, fieldVariable fs[j] = true ∧ fs[j].sszOffset ≤ i ∧ i < fs[j].sszOffset + 4

theorem outH_ext {M : Bytes} {o : Nat} {p q : ByteArray} {H H' : Nat → Prop} (h : OutH M o p H)
    (hq : ∀ i, p.size ≤ i → i < (p ++ q).size → H' i) (hH : ∀ i, ¬H' i → ¬H i) : OutH M o (p ++ q) H' := by
  intro i hi hh
  by_cases hl : i < p.size
  · rw [ByteArray.getElem_append_left hl]; exact h i hl (hH i hh)
  · exact absurd (hq i (by omega) hi) hh

theorem outH_mono {M : Bytes} {o : Nat} {p : ByteArray} {H H' : Nat → Prop} (h : OutH M o p H)
    (hH : ∀ i, ¬H' i → ¬H i) : OutH M o p H' := fun i hi hh => h i hi (hH i hh)

section
variable {m : Bytes} {a : Args}

theorem Rs_succ {fs : List TypeField} {k : Nat} (hk : k < fs.length) : Rs fs (k + 1) = Rs fs k + rr fs[k] := by
  unfold Rs
  rw [List.take_succ, List.getElem?_eq_getElem hk]
  simp only [Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

theorem Rs_le {fs : List TypeField} {k : Nat} : Rs fs k ≤ Rs fs fs.length := by
  unfold Rs
  rw [List.take_length]
  have h := congrArg (fun l => (l.map rr).sum) (List.take_append_drop k fs)
  simp only [List.map_append, List.sum_append] at h
  omega

theorem fP_succ {v k : Nat} (hk : k < (fsl m a).length) :
    fP m a v (k + 1) = fixedStep (cw m a) v (fP m a v k) (fsl m a)[k] := by
  unfold fP fixedPre
  rw [List.take_succ, List.getElem?_eq_getElem hk]
  simp only [Option.toList, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem vB_succ {v k : Nat} (hk : k < (fsl m a).length) :
    vB m a v (k + 1) = varStep (cw m a) v 0 (vB m a v k) (fsl m a)[k] := by
  unfold vB varBefore
  rw [List.take_succ, List.getElem?_eq_getElem hk]
  simp only [Option.toList, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

theorem vB_zero {v : Nat} : vB m a v 0 = fP m a v (fsl m a).length := by
  unfold vB varBefore fP fixedPre; simp; rfl

theorem vP_eq {v k : Nat} (hk : k < (fsl m a).length) :
    vP m a v k = patchOffset (vB m a v k) (fsl m a)[k].sszOffset (vB m a v k).size := by
  unfold vP varPre; rw [List.getElem?_eq_getElem hk]; simp

theorem wb_fields (he : entry m a) {v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    wb m a = vB m a v (fsl m a).length := by
  show Ssz.Reference.encStep _ _ _ _ _ _ = _
  rw [(Ssz.Proofs.Reference.CallSite.EncodeChild.step_fields hb _).1,
    Ssz.Proofs.Reference.EncodeWalk.fields_passes]
  unfold vB varBefore; rw [List.take_length]; rfl

/-- The fixed pass is at most the encoding. -/
theorem fixed_le (he : entry m a) {v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    (fP m a v (fsl m a).length).size ≤ encodedLength m a := by
  rw [len_eq he, wb_fields he hb]
  unfold vB varBefore; rw [List.take_length]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono _ (fun o f => ?_) _ _)
  · unfold fP fixedPre; rw [List.take_length]; rfl
  · unfold varStep; split
    · exact Nat.le_trans (Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _)
        (Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _)
    · exact Nat.le_refl _

theorem vB_le (he : entry m a) {v k : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    (vB m a v k).size ≤ encodedLength m a := by
  rw [len_eq he, wb_fields he hb]
  unfold vB varBefore
  rw [List.take_length]
  let f := varStep (cw m a) v ByteArray.empty.size
  let init := encFixedPass (cw m a) v (fsl m a) .empty
  have inc : ∀ o x, o.size ≤ (f o x).size := by
    intro o x
    unfold f varStep
    split
    · exact Nat.le_trans (Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _)
        (Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _)
    · exact Nat.le_refl _
  have h := Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono f inc ((fsl m a).drop k)
    (((fsl m a).take k).foldl f init)
  rwa [← List.foldl_append, List.take_append_drop] at h

/-- The offset of variable field `k` of an accepted call is below 2^32 (the check at label 46 passes). -/
theorem acc_var (he : EntryK m a) {v k : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (fsl m a).length) (hv : fieldVariable ((fsl m a)[k]'hk) = true) : (vB m a v k).size < 2 ^ 32 := by
  obtain ⟨r, hr⟩ := step_acc he
  have := Ssz.Proofs.Reference.CallSite.EncodeChild.var_fits (D := D m a) (m := m) (child := cw m a)
    (childC := Ssz.Reference.encWalkC (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)))
    (fun j t o r h => Ssz.Proofs.Reference.EncodeWalk.encWalkC_ok _ _ _ _ _ _ _ h) hb hk hv hr
  simpa using this

def FieldAccepted (m : Bytes) (a : Args) (v k : Nat) (hk : k < (fsl m a).length) : Prop :=
  fieldVariable ((fsl m a)[k]'hk) = true →
    (vB m a v k).size < 2 ^ 32 ∧
      ∃ bytes, Ssz.Reference.encodeValue (D m a) m ((fsl m a)[k]'hk).node (fieldSlot v ((fsl m a)[k]'hk)) = .ok bytes


end

end Ssz.ARM64.ssz_encode_value
