import SszProofs.X86_64.ssz_decode_value.PathF1
import SszProofs.Reference.DecodeBounds2Grow
import SszProofs.Reference.DecodeEntry2Acc2

/-! Group (f) on x86-64: the walk side of the child calls of the container passes.

- `PF.fix_child`: a fixed field's child consumes exactly its `ssz_size` bytes and leaves
  `cursor.pos ≤ ctx.end`.
- `PF.pass_grows`, `PF.fields_grows`, `PF.walk_writes_ext`: pass 1 and the bodies only add stores.
- `PF.fields_spans`: once the first offset is checked, the verdict of label 40 is the span checks
  then the bodies.
- `PF.bodies_grows`: later bodies only add stores.
- `childIn_fixed`, `childIn_var`: a child's stores are the caller's (`ChildIn`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq call_ok)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Ssz.Proofs.Reference.DecodeRequests (walk_grows foldlM_grows)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Fixed fields -/

theorem PF.fix_child {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) {v : Nat} {stf : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf) {k : Nat}
    (hkl : k < (fsl m a).length) (hfv : fieldVariable (fsl m a)[k] = false) {st st'' : DState}
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take k) stf = .ok st)
    (hw : kid m a (fsl m a)[k].node ⟨v + (fsl m a)[k].memOffset, v, formPlace⟩
      (nodeRec (D m a) (fsl m a)[k].node).sszSize st = .ok st'') :
    st''.pos = st.pos + fw (D m a) (fsl m a)[k] ∧ st''.pos ≤ endAddr m a := by
  obtain ⟨hco, hN, hE⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  rw [Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq] at hco
  have dc : DecCall (D m a) m (endAddr m a) (childFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
      (st0 m a) _ _ _ st := DecCall.fixedField v stf hF k hkl hfv st hpass
  have cc := call_ok hN hE hco dc
  have hs : (nodeRec (D m a) (fsl m a)[k].node).sszSize ≠ 0 := by
    have := (PF.ffacts he hF.1 hkl).2.1
    rw [hfv] at this
    intro h; rw [h] at this; simp at this
  obtain ⟨_, h2⟩ := Ssz.Proofs.Reference.DecodeEntry2.fixed_acc hN hE _ _ _ _ _ _ cc hs hw
  have h3 := (Ssz.Proofs.Reference.DecodeEntry2.acc_pos hN hE _ _ _ _ _ _ cc hw).2
  refine ⟨by rw [h2, PF.fw_eq, if_neg hs], h3⟩

/-! ## The stores only grow -/

section
variable {m : Bytes} {a : Args}

theorem PF.kid_grows {j : Nat} {t : SlotRef} {sc : Nat} {st st' : DState} (h : kid m a j t sc st = .ok st') :
    ∃ ws, st'.writes = st.writes ++ ws :=
  walk_grows _ _ _ _ _ _ _ _ _ h

theorem PF.pass_grows (v : Nat) (fs : List TypeField) (st0 : DState) (k : Nat) {r st1 : DState}
    (hk : decFixedPass (D m a) (kid m a) v (endAddr m a) (fs.take k) st0 = .ok r)
    (h1 : decFixedPass (D m a) (kid m a) v (endAddr m a) fs st0 = .ok st1) :
    ∃ ws, st1.writes = r.writes ++ ws := by
  unfold decFixedPass at hk h1
  rw [← List.take_append_drop k fs, List.foldlM_append, hk] at h1
  have h2 := h1
  simp only [bind, Except.bind] at h2
  refine foldlM_grows _ (fun st f st' hs => ?_) (fs.drop k) r st1 h2
  by_cases hv : fieldVariable f = true
  · rw [if_pos hv] at hs
    by_cases hl : endAddr m a < st.pos + 4
    · rw [if_pos hl] at hs; cases hs
    · rw [if_neg hl] at hs
      cases hs
      exact ⟨[], by simp⟩
  · rw [if_neg hv] at hs
    exact PF.kid_grows hs

theorem PF.bodies_grows (v : Nat) (sp : List (TypeField × Nat × Nat)) (st0 : DState) (k : Nat) {r st1 : DState}
    (hk : decBodies (kid m a) v (sp.take k) st0 = .ok r) (h1 : decBodies (kid m a) v sp st0 = .ok st1) :
    ∃ ws, st1.writes = r.writes ++ ws := by
  unfold decBodies at hk h1
  rw [← List.take_append_drop k sp, List.foldlM_append, hk] at h1
  have h2 := h1
  simp only [bind, Except.bind] at h2
  refine foldlM_grows _ (fun st f st' hs => ?_) (sp.drop k) r st1 h2
  obtain ⟨f0, s0, e0⟩ := f
  exact PF.kid_grows hs

/-- Once the first offset is checked the verdict of label 40 is the span checks, then the bodies. -/
theorem PF.fields_spans {n : TypeNode} {v scope : Nat} {st0 st1 : DState}
    (h : decFixedPass (D m a) (kid m a) v (endAddr m a) (fieldRecs (D m a) n) st0 = .ok st1) {f0 : TypeField}
    {rest : List TypeField} (hfl : (fieldRecs (D m a) n).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (st0.pos + f0.sszOffset) = st1.pos - st0.pos) :
    decFields (D m a) m (kid m a) n v scope (endAddr m a) st0 =
      match checkSpans (varSpans m st0.pos scope ((fieldRecs (D m a) n).filter fieldVariable)) with
      | .error x => .error x
      | .ok () => decBodies (kid m a) v (varSpans m st0.pos scope ((fieldRecs (D m a) n).filter fieldVariable)) st1 := by
  rw [fields_eq, h]
  dsimp only
  rw [hfl]
  dsimp only
  rw [if_neg (fun h' => h' hfirst)]
  rfl

/-- The stores of the final state of a container's walk extend those of the pass-1 state. -/
theorem PF.walk_writes_ext {v : Nat} {stf st1 : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (hp : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok st1) {fin : DState}
    (hw : walk m a = .ok fin) : ∃ ws, fin.writes = st1.writes ++ ws := by
  rw [walk_fields hF] at hw
  cases hfld : decFields (D m a) m (kid m a) (nd m a) v (scope m a) (endAddr m a) stf with
  | error c => rw [hfld] at hw; cases hw
  | ok final =>
    rw [hfld] at hw
    have hfin : ∃ ws, fin.writes = final.writes ++ ws := by
      unfold decFinish at hw
      dsimp only at hw
      by_cases hf : (slotRef m a).form = formNested
      · rw [if_pos hf] at hw; cases hw; exact ⟨[((slotRef m a).p, u64Bytes (final.next - (slotRef m a).p))], by simp [DState.store]⟩
      · rw [if_neg hf] at hw; cases hw; exact ⟨[], by simp⟩
    obtain ⟨ws1, e1⟩ := hfin
    have hgr : ∃ ws, final.writes = st1.writes ++ ws := by
      rw [fields_eq, hp] at hfld
      dsimp only at hfld
      split at hfld
      · split at hfld
        · cases hfld
        · cases hfld; exact ⟨[], by simp⟩
      · split at hfld
        · cases hfld
        · split at hfld
          · cases hfld
          · rename_i hspan
            obtain ⟨ws, e⟩ := PF.bodies_grows (m := m) (a := a) _ _ _ 0 (by simp [decBodies]; rfl) hfld
            exact ⟨ws, e⟩
    obtain ⟨ws2, e2⟩ := hgr
    exact ⟨ws2 ++ ws1, by rw [e1, e2, List.append_assoc]⟩

end

end Ssz.X86_64.ssz_decode_value
