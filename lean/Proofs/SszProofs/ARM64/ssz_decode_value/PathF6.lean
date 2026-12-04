import SszProofs.ARM64.ssz_decode_value.PathF5
import SszProofs.Reference.DecodeBounds2Grow

/-!
Group (f), pass 1, a fixed field (2420 to 2488, then 2492, 2496): `DE_CHILD` of the field's
node in place at `v + mem_offset`, offsets from `v`, scope its `ssz_size` (BL at 2484, the
oracle `CallF`), a refusal to 280.

- `fix_child`: the walk side: the child consumes exactly `ssz_size` bytes and leaves
  `cursor.pos ≤ ctx.end`.
- `nodes_T0`, `node_rec`: the `nodes` word of the `Ctx` and a node record word.
- `fix_setup`: 2420 to 2480 (the slot at `S0 + 96`, X0 to X3).
- `iter_fix`: 2360 to 2496.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err call_ok)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- The walk side of a fixed field of pass 1. -/
theorem fix_child (he : entry m a) {v : Nat} {stf : DState}
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf) {k : Nat}
    (hkl : k < (fsl m a).length) (hfv : fieldVariable (fsl m a)[k] = false) {st st'' : DState}
    (hpass : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take k) stf = .ok st)
    (hw : kid m a (fsl m a)[k].node ⟨v + (fsl m a)[k].memOffset, v, Ssz.Layout.formPlace⟩
      (nodeRec (D m a) (fsl m a)[k].node).sszSize st = .ok st'') :
    st''.pos = st.pos + fw (D m a) (fsl m a)[k] ∧ st''.pos ≤ endAddr m a := by
  obtain ⟨hco, hN, hE, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  rw [Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq] at hco
  have dc : DecCall (D m a) m (endAddr m a) (childFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
      (st0 m a) _ _ _ st := DecCall.fixedField v stf hF k hkl hfv st hpass
  have cc := call_ok hN hE hco dc
  have hs : (nodeRec (D m a) (fsl m a)[k].node).sszSize ≠ 0 := by
    have := (ffacts he hF.1 hkl).2.1
    rw [hfv] at this
    intro h; rw [h] at this; simp at this
  obtain ⟨_, h2⟩ := Ssz.Proofs.Reference.DecodeEntry2.fixed_acc hN hE _ _ _ _ _ _ cc hs hw
  have h3 := (Ssz.Proofs.Reference.DecodeEntry2.acc_pos hN hE _ _ _ _ _ _ cc hw).2
  refine ⟨by rw [h2, fw_eq, if_neg hs], h3⟩

/-- The `nodes` word of the `Ctx` after ENTER. -/
theorem nodes_T0 (he : entry m a) (A : Adm e m a) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.ctx + 0#64) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.ctx + 0#64) = BitVec.ofNat 64 (a.desc + (D m a).nodesOffset) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.ctx + 0#64)] := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have r : ∀ q, Ssz.Layout.Within (a.ctx + 0) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  rw [show BitVec.ofNat 64 a.ctx + 0#64 = BitVec.ofNat 64 (a.ctx + 0) from ofNat_add _ _]
  refine ⟨rdok he A (by omega) r, ?_, good_rd A (by omega) r o⟩
  rw [rd_val0 A (by omega) r, Nat.add_zero]
  have h2 : Ssz.Layout.ctxNodes m a.ctx = a.desc + (Ssz.Layout.descriptorAt m a.desc).nodesOffset := he.1.2.2.2.1
  unfold Ssz.Layout.ctxNodes at h2
  rw [h2]; try rfl

/-- The `ssz_size` word of node `j`. -/
theorem node_rec (he : entry m a) (A : Adm e m a) {j : Nat} (hj : j < (D m a).nodesCount) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 ((D m a).nodeAddr j) + 24#64) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr j) + 24#64) =
        BitVec.ofNat 64 (nodeRec (D m a) j).sszSize ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr j) + 24#64)] := by
  obtain ⟨nf, nr⟩ := node_bytes he j hj 24 (by omega)
  rw [show BitVec.ofNat 64 ((D m a).nodeAddr j) + 24#64 = BitVec.ofNat 64 ((D m a).nodeAddr j + 24) from
    ofNat_add _ _]
  refine ⟨rdok he A nf nr, ?_, good_rd A nf nr o⟩
  rw [rd_val0 A nf nr]
  have hn : nodeRec (D m a) j = Ssz.Layout.nodeAt m ((D m a).nodeAddr j) := by
    unfold nodeRec
    first | rfl | (simp only [Ssz.Layout.Descriptor.node?, if_pos hj]; rfl)
  rw [hn]; try rfl

end

end Ssz.ARM64.ssz_decode_value
