import SszProofs.RISCV64.ssz_decode_value.PathC3

/-! Group C: `VecFit` proved (`vecFit`), so `groupCP_of` needs only the call hypotheses.

- The entry address: a fixed-size vector's storage is `length × mem_size` of its element
  (`vector_mem`), and it fits below 2^64 (write mode `WriteRegion`, measure mode
  `MeasureOk`).
- `cursor.next`: the element has fixed size (`vector_facts`), so every accepted entry call
  leaves `cursor.next` (`fixed_acc`); it stays `next m a`, below 2^64. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr nodeWords)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)

section
variable {C : Call} (g : Good C)
include g

theorem Good.vecAddr (cf : CF C) {k : Nat} (hk : k < (nd C).length) : (sl C).p + k * (en C).memSize < 2 ^ 64 := by
  have hnd : nodeOf C.m C.a = nd C := Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq C.m C.a g.node_eq.2
  have hmem : (nd C).memSize = (nd C).length * (en C).memSize :=
    Ssz.Proofs.Reference.DecodeEntry2.vector_mem (PathE.Good.allValidE g) _ _
      (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt g.node_eq.2) cf.kv cf.ss
  have hsl : (sl C).p = (slotRef C.m C.a).p := rfl
  have hle : (slotRef C.m C.a).p + (nd C).memSize ≤ 2 ^ 64 := by
    cases hw : writes C.m C.a with
    | true =>
      have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
      obtain ⟨hfit, _⟩ := (writeRegion_iff C.m C.a).mp hwr hw
      have hpl : (slotRef C.m C.a).form = formPlace := cf.pl
      rw [if_pos hpl] at hfit
      have hinp : inPlace C.m C.a = (nd C).memSize := by
        unfold inPlace
        rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq C.m C.a g.node_eq.2]
        show (if (nd C).sszSize ≠ 0 then _ else _) = _
        rw [if_pos cf.ss]
        rfl
      rw [hinp] at hfit
      exact hfit.1
    | false =>
      have hm := (measureOk_iff C.m C.a).mp (Ssz.Proofs.Reference.DecodeEntry3.measureOk_of_entry C.m C.a g.ent) hw
      rw [hnd] at hm
      have := hm.1 cf.ss
      omega
  have h1 : (k + 1) * (en C).memSize ≤ (nd C).length * (en C).memSize := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at h1
  by_cases h0 : (en C).memSize = 0
  · rw [h0, Nat.mul_zero, Nat.add_zero]; exact cf.p64
  · omega

/-- The element of a fixed-size vector has fixed size. -/
theorem Good.elemFixed (cf : CF C) : (en C).sszSize ≠ 0 := by
  have hN := PathE.Good.allValidE g
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt g.node_eq.2
  obtain ⟨en', hen, _, hsz⟩ :=
    Ssz.Proofs.Reference.EncodeComposes.vector_facts (D C.m C.a) hN _ _ hn cf.kv
  show (nodeRec (D C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element).sszSize ≠ 0
  rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen]
  intro h0
  have hs := cf.ss
  unfold nd at hs
  rw [hsz, if_neg (by simpa using h0)] at hs
  exact hs rfl

/-- Every walk state of the loop has `cursor.next` of the entry. -/
theorem Good.vecNextEq (h20 : Is20 C) (cf : CF C) (hsc : scope C.m C.a = (nd C).sszSize) :
    ∀ k st, k ≤ (nd C).length → preC C k = .ok st → st.next = next C.m C.a := by
  intro k
  induction k with
  | zero =>
    intro st _ h
    rw [preC_zero] at h
    cases h
    rfl
  | succ k ih =>
    intro st2 hk h
    cases hp : preC C k with
    | error x =>
      have e : preC C (k + 1) = .error x := by
        rw [preC_eq, List.range_succ, List.foldlM_append, ← preC_eq, hp]; rfl
      rw [e] at h; cases h
    | ok st =>
      rw [preC_succ C k hp] at h
      have hcall : KidF C (nd C).element (tC C k) (en C).sszSize st :=
        DecCall.vec cf.pl cf.ss cf.kc cf.kv hsc k (show k < (nd C).length by omega) st hp
      obtain ⟨-, hN, hE, -⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a g.ent []
      have hco := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall).1
      have h' : decWalk (D C.m C.a) C.m (endAddr C.m C.a)
          (Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D C.m C.a)) (nd C).element (tC C k) (en C).sszSize st =
          .ok st2 := h
      have := (Ssz.Proofs.Reference.DecodeEntry2.fixed_acc hN hE _ _ _ _ _ _ hco (g.elemFixed cf) h').1
      rw [this]
      exact ih st (by omega) hp

end

/-- **`VecFit` holds.** -/
theorem vecFit : VecFit := by
  intro C g h20 hsc k st hk hp
  have cf := g.cF h20
  refine ⟨g.vecAddr cf hk, ?_⟩
  rw [g.vecNextEq h20 cf hsc k st hk.le hp]
  exact Ssz.Proofs.Reference.DecodeEntry3.next_lt _ _

/-- **Group C** (with per-state runs) from the call hypotheses only: `HoldsOfResult` (RC1),
`CallErrPos` (RC3), `KidWrite` (RC2 in group F's form). -/
theorem groupCP_of (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWrite) : GroupCP :=
  groupC hHR hEP hKW vecFit

end Ssz.RISCV64.ssz_decode_value
