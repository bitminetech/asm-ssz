import SszProofs.RISCV64.ssz_decode_value.PubSelf1

/-! The measure mode self call with the child's trace (`Good.selfCallMTr`), as `Good.selfCallM` with
`MerkleRec.callTrace` (see PubSelf1). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs TopCall)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)

section
variable {C : Call} (g : Good C)
include g

/-- **`Good.selfCallM` with the child's trace** (measure mode, a fixed-size child in place; the child's
setup is that of `wrapSlot t` and `wrapState st'`). -/
theorem Good.selfCallMTr (hHR : HoldsOfResult) (htr : Pub.DecTraceBelow (rank C.m C.a))
    {N : Nat} {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (hcall : TopCall C.m C.a j t sc st')
    (hw0 : writes C.m C.a = false) (hfix : (nodeRec (D C.m C.a) j).sszSize ≠ 0)
    (ht : t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) (hpos : st'.pos < 2 ^ 64)
    {P : Memory → Prop} (hP : FrameProp C P)
    {R : Regs} (r2 : R 2 = some (sp1 C)) (r10 : R 10 = some (ofN C.a.ctx))
    (r11 : R 11 = some (ofN ((D C.m C.a).nodeAddr j))) (r12 : R 12 = some (sp1 C)) (r13 : R 13 = some (cur C)) :
    RunTr C N R (CallM C t sc st' P) (N + 4) (callView R (codeOf (childOf C j t sc st')))
      (AfterM C (childOf C j t sc st') P) (ChildTr C j (wrapSlot t) sc (wrapState st')) := by
  intro _ s st
  have H := st.mem
  have Hw := callM_wrap H
  obtain ⟨F0, cu0, -, -, -, -, P0⟩ := id H
  obtain ⟨-, hN', hE'⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a g.ent []
  obtain ⟨hcoK, hlevK⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall
  have hpl : t.form = formPlace := by
    rcases hcoK.1.1.2.1 with h | ⟨h, -⟩
    · exact h
    · exact absurd h hfix
  have hcow := Ssz.Proofs.Reference.DecodeMeasureWrap.callOk_wrap hcoK hfix (t.p % 2 ^ 64) (st'.next % 2 ^ 64)
  have hs := g.childSetup Hw ⟨Nat.mod_lt _ (by decide), ht.1, ht.2.1, ht.2.2⟩ ⟨hpos, Nat.mod_lt _ (by decide)⟩
  have hp1 := g.sp1_toNat; have hpb := g.spBig
  generalize hsl : (sp1 C).toNat = sl at hs
  generalize hmc : (fun p => s.mem.read8 p : Bytes) = mc at hs
  have hmc' : ∀ p, s.mem.read8 p = mc p := fun p => by rw [← hmc]
  obtain ⟨hent, hres0, hrd, hwr⟩ := Ssz.Proofs.Reference.DecodeMeasureWrap.wrap_entry (room := 0) g.ent hw0 hs hcow hlevK hfix
  have hrk := g.childRankW (room := 0) hs hcall
  have hB := g.hB; have hbd := g.hb; have hf := g.frameB
  unfold frameBytes at hf
  have hfb := child_bound (r' := rank mc (childArgs C.m C.a j sl 0)) (by omega) hB
  have eqc := g.ih (C.B - 192) mc (childArgs C.m C.a j sl 0) (by omega) hent hfb g.bcBound
  have hsp : s.reg 2 = C.e.cpu.reg 2 - ofN 192 := by
    rw [st.known 2 _ r2]; unfold sp1; rw [BitVec.sub_eq_add_neg]
  have hj : j < (D C.m C.a).nodesCount := hcoK.1.1.1
  obtain ⟨-, d2, -, -, nf, -, ff⟩ := g.desc
  have hnd : (D C.m C.a).nodeAddr j < 2 ^ 64 := by
    rw [nodeAddr_eq]
    have : 72 * j + 72 ≤ 72 * (D C.m C.a).nodesCount := by omega
    omega
  have h12 : s.reg 12 = ofN sl := by
    rw [st.known 12 _ r12, ← hsl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, ec, tr, hec, heb, admc, hrun, seg, post⟩ := MerkleRec.callTrace eqc g.adm st.auth st.pc
    listed hN even target hmc' F0.chg hsp g.bcF (by decide)
    (argRegs4' (st.known 10 _ r10) (st.known 11 _ r11) h12 (st.known 13 _ r13))
    (fit4 (x0 := C.a.ctx) (x1 := (D C.m C.a).nodeAddr j) (x2 := sl) (x3 := C.a.cursor) (by have := g.ctxFit; omega) hnd (by rw [← hsl]; exact (sp1 C).isLt) (by have := g.curFit; omega))
    (by simp [args])
    (fun p hp => by
      rcases hrd p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (g.slotFrame hsl h)))
    hwr
  have res := hres0 _ _ post.res
  have hind := Ssz.Proofs.Reference.DecodeMeasureWrap.walk_slot_indep (m := C.m) hN' hE' hcoK hcow rfl rfl
  have frm : Frm C out.mem := g.frmKeep F0 post.chg (fun p hp => by rw [post.fkeep p hp, hmc'])
  have pout : P out.mem := hP s.mem out.mem (fun k hk => by rw [post.fkeep _ (g.frameIn hk), hmc']) P0
  have hcalls : ∀ c ∈ Machine.calls ec.base tr, c = "ssz_decode_value" := by
    have hrun' : Ssz.RISCV64.runCall ec.base ec.cpu 0 tr.length = some (out, tr) := by rw [heb]; exact hrun
    obtain ⟨f, ex, -⟩ := MachineL.exec_of_runCall admc hrun'
    have G := ((eqc ec admc).2 f _ ex).1
    intro c hc
    simpa [spec] using G.calls c hc
  have DT := htr (C.B - 192) mc (childArgs C.m C.a j sl 0) (by omega) hent hfb g.bcBound
  have hsp2 : ec.cpu.reg 2 = sp1 C := by
    rw [hec, MerkleRec.jal_reg' _ _ (by decide) (by decide), st.known 2 _ r2]
  rw [callee_dv] at seg
  have CT : ChildTr C j (wrapSlot t) sc (wrapState st') s out := by
    subst hsl; subst hmc
    exact ⟨0, ec, tr, hs, hent, heb, hsp2, admc, DT, hrun,
      fun c hc => hcalls c (by rw [heb]; exact hc), seg⟩
  refine ⟨out, CT, ⟨?_, seg.auth, ?_, frm, ?_, pout⟩⟩
  · rw [post.pc, st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · intro x v hx
    unfold callView at hx
    by_cases h10 : x = 10
    · subst h10
      simp only [if_true, Option.some.injEq] at hx
      subst hx
      rw [childOf_eq]
      generalize decWalk (D C.m C.a) C.m (endAddr C.m C.a)
        (Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D C.m C.a)) j t sc st' = W1 at hind ⊢
      generalize decWalk (D C.m C.a) C.m (endAddr C.m C.a)
        (Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D C.m C.a)) j (wrapSlot t) sc (wrapState st') = W2 at hind res
      cases W1 with
      | error c =>
        cases W2 with
        | error c' =>
          have hc : c = c' := hind
          subst hc
          have h' : (out.reg 10).toNat = c := res
          rw [← h']
          show out.reg 10 = ofN (out.reg 10).toNat
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        | ok r => exact absurd hind id
      | ok st'' =>
        cases W2 with
        | error c' => exact absurd hind id
        | ok r =>
          have h' : (out.reg 10).toNat = 0 := res.1
          apply BitVec.eq_of_toNat_eq; rw [h']; rfl
    · rw [if_neg h10] at hx
      by_cases hk : KeepR x
      · rw [if_pos hk] at hx
        rcases hk with rfl | hm
        · rw [post.sp]; exact st.known 2 _ hx
        · rw [post.saved x hm]; exact st.known x _ hx
      · rw [if_neg hk] at hx; cases hx
  · intro st'' hW
    rw [childOf_eq] at hW
    rw [hW] at hind
    generalize hW2 : decWalk (D C.m C.a) C.m (endAddr C.m C.a)
        (Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D C.m C.a)) j (wrapSlot t) sc (wrapState st') = W2 at hind res
    cases W2 with
    | error c' => exact absurd hind id
    | ok r =>
      obtain ⟨hpr, hnx⟩ := hind
      obtain ⟨r0, ⟨pb, pe⟩, ⟨nb, ne⟩⟩ := res
      have hn1 : st''.next = st'.next := (hnx hfix hpl).1
      have hn2 : r.next = st'.next % 2 ^ 64 := (hnx hfix hpl).2
      refine ⟨?_, ?_, fun hw => ?_, fun hw x hx => ?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq
        rw [hpr, toNat_ofN_small pb, ← pe, ContractBridge.u64At_read64 _ out.mem (fun _ => rfl)]; rfl
      · apply BitVec.eq_of_toNat_eq
        have e1 : (out.mem.read64 (cur C + ofN 8)).toNat = r.next := by
          rw [← ne, ContractBridge.u64At_read64 _ out.mem (fun _ => rfl), BitVec.ofNat_add]; rfl
        rw [e1, BitVec.toNat_ofNat, hn1, hn2]
      · rw [hw0] at hw; cases hw
      · rw [hw0] at hw; cases hw
      · intro hw; rw [hw0] at hw; cases hw

end

end Ssz.RISCV64.ssz_decode_value
