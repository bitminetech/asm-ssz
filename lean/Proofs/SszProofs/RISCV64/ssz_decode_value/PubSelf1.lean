import SszProofs.RISCV64.ssz_decode_value.SelfCall3
import SszProofs.RISCV64.ssz_decode_value.PubDef
import SszProofs.RISCV64.MerkleRecPub

/-! The self call with the child's trace (P1, base layer of the public trace of `ssz_decode_value`).

`Good.selfCallTr` is `Good.selfCall` with `MerkleRec.callTrace` in place of `callStep`: for every start
state the child's entry, admissible environment, finished run `tr` and the caller's segment over it are
exposed (`ChildTr`), together with the child's `DecTraceAt` from the induction hypothesis. The pair
lemmas (`Pub.selfCallPair`, `Pub.selfCallMPair`, `Pub.selfCallWAnyPair`) are in PubSelf3. -/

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

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000

/-- A run from `N` to `N'` that also exposes what `T` says about its start and end states. -/
def RunTr (C : Call) (N : Nat) (R : Regs) (M : Memory → Prop) (N' : Nat) (R' : Regs) (M' : Memory → Prop)
    (T : CPU → CPU → Prop) : Prop :=
  Placed C.e.base C.e.cpu.mem → ∀ s, St C.e.base C.e.cpu.mem N R M s →
    ∃ out, T s out ∧ St C.e.base C.e.cpu.mem N' R' M' out

/-- The child call of a self call from the state `s` to the state `out`: the child's memory is the memory
of `s`, its slot is `(t, sc)` at `sp1`, its cursor is the walk state `st'`; the child has an entry, an
admissible environment `ec` (with the caller's load base and the entry `sp` `sp1`), the trace statement
`DecTraceAt` (the induction hypothesis), a finished run `tr`, and the caller's segment over the call has the
`jal` fetch and the child's accesses. -/
def ChildTr (C : Call) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState) (s out : CPU) : Prop :=
  ∃ (room : Nat) (ec : Env) (tr : List Ssz.RISCV64.Event),
    ChildSetup C.m (fun p => s.mem.read8 p) C.a (sp1 C).toNat t sc st' ∧
    entry (fun p => s.mem.read8 p) (childArgs C.m C.a j (sp1 C).toNat room) ∧
    ec.base = C.e.base ∧ ec.cpu.reg 2 = sp1 C ∧
    AdmB (C.B - 192) ec (fun p => s.mem.read8 p) (childArgs C.m C.a j (sp1 C).toNat room) ∧
    Pub.DecTraceAt (C.B - 192) (fun p => s.mem.read8 p) (childArgs C.m C.a j (sp1 C).toNat room) ∧
    Ssz.RISCV64.runCall C.e.base ec.cpu 0 tr.length = some (out, tr) ∧
    (∀ c ∈ Machine.calls C.e.base tr, c = "ssz_decode_value") ∧
    Seg C.e.base C.e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses tr) (1 + tr.length)
      ("ssz_decode_value" :: Machine.calls C.e.base tr)

section
variable {C : Call} (g : Good C)
include g

/-- **The self call with its trace** (`Good.selfCall` with `MerkleRec.callTrace`): the child's finished run
is exposed, and the induction hypothesis `htr` gives the child's `DecTraceAt`. -/
theorem Good.selfCallTr (hHR : HoldsOfResult) (htr : Pub.DecTraceBelow (rank C.m C.a))
    {N : Nat} {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_decode_value.offset)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (hcall : TopCall C.m C.a j t sc st')
    (hwf : writes C.m C.a = true → WriteCallF C.m C.a j t sc st')
    (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64)
    (hcur : st'.pos < 2 ^ 64 ∧ st'.next < 2 ^ 64)
    {P : Memory → Prop} (hP : FrameProp C P)
    {R : Regs} (r2 : R 2 = some (sp1 C)) (r10 : R 10 = some (ofN C.a.ctx))
    (r11 : R 11 = some (ofN ((D C.m C.a).nodeAddr j))) (r12 : R 12 = some (sp1 C)) (r13 : R 13 = some (cur C)) :
    RunTr C N R (CallM C t sc st' P) (N + 4) (callView R (codeOf (childOf C j t sc st')))
      (AfterM C (childOf C j t sc st') P) (ChildTr C j t sc st') := by
  intro _ s st
  have H := st.mem
  obtain ⟨F0, cu0, -, -, -, -, P0⟩ := id H
  have hs := g.childSetup H ht hcur
  have hp1 := g.sp1_toNat; have hpb := g.spBig
  generalize hsl : (sp1 C).toNat = sl at hs
  generalize hmc : (fun p => s.mem.read8 p : Bytes) = mc at hs
  have hmc' : ∀ p, s.mem.read8 p = mc p := fun p => by rw [← hmc]
  -- the child's arguments, per mode
  obtain ⟨room, hent, hrd, hwr, hfr⟩ : ∃ room, entry mc (childArgs C.m C.a j sl room) ∧
      (∀ p, readable mc (childArgs C.m C.a j sl room) p → readable C.m C.a p ∨ Within sl 32 p) ∧
      (∀ p, writable mc (childArgs C.m C.a j sl room) p → writable C.m C.a p) ∧
      (writes C.m C.a = true → ∀ x, lastStore st'.writes x ≠ none →
        writable C.m C.a (addr x) ∧ ¬writable mc (childArgs C.m C.a j sl room) (addr x)) := by
    cases hw : writes C.m C.a with
    | false =>
      obtain ⟨e1, -, e3, e4⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.measure_call g.ent hw hs hcall 0
      exact ⟨0, e1, e3, e4, fun h => by cases h⟩
    | true =>
      obtain ⟨room, e1, e2, e3, e4⟩ := hwf hw mc sl hs
      exact ⟨room, e1, e2, e3, fun _ => e4⟩
  have hrk := g.childRank (room := room) hs hcall
  have hB := g.hB; have hbd := g.hb; have hf := g.frameB
  unfold frameBytes at hf
  have hfb := child_bound (r' := rank mc (childArgs C.m C.a j sl room)) (by omega) hB
  obtain ⟨eqc, keepc⟩ := g.ihExact (C.B - 192) mc (childArgs C.m C.a j sl room)
    (by omega) hent hfb g.bcBound
  have hsp : s.reg 2 = C.e.cpu.reg 2 - ofN 192 := by
    rw [st.known 2 _ r2]; unfold sp1; rw [BitVec.sub_eq_add_neg]
  have hj : j < (D C.m C.a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall).1.1.1.1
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
  have keepOut : RunKeep (C.B - 192) ec mc (childArgs C.m C.a j sl room) out.mem := by
    have hrun' : Ssz.RISCV64.runCall ec.base ec.cpu 0 tr.length = some (out, tr) := by rw [heb]; exact hrun
    obtain ⟨f, ex, hfinal⟩ := MachineL.exec_of_runCall admc hrun'
    have hold := keepc ec admc f _ ex
    rw [hfinal] at hold
    exact hold
  have hco := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall).1
  have res := Ssz.Proofs.Reference.CallSite.DecodeChild.child_result g.ent hs hco _ _ post.res
  obtain ⟨hx, _⟩ := id g.ent
  obtain ⟨_, _, _, _, _, _, _, hwrc⟩ :=
    Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := room) hx hs
  obtain ⟨cw1, cw2⟩ := Ssz.Proofs.Reference.DecodeRequests.child_walk_stores (room := room) g.ent hs hcall
  have frm : Frm C out.mem := g.frmKeep F0 post.chg (fun p hp => by rw [post.fkeep p hp, hmc'])
  have pout : P out.mem := hP s.mem out.mem (fun k hk => by rw [post.fkeep _ (g.frameIn hk), hmc']) P0
  have hcalls : ∀ c ∈ Machine.calls ec.base tr, c = "ssz_decode_value" := by
    have hrun' : Ssz.RISCV64.runCall ec.base ec.cpu 0 tr.length = some (out, tr) := by rw [heb]; exact hrun
    obtain ⟨f, ex, -⟩ := MachineL.exec_of_runCall admc hrun'
    have G := ((eqc ec admc).2 f _ ex).1
    intro c hc
    simpa [spec] using G.calls c hc
  have DT := htr (C.B - 192) mc (childArgs C.m C.a j sl room) (by omega) hent hfb g.bcBound
  have hsp2 : ec.cpu.reg 2 = sp1 C := by
    rw [hec, MerkleRec.jal_reg' _ _ (by decide) (by decide), st.known 2 _ r2]
  rw [callee_dv] at seg
  have CT : ChildTr C j t sc st' s out := by
    subst hsl; subst hmc
    exact ⟨room, ec, tr, hs, hent, heb, hsp2, admc, DT, hrun,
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
        (Ssz.Proofs.Reference.CallSite.DecodeChild.childFuel (D C.m C.a)) j t sc st' = W at res ⊢
      cases W with
      | error c =>
        have h' : (out.reg 10).toNat = c := res
        rw [← h']
        show out.reg 10 = ofN (out.reg 10).toNat
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      | ok st'' =>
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
    rw [hW] at res
    obtain ⟨r0, ⟨pb, pe⟩, ⟨nb, ne⟩, -⟩ := res
    have dec : writes C.m C.a = true → ∃ r ws,
        decWalk (D mc (childArgs C.m C.a j sl room)) mc (endAddr mc (childArgs C.m C.a j sl room))
          (valueFuel (D mc (childArgs C.m C.a j sl room))) (nodeIndex mc (childArgs C.m C.a j sl room))
          (slotRef mc (childArgs C.m C.a j sl room)) (scope mc (childArgs C.m C.a j sl room))
          ⟨pos mc (childArgs C.m C.a j sl room), next mc (childArgs C.m C.a j sl room), []⟩ = .ok r ∧
        st''.writes = st'.writes ++ ws ∧ ∀ x, lastStore ws x = lastStore r.writes x := by
      intro _
      cases hcw : decWalk (D mc (childArgs C.m C.a j sl room)) mc (endAddr mc (childArgs C.m C.a j sl room))
          (valueFuel (D mc (childArgs C.m C.a j sl room))) (nodeIndex mc (childArgs C.m C.a j sl room))
          (slotRef mc (childArgs C.m C.a j sl room)) (scope mc (childArgs C.m C.a j sl room))
          ⟨pos mc (childArgs C.m C.a j sl room), next mc (childArgs C.m C.a j sl room), []⟩ with
      | error c => rw [(cw1 c).mp hcw] at hW; cases hW
      | ok r =>
        obtain ⟨ws, hW2, hws⟩ := cw2 r hcw
        rw [hW] at hW2
        simp only [Except.ok.injEq] at hW2
        exact ⟨r, ws, rfl, by rw [hW2], hws⟩
    refine ⟨?_, ?_, fun hw => ?_, fun hw x hx => ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [toNat_ofN_small pb, ← pe, ContractBridge.u64At_read64 _ out.mem (fun _ => rfl)]; rfl
    · apply BitVec.eq_of_toNat_eq
      rw [toNat_ofN_small nb, ← ne, ContractBridge.u64At_read64 _ out.mem (fun _ => rfl), BitVec.ofNat_add]; rfl
    · have hwc : writes mc (childArgs C.m C.a j sl room) = true := by rw [hwrc]; exact hw
      obtain ⟨r, ws, hcw, hst, hws⟩ := dec hw
      have r00 : (out.reg 10).toNat = 0 := r0
      have HS := hHR mc _ hent hwc (fun p => out.mem.read8 p) (by rw [← r00]; exact post.res) r hcw
      intro p x hp
      rw [hst, Ssz.Proofs.Reference.DecodeStores.lastStore_append] at hp
      cases hl : lastStore ws p with
      | some y =>
        rw [hl] at hp
        simp only [Option.some_or, Option.some.injEq] at hp
        subst hp
        rw [hws p] at hl
        exact HS p y hl
      | none =>
        rw [hl] at hp
        simp only [Option.none_or] at hp
        have old := cu0.holds hw p x hp
        obtain ⟨fw, fn⟩ := hfr hw p (by rw [hp]; simp)
        have hcs : ¬MerkleRec.CStack C.e 192 (C.B - 192) (addr p) := fun h =>
          g.notW_stack (MerkleRec.cstack_stack g.bcF h) fw
        have k := post.keep (addr p) fn hcs
        unfold byteAt at old ⊢
        rw [← old]
        show (⟨out.mem.read8 (addr p)⟩ : UInt8) = ⟨s.mem.read8 (addr p)⟩
        rw [k, hmc']
    · have hwc : writes mc (childArgs C.m C.a j sl room) = true := by rw [hwrc]; exact hw
      obtain ⟨r, ws, hcw, hst, hws⟩ := dec hw
      rw [hst, Ssz.Proofs.Reference.DecodeStores.lastStore_append, cu0.fit hw x hx, hws x]
      cases hl : lastStore r.writes x with
      | none => rfl
      | some y =>
        have := Ssz.Proofs.Reference.DecodeRequests.lastStore_lt mc _ hent hwc r hcw x y hl
        omega
    · intro hw p hs hc hn
      have hwc : writes mc (childArgs C.m C.a j sl room) = true := by rw [hwrc]; exact hw
      obtain ⟨r, ws, hcw, hst, hws⟩ := dec hw
      have hn' : lastStore ws p.toNat = none ∧ lastStore st'.writes p.toNat = none := by
        rw [hst, Ssz.Proofs.Reference.DecodeStores.lastStore_append] at hn
        cases h : lastStore ws p.toNat with
        | none => exact ⟨rfl, by simpa only [h, Option.none_or] using hn⟩
        | some b => simp [h] at hn
      have hstack : ¬Machine.stack (C.B - 192) ec p := by
        intro h
        unfold Machine.stack at h
        rw [hec, MerkleRec.jal_reg' _ _ (by decide) (by decide), hsp] at h
        have stackStart : 192 ≤ (C.e.cpu.reg 2).toNat := by
          have h₁ := g.spBig.1
          change 0x80000000 + C.B ≤ (C.e.cpu.reg 2).toNat at h₁
          omega
        have stackSize : C.B - 192 + 192 < 2 ^ 64 := by
          have h₁ := g.hb
          unfold bound at h₁
          omega
        exact hs (MerkleRec.cstack_stack g.bcF (MerkleRec.cstack_of stackStart stackSize h.1 h.2))
      have hkeep := keepOut hwc r hcw p hstack hc (by rw [← hws p.toNat]; exact hn'.1)
      rw [hkeep, ← hmc']
      exact cu0.keep hw p hs hc hn'.2


end

end Ssz.RISCV64.ssz_decode_value
