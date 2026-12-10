import SszProofs.RISCV64.ssz_deserialize.Gen
import SszProofs.RISCV64.ssz_deserialize.PubMeasureRead
import SszProofs.RISCV64.ssz_deserialize_size.PubCallee

/-! The call of `ssz_decode_value` for the public trace: `callStep` and `callTo` with the callee's
admissible entry and its run exposed, and the run to the `jal` given by explicit accesses (the
pair proof uses the same accesses for both runs). -/

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.RISCV64.ssz_deserialize_size (decTraceTop4224)
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- `Out`, with the callee's admissible entry and its run. -/
structure OutP (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) (xn : List (Addr × Addr)) (J : Nat)
    (out : CPU) (trace : List Event) (e' : Env) : Prop where
  O : Out base e m a P xn J out trace e'
  adm : ssz_decode_value.AdmB cBound e' (mcOf base e a P xn) (calleeA m a P)
  run : runCall e'.base e'.cpu 0 trace.length = some (out, trace)

theorem callStepP {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {x xn : List (Addr × Addr)} (hxx : x = xn) (hx : XN P xn)
    (hform : u64At (mcOf base e a P xn) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (hnx : (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P xn) (slN P + 40) =
        (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    {J : Nat} {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0)
    (hrel : ofN J + rel = ofN 0x1540) {s : CPU} (stJ : St Tr base e.cpu J (Wx base a P x e m) (viewJ a P) s) :
    ∃ (e' : Env) (out : CPU) (trace : List Event),
      e'.cpu = (jalOp rel).step s ∧ e'.base = base ∧
      ssz_decode_value.AdmB cBound e' (mcOf base e a P xn) (calleeA m a P) ∧
      runCall e'.base e'.cpu 0 trace.length = some (out, trace) ∧
      Seg base e.cpu.mem s 0 out 0 ((jalOp rel).accesses s ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName base ((jalOp rel).step s).pc :: Machine.calls base trace) ∧
      Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound e')
        (mcOf base e a P xn) (calleeA m a P) (Machine.project cBound e' out trace) ∧
      out.pc = ((jalOp rel).step s).reg 1 ∧ out.reg 2 = ((jalOp rel).step s).reg 2 ∧
      (∀ y ∈ Machine.calleeSaved, out.reg y = ((jalOp rel).step s).reg y) ∧ Placed base out.mem ∧
      CalleeFacts m a P (mcOf base e a P xn) ∧
      Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.type) (descriptorAt (mcOf base e a P xn) a.type) := by
  have hD := ssz_deserialize_size.decAll
  have C := callFacts g hp
  have S := setup g C hx hform hnx
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree S.valid S.desc
  have hw0 : ctxWrite (mcOf base e a P xn) (a.scratch + 96) = 0 := by
    unfold ctxWrite; rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact w_write C hx
  have CF := callee S hw0
  have eqC : MachineL.EqualAt Ssz.Contract.DecodeValue.spec .riscv64 ssz_decode_value.stepBound
      (ssz_decode_value.machineB cBound) (mcOf base e a P xn) (calleeA m a P) :=
    hD cBound _ _ CF.entry CF.rank (by unfold cBound ssz_decode_value.bound; omega)
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  have listed' : localAt (s.pc - base).toNat = some (jalOp rel) := stJ.listed (by have := span_lt placed; omega) listed
  have perms : ((jalOp rel).accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [stJ.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := J) (w := 4) hJ hJ2]
  have hmem : ∀ p, s.mem.read8 p = mcOf base e a P xn p := by
    intro p; rw [stJ.mem, Wx_eq base e m a P x xn hxx]; rfl
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, segC, G, opc, osp, osaved, opl⟩ :=
    LocalCallL.call eqC adm.view.ram 0 stJ.auth listed' perms rfl
      (fun sail bd vw => callee_adm g C hx CF hS hJ hJ2 hrel stJ.pc stJ.auth hmem (stJ.known 2 _ rfl)
        (stJ.known 10 _ rfl) (stJ.known 11 _ rfl) (stJ.known 12 _ rfl) (stJ.known 13 _ rfl) sail bd vw)
  exact ⟨e', out, trace, he'c, he'b, adm', by rw [he'c, he'b]; exact hrun, segC, G, opc, osp, osaved, opl, CF, hS⟩

/-- The run to the `jal` (explicit accesses `A1`), the call, and the state after it. -/
theorem callToP {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {x xn : List (Addr × Addr)} (hxx : x = xn) (hx : XN P xn)
    (hform : u64At (mcOf base e a P xn) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (hnx : (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P xn) (slN P + 40) =
        (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    {J : Nat} {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0)
    (hrel : ofN J + rel = ofN 0x1540) {A1 : List Access} {n1 : Nat}
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x1e40 [] (view0 a e.cpu) J (Wx base a P x e m) (viewJ a P) A1 n1) :
    ∃ (e' : Env) (out : CPU) (trace : List Event),
      Seg base e.cpu.mem e.cpu 0 out 0 (A1 ++ [Access.fetch (base + ofN J) 4] ++ Machine.accesses trace)
        (n1 + (1 + trace.length)) ("ssz_decode_value" :: Machine.calls base trace) ∧
      OutP base e m a P xn J out trace e' := by
  obtain ⟨R1, -⟩ := H1 e m g
  have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
  obtain ⟨s, seg1, stJ⟩ := R1 placed e.cpu (st0 g)
  have C := callFacts g hp
  obtain ⟨e', out, trace, he'c, he'b, cadm, crun, segC, G, opc, osp, osaved, opl, CF, hS⟩ :=
    callStepP g hp hxx hx hform hnx listed hJ hJ2 hrel stJ
  have spcE : s.reg 2 = spc P := stJ.known 2 _ rfl
  have e2 : e'.cpu.reg 2 = spc P := by rw [he'c, jal_reg' rel s (by decide) (by decide), spcE]
  have hpcs : s.pc = base + ofN J := stJ.pc
  have jacc : (jalOp rel).accesses s = [Access.fetch (base + ofN J) 4] := by
    show [Access.fetch s.pc 4] = _; rw [hpcs]
  have nm : Machine.calleeName base ((jalOp rel).step s).pc = "ssz_decode_value" := by
    have : ((jalOp rel).step s).pc = base + ofN 0x1540 := by
      rw [show ((jalOp rel).step s).pc = s.pc + rel from jal_pc1 rel s, hpcs, BitVec.add_assoc, hrel]
    rw [this]; exact callee_name base
  have big := spBig C
  have sl := slN_eq g C
  have outEq : ∀ p, ¬Within (slN P + 32) 16 p → ¬Machine.stack cBound e' p →
      out.mem.read8 p = mcOf base e a P xn p := fun p h1 h2 => G.unchanged p (fun hw => h1 (CF.writes p hw)) h2
  have slotOut : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [← mc_slot C hx hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [outEq _ ?_ ?_]
    · rfl
    · unfold Within slot; rw [sl]; generalize P.sp = sp at *; bv_omega
    · unfold Machine.stack cBound slot; rw [e2]; unfold spc; generalize P.sp = sp at *; bv_omega
  refine ⟨e', out, trace, ?_, ?_⟩
  · refine (seg1.trans segC).cast ?_ rfl ?_
    · rw [jacc]; simp
    · rw [nm]; rfl
  · refine ⟨⟨opl, segC.auth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, outEq, slotOut, e2, he'b, G, CF, ?_, ?_⟩, cadm, crun⟩
    · have h1 : ((jalOp rel).step s).reg 1 = s.pc + 4#64 := by
        have := jal_reg1 rel s 1
        simpa [jalOp] using this
      rw [opc, h1, hpcs, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
    · rw [osp, jal_reg' rel s (by decide) (by decide), spcE]
    · rw [osaved 9 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 9 _ rfl
    · rw [osaved 18 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 18 _ rfl
    · rw [osaved 19 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 19 _ rfl
    · rw [osaved 20 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 20 _ rfl
    · rw [osaved 22 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 22 _ rfl
    · rw [osaved 8 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.frame 8 rfl
    · rw [osaved 27 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.frame 27 rfl
    · have hs := G.steps
      have hst : (Machine.project cBound e' out trace).steps = trace.length := rfl
      rw [hst] at hs
      have h22 : ssz_decode_value.rank (mcOf base e a P xn) (calleeA m a P) ≤ 22 := by
        have := CF.rank; unfold ssz_decode_value.frameBytes cBound at this; omega
      exact le_trans hs (ssz_decode_value.stepsFor_mono h22)
    · intro c hc
      have := G.calls c (by show c ∈ Machine.calls e'.base trace; rw [he'b]; exact hc)
      simpa [Ssz.Contract.DecodeValue.spec] using this


private theorem calleeA_eq {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (C : CallFacts e m a P) :
    calleeA m a P = ⟨a.scratch + 96, ndP a P, slN P, slN P + 32, a.type, 0⟩ := by
  unfold calleeA Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs
  rw [nodeAddr_eq g C]

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}

/-- Match the exact callee accesses, steps and calls inside the common wrapper prefix. -/
theorem measurePrefixPair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {x xn : List (Addr × Addr)} (hxx : x = xn) (hx : XN P xn)
    (forms : ∀ e m, Good base e m a P →
      u64At (mcOf base e a P xn) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (next : ∀ e m, Good base e m a P →
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P xn) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    {J : Nat} {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0)
    (hrel : ofN J + rel = ofN 0x1540) {k : Nat}
    (pre : RunG base a P 0x1e40 (fun _ _ => []) (fun e _ => view0 a e.cpu)
      J (Wx base a P x) (fun _ _ => viewJ a P) k) :
    ∃ c₁ c₂ out₁ out₂ tr₁ tr₂ A n cs,
      Seg base e₁.cpu.mem e₁.cpu 0 out₁ 0 A n cs ∧
      Seg base e₂.cpu.mem e₂.cpu 0 out₂ 0 A n cs ∧
      Out base e₁ m₁ a P xn J out₁ tr₁ c₁ ∧ Out base e₂ m₂ a P xn J out₂ tr₂ c₂ := by
  obtain ⟨A, n, _, H⟩ := pre
  obtain ⟨c₁, out₁, tr₁, S₁, O₁⟩ := callToP g₁ hp hxx hx (forms e₁ m₁ g₁) (next e₁ m₁ g₁)
    listed hJ hJ2 hrel H
  obtain ⟨c₂, out₂, tr₂, S₂, O₂⟩ := callToP g₂ hp hxx hx (forms e₂ m₂ g₂) (next e₂ m₂ g₂)
    listed hJ hJ2 hrel H
  have ha : calleeA m₂ a P = calleeA m₁ a P :=
    (calleeA_eq g₂ (callFacts g₂ hp)).trans (calleeA_eq g₁ (callFacts g₁ hp)).symm
  have ent₂ := O₂.O.CF.entry
  have adm₂ := O₂.adm
  rw [ha] at ent₂ adm₂
  have hread := measureTopAgree g₁ g₂ hp agree hx forms next
  obtain ⟨As, ns, css, HT⟩ := decTraceTop4224 _ _ O₁.O.CF.entry O₁.O.CF.rank base (spc P)
  obtain ⟨hA₁, hn₁, hcs₁⟩ := HT c₁ _ O₁.O.eb O₁.O.e2 O₁.O.CF.entry O₁.adm
    (fun _ _ => rfl) _ _ _ O₁.run
  obtain ⟨hA₂, hn₂, hcs₂⟩ := HT c₂ _ O₂.O.eb O₂.O.e2 ent₂ adm₂ hread _ _ _ O₂.run
  have hcs : Machine.calls base tr₂ = Machine.calls base tr₁ := by
    calc
      Machine.calls base tr₂ = Machine.calls c₂.base tr₂ := congrArg (fun b => Machine.calls b tr₂) O₂.O.eb.symm
      _ = css := hcs₂
      _ = Machine.calls c₁.base tr₁ := hcs₁.symm
      _ = Machine.calls base tr₁ := congrArg (fun b => Machine.calls b tr₁) O₁.O.eb
  refine ⟨c₁, c₂, out₁, out₂, tr₁, tr₂, _, _, _, S₁, ?_, O₁.O, O₂.O⟩
  rw [hA₁, hn₁]
  rw [hA₂, hn₂, hcs] at S₂
  exact S₂

end

end Ssz.RISCV64.ssz_deserialize
