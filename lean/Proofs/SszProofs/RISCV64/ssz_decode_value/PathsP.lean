import SszProofs.RISCV64.ssz_decode_value.PathA6
import SszProofs.RISCV64.ssz_decode_value.PathE6
import SszProofs.RISCV64.ssz_decode_value.PathF1

/-! The integration layer with per-state runs (`RunP`, `OutcomeP`, SelfCallDefs.lean).

- `BodyP`: the body as an `OutcomeP` from 0x11c2; `BodyP.ofC` converts `Body`.
- The group statements in P form: `GroupAP`, `GroupBP` (here), `GroupCP`, `GroupDP`
  (SelfCallDefs.lean), `PathE.GroupEP` (PathE6.lean), `GroupFP` (PathF1.lean); the
  conversions from the C forms `groupBP_ofC` .. `groupFP_ofC`.
- `groupAP : GroupAP`: the leaf (`leafBody`) and the dispatch runs of group A, composed
  with a P outcome of each label.
- `alignW : AlignW` and `nestedRoom : NestedRoom` from the entry and the reference.
- `done_of_runP`, `step_of_bodyP`, `body_of_pathsP`, **`equal_of_pathsP`**. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## The body and the groups in P form -/

/-- The body with per-state runs. -/
def BodyP (C : Call) (k : Nat) : Prop :=
  OutcomeP C 0x11c2 (view0 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) (inner C) k

theorem BodyP.ofC {C : Call} {k : Nat} (h : Body C k) : BodyP C k :=
  OutcomeP.ofC ((body_iff C k).mp h)

/-- **Group A** with per-state runs. -/
def GroupAP : Prop := ∀ C, Good C →
  (IsLeaf C → BodyP C (bodyBudget C)) ∧
  (Is20 C → Out20P C (kL C) → BodyP C (bodyBudget C)) ∧
  (Is30 C → Out30P C (kL C) → BodyP C (bodyBudget C)) ∧
  (Is40 C → Out40P C (kL C) → BodyP C (bodyBudget C))

/-- **Group B** with per-state runs. -/
def GroupBP : Prop := ∀ C, Good C → Is30 C → (nd C).kind ≠ kindContainer →
  ((nd C).kind = kindByteList ∨ (nd C).kind = kindBitList) → Out30P C (kL C)

theorem groupBP_ofC (h : GroupB) : GroupBP := fun C g a b c => OutcomeP.ofC (h C g a b c)

theorem groupCP_ofC (h : GroupC) : GroupCP := fun C g a => OutcomeP.ofC (h C g a)

theorem groupDP_ofC (h : GroupD) : GroupDP := fun C g a b => OutcomeP.ofC (h C g a b)

theorem groupEP_ofC (h : GroupE) : PathE.GroupEP := fun C g a b c d => OutcomeP.ofC (h C g a b c d)

theorem groupFP_ofC (h : GroupF) : GroupFP := fun C g a => OutcomeP.ofC (h C g a)

/-! ## Group A in P form -/

section
variable {C : Call} (g : Good C)
include g

theorem leafBodyP (h : IsLeaf C) : BodyP C (bodyBudget C) := BodyP.ofC (leafBody g h)

theorem a20P (h : Is20 C) (ho : Out20P C (kL C)) : BodyP C (bodyBudget C) := by
  have hin := inner_20 h
  obtain ⟨hp, hs, hk, hv⟩ := h
  unfold BodyP
  rw [g.view0_eq, hin]
  have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x1260 (V3 C) (M0 C) 7 :=
    ((((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kindN9 g hk)).trans
      (li7 g)).trans (kind7 g hv)
  have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x1260 (V20 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 7 :=
    pre.mono (fun _ _ h => h) (fun _ h => h) (by unfold V20 keep V3 V2 V1; wkr) (fun _ h => h)
  have hb := bodyBudget_ge C
  exact (OutcomeP.pre (RunP.ofC pre') ho).le (by unfold kL; omega)

theorem a30P (h : Is30 C) (ho : Out30P C (kL C)) : BodyP C (bodyBudget C) := by
  unfold BodyP
  rw [g.view0_eq]
  have hb := bodyBudget_ge C
  rcases h with ⟨hp, hs⟩ | ⟨hp, hk⟩
  · rw [inner_30p hp hs]
    have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V1 C) (M0 C) 3 :=
      ((placeHead g hp).trans (sizeLd g)).trans (sizeZ g hs)
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 3 := by
      refine pre.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
      · unfold V30; rw [rA_place hp, bA_place hp]; unfold keep V1; wkr
      · intro mem h; rw [stA_place hp]; exact h
    exact (OutcomeP.pre (RunP.ofC pre') ho).le (by unfold kL; omega)
  · rw [inner_30n hp hk]
    have hsp := span_ge
    have R1 := nonHead g hp
    have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_50 (by omega) (by decide) (by decide)))
    have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).kind) (vy := ofN 9) at_52
      (by omega) (by decide) rfl rfl
      (by rw [tk_eq g.kindLt (by decide)]; simp only [decide_eq_false_iff_not]; exact hk)))
    have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (sl C).p) at_56 (by omega) (by decide)
      (by decide) rfl))
    have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (sl C).p) (val := ofN ((sl C).p + 8)) at_58
      (by omega) (by decide) (by decide) rfl (addN _ 8)))
    have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.jump (T := 0x12a8) at_5a (by omega) (by decide)
      (pcAdd (k := 0xce) rfl)))
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 9 := by
      refine R6.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
      unfold V30; rw [rA_non hp, bA_non hp]; unfold keep VN; wkr
    exact (OutcomeP.pre (RunP.ofC pre') ho).le (by unfold kL; omega)

theorem a40P (h : Is40 C) (ho : Out40P C (kL C)) : BodyP C (bodyBudget C) := by
  unfold BodyP
  rw [g.view0_eq]
  have hb := bodyBudget_ge C
  rcases h with ⟨hp, hs, hk⟩ | ⟨hp, hk⟩
  · rw [inner_40p hp hs hk]
    have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V2 C) (M0 C) 5 :=
      ((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kind9 g hk)
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 5 := by
      refine pre.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
      · unfold V40 keep V2 V1; wkr
      · intro mem h; rw [stA_place hp]; exact h
    exact (OutcomeP.pre (RunP.ofC pre') ho).le (by unfold kL; omega)
  · rw [inner_40n hp hk]
    have hsp := span_ge
    have R1 := nonHead g hp
    have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_50 (by omega) (by decide) (by decide)))
    have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1428) (vx := ofN (nd C).kind) (vy := ofN 9)
      at_52 (by omega) (by decide) rfl rfl (by rw [tk_eq g.kindLt (by decide), hk]; rfl)
      (pcAdd (k := 0x256) rfl)))
    have pre' : RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 6 := by
      refine R3.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
      unfold V40 keep VN; wkr
    exact (OutcomeP.pre (RunP.ofC pre') ho).le (by unfold kL; omega)

end

/-- **Group A** in P form. -/
theorem groupAP : GroupAP := fun _ g => ⟨leafBodyP g, a20P g, a30P g, a40P g⟩

/-! ## The two hypotheses of the size store, from the entry -/

/-- Finding A1, closed by the entry conjunct `WriteAligned`. -/
theorem alignW : AlignW := fun m a he hw hpl =>
  ((writeAligned_iff m a).mp (Ssz.Proofs.Reference.DecodeEntry3.writeAligned_of_entry m a he) hw).1 hpl

/-- Request R1, served by `nested_room`. -/
theorem nestedRoom : NestedRoom := fun m a he hpl st hw =>
  (Ssz.Proofs.Reference.DecodeRequests.nested_room m a he hpl st hw).1

/-! ## The step from the body in P form -/

section
variable {C : Call} (g : Good C)
include g

/-- `done_of_run` with a per-state run: only the entry state is used. -/
theorem done_of_runP {c k : Nat} {M : Memory → Prop}
    (R : RunP C 0x1180 (viewIn C) (fun mem => mem = C.e.cpu.mem) 0x190a (viewEnd C c) M k)
    (hk : k + 13 ≤ stepBound C.m C.a) (hF : ∀ mem, M mem → Frm C mem)
    (hres : ∀ mem, M mem → result C.m C.a (ofN c).toNat (fun p => mem.read8 p))
    (hrb : ∀ mem, M mem → (ofN c).toNat ≠ 0 → ∀ p, state C.m C.a p → mem.read8 p = C.m p) :
    (∃ f run, (machineB C.B).exec C.e f run) ∧
      ∀ f run, (machineB C.B).exec C.e f run →
        spec.Guarantees .riscv64 stepBound ((machineB C.B).stack C.e) C.m C.a run ∧ (machineB C.B).returned C.e f := by
  obtain ⟨u, A, n, cs, hn, hcs, hq, sg, stu⟩ := R g.adm.placed C.e.cpu (entrySt g)
  have u2 : u.reg 2 = sp1 C := stu.known 2 _ rfl
  have u8 : u.reg 8 = C.e.cpu.reg 8 := stu.known 8 _ rfl
  have u27 : u.reg 27 = C.e.cpu.reg 27 := stu.known 27 _ rfl
  have u10 : u.reg 10 = ofN c := stu.known 10 _ rfl
  have F := hF _ stu.mem
  obtain ⟨t, A2, d, q2, tpc, t2, tcs, t10, tm⟩ := leaveDone g stu.auth stu.pc u2 F.saved u8 u27
  have D := sg.done d
  refine equalAt_of_done g.adm D ?_ (by omega) ?_ ?_ ?_ ?_ g.hBt ⟨tpc, t2, tcs⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hq x h
    · exact q2 x h
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hcs x h
    · simp at h
  · rw [t10, u10, tm]; exact hres _ stu.mem
  · rw [t10, u10, tm]; exact hrb _ stu.mem
  · rw [tm]; exact F.chg

theorem equalAt_okP (hb : BodyP C (bodyBudget C)) {st : DState} (h : inner C = .ok st) :
    ((∃ f run, (machineB C.B).exec C.e f run) ∧
      ∀ f run, (machineB C.B).exec C.e f run →
        spec.Guarantees .riscv64 stepBound ((machineB C.B).stack C.e) C.m C.a run ∧ (machineB C.B).returned C.e f) ∧
      ∀ f run, (machineB C.B).exec C.e f run → RunKeep C.B C.e C.m C.a f.cpu.mem := by
  have R := ((RunP.ofC (headC g)).trans (hb.1 st h)).trans
    (RunP.ofC (tail288 g st (g.sizeOk alignW nestedRoom h)))
  have hsb := stepBound_ge C.m C.a
  have hwk : walkOf C = .ok (finOf C st) := walkOf_ok h
  have hwk' : decWalk (D C.m C.a) C.m (endAddr C.m C.a) (valueFuel (D C.m C.a)) (nodeIndex C.m C.a)
      (slotRef C.m C.a) (scope C.m C.a) ⟨pos C.m C.a, next C.m C.a, []⟩ = .ok (finOf C st) := hwk
  obtain ⟨b1, b2⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry C.m C.a g.ent (finOf C st) hwk
  constructor
  · refine done_of_runP g R (by unfold bodyBudget; omega) (fun _ h => h.1) (fun mem ⟨_, cu⟩ => ?_) (fun _ _ h => ?_)
    · apply Ssz.Proofs.Reference.DecodeEntry3.decodeValue_link_entry C.m C.a g.ent
      rw [hwk']
      refine ⟨rfl, ?_, ?_, cu.holds⟩
      · rw [ContractBridge.u64At_read64 _ mem (fun _ => rfl)]
        show (mem.read64 (cur C)).toNat = _
        rw [cu.pos, toNat_ofN_small b1]
      · rw [ContractBridge.u64At_read64 _ mem (fun _ => rfl), BitVec.ofNat_add]
        show (mem.read64 (cur C + ofN 8)).toNat = _
        rw [cu.next, toNat_ofN_small b2]
    · exact absurd rfl h
  · intro f run ex hw out hwout p hs hc hn
    rw [hwk'] at hwout
    have heq := Except.ok.inj hwout
    subst out
    obtain ⟨u, A, n, cs, _, _, _, sg, stu⟩ := R g.adm.placed C.e.cpu (entrySt g)
    obtain ⟨t, _, d, _, _, _, _, _, tm⟩ := leaveDone g stu.auth stu.pc
      (stu.known 2 _ rfl) stu.mem.1.saved (stu.known 8 _ rfl) (stu.known 27 _ rfl)
    obtain ⟨evs, hrun, _, _, _⟩ := sg.done d
    have hf := (Machine.exec_unique ex hrun).1
    rw [hf, tm]
    exact stu.mem.2.keep hw p hs hc hn


theorem equalAt_errP (hb : BodyP C (bodyBudget C)) {c : Nat} (h : inner C = .error c) :
    (∃ f run, (machineB C.B).exec C.e f run) ∧
      ∀ f run, (machineB C.B).exec C.e f run →
        spec.Guarantees .riscv64 stepBound ((machineB C.B).stack C.e) C.m C.a run ∧ (machineB C.B).returned C.e f := by
  obtain ⟨hc, B1⟩ := hb.2 c h
  have R := ((RunP.ofC (headC g)).trans B1).trans (RunP.ofC (tail280 g c))
  have hsb := stepBound_ge C.m C.a
  have hwk : walkOf C = .error c := by rw [walkOf_eq, h]; rfl
  have hwk' : decWalk (D C.m C.a) C.m (endAddr C.m C.a) (valueFuel (D C.m C.a)) (nodeIndex C.m C.a)
      (slotRef C.m C.a) (scope C.m C.a) ⟨pos C.m C.a, next C.m C.a, []⟩ = .error c := hwk
  refine done_of_runP g R (by unfold bodyBudget; omega) (fun _ h => h.1) (fun mem _ => ?_)
    (fun mem hm _ p hp => hm.2 p hp)
  apply Ssz.Proofs.Reference.DecodeEntry3.decodeValue_link_entry C.m C.a g.ent
  rw [hwk']
  exact toNat_ofN_small hc

end

/-- **The step of the recursion from the body**, P form; no open hypothesis. -/
theorem step_of_bodyP (hb : ∀ C, Good C → BodyP C (bodyBudget C)) : DecStepExact := by
  intro B m a he hBe ih
  constructor
  · intro e adm
    have hB : frameBytes * rank m a ≤ B := Nat.le_of_eq hBe.symm
    have hbd : B ≤ bound := by rw [hBe]; exact rank_fits he
    have g : Good ⟨B, m, a, e⟩ := ⟨he, adm, hB, hbd, Nat.le_of_eq hBe, ih⟩
    rcases hi : inner ⟨B, m, a, e⟩ with c | st
    · have h := equalAt_errP g (hb _ g) hi
      dsimp only at h
      exact h
    · have h := equalAt_okP g (hb _ g) hi
      dsimp only at h
      exact h.1
  · intro e adm
    have hB : frameBytes * rank m a ≤ B := Nat.le_of_eq hBe.symm
    have hbd : B ≤ bound := by rw [hBe]; exact rank_fits he
    have g : Good ⟨B, m, a, e⟩ := ⟨he, adm, hB, hbd, Nat.le_of_eq hBe, ih⟩
    rcases hi : inner ⟨B, m, a, e⟩ with c | st
    · intro f run ex hw out hwalk
      change walkOf ⟨B, m, a, e⟩ = .ok out at hwalk
      rw [walkOf_eq, hi] at hwalk
      cases hwalk
    · exact (equalAt_okP g (hb _ g) hi).2

/-! ## The assembly -/

theorem out30_ofP (hB : GroupBP) (hD : GroupDP) (hE : PathE.GroupEP) {C : Call} (g : Good C) (h : Is30 C) :
    Out30P C (kL C) := by
  by_cases k1 : (nd C).kind = kindContainer
  · exact hD C g h k1
  · by_cases k2 : (nd C).kind = kindByteList
    · exact hB C g h k1 (Or.inl k2)
    · by_cases k3 : (nd C).kind = kindBitList
      · exact hB C g h k1 (Or.inr k3)
      · exact hE C g h k1 k2 k3

/-- **`BodyP` from the path groups.** -/
theorem body_of_pathsP (hA : GroupAP) (hB : GroupBP) (hC : GroupCP) (hD : GroupDP) (hE : PathE.GroupEP)
    (hF : GroupFP) : ∀ C, Good C → BodyP C (bodyBudget C) := by
  intro C g
  obtain ⟨aLeaf, a20, a30, a40⟩ := hA C g
  by_cases hp : (sl C).form = formPlace
  · by_cases hs : (nd C).sszSize = 0
    · exact a30 (Or.inl ⟨hp, hs⟩) (out30_ofP hB hD hE g (Or.inl ⟨hp, hs⟩))
    · by_cases hk : (nd C).kind = kindContainer
      · exact a40 (Or.inl ⟨hp, hs, hk⟩) (hF C g (Or.inl ⟨hp, hs, hk⟩))
      · by_cases hv : (nd C).kind = kindVector
        · exact a20 ⟨hp, hs, hk, hv⟩ (hC C g ⟨hp, hs, hk, hv⟩)
        · exact aLeaf ⟨hp, hs, hk, hv⟩
  · by_cases hk : (nd C).kind = kindContainer
    · exact a40 (Or.inr ⟨hp, hk⟩) (hF C g (Or.inr ⟨hp, hk⟩))
    · exact a30 (Or.inr ⟨hp, hk⟩) (out30_ofP hB hD hE g (Or.inr ⟨hp, hk⟩))

/-- **`equal` from the path groups** (`AlignW` and `NestedRoom` come from the entry). -/
theorem equal_of_pathsP (hA : GroupAP) (hB : GroupBP) (hC : GroupCP) (hD : GroupDP) (hE : PathE.GroupEP)
    (hF : GroupFP) : spec.Equal .riscv64 stepBound machine :=
  equal_of_exact_step (step_of_bodyP (body_of_pathsP hA hB hC hD hE hF))

/-- **`equal` from the path groups B to F** (group A is `groupAP`). -/
theorem equal_of_pathsBF (hB : GroupBP) (hC : GroupCP) (hD : GroupDP) (hE : PathE.GroupEP) (hF : GroupFP) :
    spec.Equal .riscv64 stepBound machine :=
  equal_of_pathsP groupAP hB hC hD hE hF

end Ssz.RISCV64.ssz_decode_value
