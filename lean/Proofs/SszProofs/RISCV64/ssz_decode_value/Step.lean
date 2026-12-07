import SszProofs.RISCV64.ssz_decode_value.Fin2

/-! The step of the recursion from the body: head ++ body ++ (label 288 | label 280) ++
LEAVE, then `equalAt_of_done` (`step_of_body`, `equal_of_body`).

Two open hypotheses besides the body, both used only by the size store of label 288:
- `AlignW` (contract finding A1): in write mode a nested or top value starts at a multiple
  of 8. The contract entry does not state it; the routine stores 8-byte words there, and
  the machine refuses a misaligned store.
- `NestedRoom` (reference request R1): an accepted walk of a nested or top value ends with
  `cursor.next` at least 8 bytes past `slot.p` (its size header). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- Contract finding A1, as a hypothesis: write mode, a value not in place starts at a
multiple of 8. -/
def AlignW : Prop :=
  ∀ m a, entry m a → writes m a = true → (slotRef m a).form ≠ formPlace → (slotRef m a).p % 8 = 0

/-- Reference request R1, as a hypothesis. -/
def NestedRoom : Prop :=
  ∀ m a, entry m a → (slotRef m a).form ≠ formPlace → ∀ st,
    decWalk (D m a) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
      ⟨pos m a, next m a, []⟩ = .ok st → (slotRef m a).p + 8 ≤ st.next

/-- The budget of the body: the step bound less the head (26), label 288 (at most 11) and
LEAVE (13). -/
def bodyBudget (C : Call) : Nat := stepBound C.m C.a - 50

theorem stepBound_ge (m : Bytes) (a : Args) : 50 ≤ stepBound m a := by
  unfold stepBound stepsFor
  have : 2 ^ 6 ≤ 2 ^ (72 * (rank m a + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem walkOf_ok {C : Call} {st : DState} (h : inner C = .ok st) : walkOf C = .ok (finOf C st) := by
  rw [walkOf_eq, h, finOf_eq]

section
variable {C : Call} (g : Good C)
include g

theorem entrySt : St C.e.base C.e.cpu.mem 0x1180 (viewIn C) (fun mem => mem = C.e.cpu.mem) C.e.cpu :=
  ⟨g.pc0, Ssz.RISCV64.Bytes.Auth.refl _, g.viewIn, rfl⟩

theorem headC : RunC C 0x1180 (viewIn C) (fun mem => mem = C.e.cpu.mem) 0x11c2 (view0 C)
    (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 26 :=
  (enterC g).trans (setupC g)

/-- The size store's needs from the two hypotheses and the entry. -/
theorem Good.sizeOk (hA : AlignW) (hR : NestedRoom) {st : DState} (h : inner C = .ok st) : SizeOk C st := by
  intro hn hw
  have hpl : (slotRef C.m C.a).form ≠ formPlace := by rw [hn]; decide
  have hwk : walkOf C = .ok (finOf C st) := walkOf_ok h
  have enx : (finOf C st).next = st.next := by
    unfold finOf; split <;> rfl
  have r1 := hR C.m C.a g.ent hpl (finOf C st) hwk
  obtain ⟨-, hlt⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry C.m C.a g.ent (finOf C st) hwk
  obtain ⟨r, hr, -, hroom⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write C.m C.a g.ent hw
  have hwk' : decWalk (D C.m C.a) C.m (endAddr C.m C.a) (valueFuel (D C.m C.a)) (nodeIndex C.m C.a)
      (slotRef C.m C.a) (scope C.m C.a) ⟨pos C.m C.a, next C.m C.a, []⟩ = .ok (finOf C st) := hwk
  rw [hwk'] at hr
  cases hr
  rw [if_neg hpl] at hroom
  rw [enx] at r1 hlt hroom
  refine ⟨hA C.m C.a g.ent hw hpl, r1, hlt, fun k hk => ?_⟩
  apply (vr_iff C _).mpr
  unfold valueRegion
  rw [if_neg hpl]
  unfold Within
  rw [toNat_ofN_small (by omega)]
  omega

/-- The end of a run that reaches LEAVE: `EqualAt`'s part for this entry. -/
theorem done_of_run {c k : Nat} {M : Memory → Prop}
    (R : RunC C 0x1180 (viewIn C) (fun mem => mem = C.e.cpu.mem) 0x190a (viewEnd C c) M k)
    (hk : k + 13 ≤ stepBound C.m C.a) (hF : ∀ mem, M mem → Frm C mem)
    (hres : ∀ mem, M mem → result C.m C.a (ofN c).toNat (fun p => mem.read8 p))
    (hrb : ∀ mem, M mem → (ofN c).toNat ≠ 0 → ∀ p, state C.m C.a p → mem.read8 p = C.m p) :
    (∃ f run, (machineB C.B).exec C.e f run) ∧
      ∀ f run, (machineB C.B).exec C.e f run →
        spec.Guarantees .riscv64 stepBound ((machineB C.B).stack C.e) C.m C.a run ∧ (machineB C.B).returned C.e f := by
  obtain ⟨A, n, cs, hn, hcs, hq, hr⟩ := R
  obtain ⟨u, sg, stu⟩ := hr g.adm.placed C.e.cpu (entrySt g)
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

/-- An accepted call. -/
theorem equalAt_ok (hA : AlignW) (hR : NestedRoom) (hb : Body C (bodyBudget C)) {st : DState}
    (h : inner C = .ok st) :
    ((∃ f run, (machineB C.B).exec C.e f run) ∧
      ∀ f run, (machineB C.B).exec C.e f run →
        spec.Guarantees .riscv64 stepBound ((machineB C.B).stack C.e) C.m C.a run ∧ (machineB C.B).returned C.e f) ∧
      ∀ f run, (machineB C.B).exec C.e f run → RunKeep C.B C.e C.m C.a f.cpu.mem := by
  have R := ((headC g).trans (hb.1 st h)).trans (tail288 g st (g.sizeOk hA hR h))
  have hsb := stepBound_ge C.m C.a
  have hwk : walkOf C = .ok (finOf C st) := walkOf_ok h
  have hwk' : decWalk (D C.m C.a) C.m (endAddr C.m C.a) (valueFuel (D C.m C.a)) (nodeIndex C.m C.a)
      (slotRef C.m C.a) (scope C.m C.a) ⟨pos C.m C.a, next C.m C.a, []⟩ = .ok (finOf C st) := hwk
  obtain ⟨b1, b2⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry C.m C.a g.ent (finOf C st) hwk
  constructor
  · refine done_of_run g R (by unfold bodyBudget; omega) (fun _ h => h.1) (fun mem ⟨_, cu⟩ => ?_) (fun _ _ h => ?_)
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
    obtain ⟨A, n, cs, _, _, _, hr⟩ := R
    obtain ⟨u, sg, stu⟩ := hr g.adm.placed C.e.cpu (entrySt g)
    obtain ⟨t, _, d, _, _, _, _, _, tm⟩ := leaveDone g stu.auth stu.pc
      (stu.known 2 _ rfl) stu.mem.1.saved (stu.known 8 _ rfl) (stu.known 27 _ rfl)
    obtain ⟨evs, hrun, _, _, _⟩ := sg.done d
    have hf := (Machine.exec_unique ex hrun).1
    rw [hf, tm]
    exact stu.mem.2.keep hw p hs hc hn


/-- A refused call. -/
theorem equalAt_err (hb : Body C (bodyBudget C)) {c : Nat} (h : inner C = .error c) :
    (∃ f run, (machineB C.B).exec C.e f run) ∧
      ∀ f run, (machineB C.B).exec C.e f run →
        spec.Guarantees .riscv64 stepBound ((machineB C.B).stack C.e) C.m C.a run ∧ (machineB C.B).returned C.e f := by
  obtain ⟨hc, B1⟩ := hb.2 c h
  have R := ((headC g).trans B1).trans (tail280 g c)
  have hsb := stepBound_ge C.m C.a
  have hwk : walkOf C = .error c := by rw [walkOf_eq, h]; rfl
  have hwk' : decWalk (D C.m C.a) C.m (endAddr C.m C.a) (valueFuel (D C.m C.a)) (nodeIndex C.m C.a)
      (slotRef C.m C.a) (scope C.m C.a) ⟨pos C.m C.a, next C.m C.a, []⟩ = .error c := hwk
  refine done_of_run g R (by unfold bodyBudget; omega) (fun _ h => h.1) (fun mem _ => ?_) (fun mem hm _ p hp => hm.2 p hp)
  apply Ssz.Proofs.Reference.DecodeEntry3.decodeValue_link_entry C.m C.a g.ent
  rw [hwk']
  exact toNat_ofN_small hc

end

/-- **The step of the recursion from the body**, with the two hypotheses of the size store. -/
theorem step_of_body (hA : AlignW) (hR : NestedRoom) (hb : ∀ C, Good C → Body C (bodyBudget C)) : DecStepExact := by
  intro B m a he hBe ih
  constructor
  · intro e adm
    have hB : frameBytes * rank m a ≤ B := Nat.le_of_eq hBe.symm
    have hbd : B ≤ bound := by rw [hBe]; exact rank_fits he
    have g : Good ⟨B, m, a, e⟩ := ⟨he, adm, hB, hbd, Nat.le_of_eq hBe, ih⟩
    rcases hi : inner ⟨B, m, a, e⟩ with c | st
    · have h := equalAt_err g (hb _ g) hi
      dsimp only at h
      exact h
    · have h := equalAt_ok g hA hR (hb _ g) hi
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
    · exact (equalAt_ok g hA hR (hb _ g) hi).2

/-- **`equal` from the body.** -/
theorem equal_of_body (hA : AlignW) (hR : NestedRoom) (hb : ∀ C, Good C → Body C (bodyBudget C)) :
    spec.Equal .riscv64 stepBound machine :=
  equal_of_exact_step (step_of_body hA hR hb)

end Ssz.RISCV64.ssz_decode_value
