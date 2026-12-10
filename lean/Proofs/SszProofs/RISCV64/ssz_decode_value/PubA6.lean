import SszProofs.RISCV64.ssz_decode_value.PubA5

/-! The trace step from the pieces (P0): `decTraceStep_of_pairs`, `decTraceMono`, and the assembly
`publicTrace_of_groups`. -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000

/-- Two good agreeing calls run the same accesses from the entry to the return (the head, the body, a
tail and LEAVE), each with its own count and calls (equal by `done_same`). -/
theorem finish_pair (hBody : ∀ C₁ C₂, GoodPair C₁ C₂ → BodyPair C₁ C₂) {C₁ C₂ : Call} (gp : GoodPair C₁ C₂) :
    ∃ (A : List Access) (n₁ n₂ : Nat) (cs₁ cs₂ : List String) (o₁ o₂ : CPU),
      (∀ x ∈ cs₁, x = "ssz_decode_value") ∧ (∀ x ∈ cs₂, x = "ssz_decode_value") ∧
      Done C₁.e.base C₁.e.cpu o₁ A n₁ cs₁ ∧ Done C₁.e.base C₂.e.cpu o₂ A n₂ cs₂ := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have ag := gp.agree
  have hb := hBody C₁ C₂ gp
  have fin : ∀ {c : Nat} {M₁ M₂ : Memory → Prop},
      RunPair C₁ C₂ 0x1540 (viewIn C₁) (viewIn C₂) (fun mem => mem = C₁.e.cpu.mem) (fun mem => mem = C₂.e.cpu.mem)
        0x1cca (viewEnd C₁ c) (viewEnd C₂ c) M₁ M₂ → (∀ mem, M₁ mem → Frm C₁ mem) → (∀ mem, M₂ mem → Frm C₂ mem) →
      ∃ (A : List Access) (n₁ n₂ : Nat) (cs₁ cs₂ : List String) (o₁ o₂ : CPU),
        (∀ x ∈ cs₁, x = "ssz_decode_value") ∧ (∀ x ∈ cs₂, x = "ssz_decode_value") ∧
        Done C₁.e.base C₁.e.cpu o₁ A n₁ cs₁ ∧ Done C₁.e.base C₂.e.cpu o₂ A n₂ cs₂ := by
    intro c M₁ M₂ R hF₁ hF₂
    obtain ⟨t₁, t₂, A, n₁, n₂, cs₁, cs₂, k₁, k₂, sg₁, sg₂, u₁, u₂⟩ :=
      R g₁.adm.placed g₂.adm.placed C₁.e.cpu C₂.e.cpu (entrySt g₁) (entrySt g₂)
    have F₁ := hF₁ _ u₁.mem
    have F₂ := hF₂ _ u₂.mem
    obtain ⟨o₁, d₁⟩ := leaveDone' g₁ u₁.auth u₁.pc (u₁.known 2 _ rfl) F₁.saved
    obtain ⟨o₂, d₂⟩ := leaveDone' g₂ u₂.auth u₂.pc (u₂.known 2 _ rfl) F₂.saved
    have hL : FrameMacros.leaveAcc C₂.e.base 0x1cca (sp0 C₂) = FrameMacros.leaveAcc C₁.e.base 0x1cca (sp0 C₁) := by
      have e1 : sp0 C₂ = sp0 C₁ := ag.sp
      rw [ag.base, e1]
    rw [hL] at d₂
    have D₂ := sg₂.done d₂
    rw [ag.base] at D₂
    exact ⟨_, _, _, _, _, o₁, o₂, by simpa using k₁, by simpa using k₂, sg₁.done d₁, D₂⟩
  rcases hv : inner C₁ with c | st
  · have r := hb.2.2 c hv
    exact fin ((headPair C₁ C₂ gp).trans (r.trans (tail280Pair C₁ C₂ gp c))) (fun _ h => h.1) (fun _ h => h.1)
  · have r := hb.2.1 st hv
    exact fin ((headPair C₁ C₂ gp).trans (r.trans (tail288Pair C₁ C₂ gp st (g₁.sizeOk alignW nestedRoom hv)
      (g₂.sizeOk alignW nestedRoom (by rw [← Agree2.inner g₁ ag]; exact hv)))))
      (fun _ h => h.1) (fun _ h => h.1)

/-- The trace step of the recursion from the pieces. -/
theorem decTraceTop_step_of_pairs (hBody : ∀ C₁ C₂, GoodPair C₁ C₂ → BodyPair C₁ C₂)
    (B : Nat) (m : Bytes) (a : Args) (he : entry m a) (hB : B = frameBytes * rank m a)
    (ih : DecTraceBelow (rank m a)) : DecTraceTopAt B m a := by
  intro base sp
  by_cases ex : ∃ (e : Env) (m' : Bytes) (a' : Args), (∃ r, a' = a.setRoom r) ∧ e.base = base ∧
      e.cpu.reg 2 = sp ∧ entry m' a' ∧ AdmB B e m' a' ∧
      (∀ p, pubReadTop m a p → m' p = m p) ∧ ∃ fuel out trace, Ssz.RISCV64.runCall e.base e.cpu 0 fuel = some (out, trace)
  · obtain ⟨e₁, m₁, a₁, ⟨r₁, rfl⟩, hb₁, hs₁, ent₁, adm₁, ag₁, fuel₁, out₁, tr₁, run₁⟩ := ex
    refine ⟨Machine.accesses tr₁, tr₁.length, Machine.calls e₁.base tr₁, ?_⟩
    intro e m' a' ⟨r, hr⟩ hb hs ent adm ag fuel out trace run
    subst hr
    have gd : ∀ (e : Env) (m' : Bytes) (r : Nat), entry m' (a.setRoom r) → AdmB B e m' (a.setRoom r) →
        (∀ p, pubReadTop m a p → m' p = m p) → Good ⟨B, m', a.setRoom r, e⟩ := by
      intro e m' r ent adm ag
      have rk : rank m' (a.setRoom r) = rank m a := rank_same (a := a) he ag
      refine ⟨ent, adm, ?_, ?_, ?_, ?_⟩
      · show frameBytes * rank m' (a.setRoom r) ≤ B
        rw [rk, hB]
      · show B ≤ bound
        rw [hB]; exact rank_fits he
      · show B ≤ frameBytes * rank m' (a.setRoom r)
        rw [rk, hB]
      · show DecBelowExact (rank m' (a.setRoom r))
        rw [rk]; exact fun B' mc ca _ ent h1 h2 => decAllExact B' mc ca ent h1 h2
    have rk₁ : rank m₁ (a.setRoom r₁) = rank m a := rank_same (a := a) he ag₁
    have gp : GoodPair ⟨B, m₁, a.setRoom r₁, e₁⟩ ⟨B, m', a.setRoom r, e⟩ :=
      ⟨gd e₁ m₁ r₁ ent₁ adm₁ ag₁, gd e m' r ent adm ag,
        ⟨rfl, rfl, hb.trans hb₁.symm, hs.trans hs₁.symm, fun p hp =>
          (ag p ((pubRead_same he ag₁ p).mp hp)).trans (ag₁ p ((pubRead_same he ag₁ p).mp hp)).symm⟩,
        by
          show DecTraceBelow (rank m₁ (a.setRoom r₁))
          rw [rk₁]; exact ih⟩
    obtain ⟨A, n₁, n₂, cs₁, cs₂, o₁, o₂, hc₁, hc₂, d₁, d₂⟩ := finish_pair hBody gp
    obtain ⟨hn, hcs⟩ := done_same d₁ d₂ hc₁ hc₂
    obtain ⟨t1, t2, t3⟩ := done_trace d₁ run₁
    have hbase : e.base = e₁.base := hb.trans hb₁.symm
    rw [hbase] at run
    obtain ⟨u1, u2, u3⟩ := done_trace d₂ run
    refine ⟨by rw [u1, t1], by rw [u2, t2, hn], ?_⟩
    rw [hbase, u3, t3, hcs]
  · exact ⟨[], 0, [], fun e m' a' hr hb hs ent adm ag fuel out trace run =>
      absurd ⟨e, m', a', hr, hb, hs, ent, adm, ag, fuel, out, trace, run⟩ ex⟩

theorem decTraceStep_of_pairs (hBody : ∀ C₁ C₂, GoodPair C₁ C₂ → BodyPair C₁ C₂) : DecTraceStep := by
  intro B m a he hB ih base sp
  obtain ⟨A, n, cs, h⟩ := decTraceTop_step_of_pairs hBody B m a he hB ih base sp
  exact ⟨A, n, cs, fun e m' a' ha hb hs ent adm agr =>
    h e m' a' ha hb hs ent adm (fun p hp => agr p (pubReadTop_of_pubRead hp))⟩

/-- A larger stack bound keeps the trace. -/
theorem decTraceAtOn_mono {reads : Bytes → Args → Crypto.Baseline.Address → Prop}
    {B B' : Nat} {m : Bytes} {a : Args} (hle : B ≤ B')
    (h : DecTraceAtOn reads B m a) : DecTraceAtOn reads B' m a := by
  intro base sp
  obtain ⟨A, n, cs, H⟩ := h base sp
  refine ⟨A, n, cs, fun e m' a' hr hb hs ent adm ag fuel out trace run => ?_⟩
  have adm0 : AdmB B' e m' a' := adm
  have adm' : AdmB B e m' a' :=
    { adm0 with
      stackRAM := ⟨by have := adm0.stackRAM.1; omega, adm0.stackRAM.2⟩
      stackApart := fun p hp => adm0.stackApart p (stack_mono hle hp)
      stackPerm := fun p hp => adm0.stackPerm p (stack_mono hle hp) }
  exact H e m' a' hr hb hs ent adm' ag fuel out trace run

theorem decTraceMono : DecTraceMono :=
  fun _ _ _ _ hle _ => decTraceAtOn_mono hle

/-- **The public trace from the six path groups for two calls.** -/
theorem publicTrace_of_groups (hA : GroupAT) (hB : GroupBT) (hC : GroupCT) (hD : GroupDT) (hE : GroupET)
    (hF : GroupFT) : spec.PublicTrace machine :=
  publicTrace_of_traceAll
    (decTraceAll_of_steps (decTraceStep_of_pairs (bodyPair_of_groups hA hB hC hD hE hF)) decTraceMono)

end Ssz.RISCV64.ssz_decode_value.Pub
