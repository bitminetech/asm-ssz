import SszProofs.X86_64.ssz_decode_value.DecodePubRecursive

/-! Public agreement at a recursive measurement call, including the freshly written child
slot and cursor. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.DeSer (decodePublicBytes bmachine DecodeMeasureTrace)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite (within_mono)
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs child_nums top_callOk)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)

private theorem range_agree {m₁ m₂ : Bytes} {x n : Nat} (same : SameBytes m₁ m₂ x n)
    (p : Address) (hp : Within x n p) : m₂ p = m₁ p := by
  unfold Within at hp
  have eq : addr (x + (p.toNat - x)) = p := by
    rw [show x + (p.toNat - x) = p.toNat by omega]
    simp [addr]
  simpa only [eq] using same (p.toNat - x) (by omega)

private theorem word_bytes {M₁ M₂ : Mem} {x : Nat}
    (fit : x + 8 ≤ 2 ^ 64) (eq : u64At M₁.read x = u64At M₂.read x) {p : Address} (hp : Within x 8 p) :
    M₁.read p = M₂.read p := by
  have read : M₁.readSize .q (nv x) = M₂.readSize .q (nv x) := by
    rw [u64_read M₁.read M₁ (fun _ => rfl) x, u64_read M₂.read M₂ (fun _ => rfl) x, eq]
  unfold Within at hp
  have addr : p = nv x + BitVec.ofNat 64 (p.toNat - x) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  rw [addr]
  exact read_of_load read _ (by omega)

theorem child_args_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (he : entry m₁ a) (j : Nat) :
    childArgs m₂ a j (rE e₂ - 168) 0 = childArgs m₁ a j (rE e₁ - 168) 0 := by
  have d := descSame_of_agree he.1.1 A.descriptor
  unfold childArgs D
  rw [nodeAddr_same d]
  have r : rE e₂ = rE e₁ := by unfold rE; rw [E.rsp]
  rw [r]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem child_inputs_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {J j : Nat}
    {t : SlotRef} {sc : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (c₁ : CallAt e₁ m₁ a u₁ J j t sc s₁) (c₂ : CallAt e₂ m₂ a u₂ J j t sc s₂)
    (posEq : s₂.pos = s₁.pos) (nextEq : t.form = formPlace → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) :
    ∀ p, decodePublicBytes (mcall e₁ u₁ J).read (childArgs m₁ a j (rE e₁ - 168) 0) p →
      (mcall e₁ u₁ J).read p = (mcall e₂ u₂ J).read p := by
  let M₁ := mcall e₁ u₁ J
  let M₂ := mcall e₂ u₂ J
  let sl := rE e₁ - 168
  let ca := childArgs m₁ a j sl 0
  have rb : rE e₂ = rE e₁ := by unfold rE; rw [E.rsp]
  have b₁ : 184 ≤ e₁.bound := by
    have := rank_two h₁.entry c₁.top
    rw [h₁.bound, boundW_eq]
    omega
  have b₂ : 184 ≤ e₂.bound := by rw [← E.bound]; exact b₁
  have S₁ : ChildSetup m₁ M₁.read a sl (wrapSlot t) sc (wrapState s₁) :=
    h₁.child_setup_mod b₁ c₁ h₁.regionOffStack
  have S₂ : ChildSetup m₂ M₂.read a sl (wrapSlot t) sc (wrapState s₂) := by
    simpa only [rb] using h₂.child_setup_mod b₂ c₂ h₂.regionOffStack
  have ⟨d₁, _, sl₁, _, p₁, _, end₁, _⟩ := child_nums (j := j) (room := 0) h₁.entry.1 S₁
  have dMain := descSame_of_agree h₁.entry.1.1 A.descriptor
  have ds₁ : (descriptorAt M₁.read a.desc).size = (descriptorAt m₁ a.desc).size := d₁.size
  have ds₂ : (descriptorAt m₂ a.desc).size = (descriptorAt m₁ a.desc).size := dMain.size
  have fitSlot : sl + 32 ≤ 2 ^ 64 := S₁.slFits
  have fitCursor := h₁.cursor_fits
  have slot := S₁.slot.trans S₂.slot.symm
  have w₀ := congrArg SlotRef.p slot
  change u64At M₁.read sl = u64At M₂.read sl at w₀
  have w₈ := congrArg SlotRef.b slot
  change u64At M₁.read (sl + 8) = u64At M₂.read (sl + 8) at w₈
  have w₁₆ := congrArg SlotRef.form slot
  change u64At M₁.read (sl + 16) = u64At M₂.read (sl + 16) at w₁₆
  have w₂₄ : u64At M₁.read (sl + 24) = u64At M₂.read (sl + 24) := S₁.slotSc.trans S₂.slotSc.symm
  intro p hp
  change decodePublicBytes M₁.read ca p at hp
  rcases hp with desc | ctx | slotBytes | posBytes | ⟨place, nextBytes⟩ | payload
  · change Within a.desc (descriptorAt M₁.read a.desc).size p at desc
    rw [ds₁] at desc
    have target : descriptorBytes m₂ a.desc p := by
      change Within a.desc (descriptorAt m₂ a.desc).size p
      rwa [ds₂]
    change M₁.read p = M₂.read p
    rw [S₁.shared p (Or.inl desc), S₂.shared p (Or.inl target)]
    exact (A.descriptor p desc).symm
  · change Within a.ctx 32 p at ctx
    have target : Within a.ctx 64 p := within_mono (by omega) (by omega) ctx
    change M₁.read p = M₂.read p
    rw [S₁.shared p (Or.inr (Or.inl target)), S₂.shared p (Or.inr (Or.inl target))]
    exact (range_agree A.context p ctx).symm
  · change Within sl 32 p at slotBytes
    unfold Within at slotBytes
    by_cases a₈ : p.toNat < sl + 8
    · exact word_bytes (by omega) w₀ (by unfold Within; omega)
    · by_cases a₁₆ : p.toNat < sl + 16
      · exact word_bytes (by omega) w₈ (by unfold Within; omega)
      · by_cases a₂₄ : p.toNat < sl + 24
        · exact word_bytes (by omega) w₁₆ (by unfold Within; omega)
        · exact word_bytes (by omega) w₂₄ (by unfold Within; omega)
  · have wp : u64At M₁.read a.cursor = u64At M₂.read a.cursor := by
      rw [S₁.cpos.2, S₂.cpos.2]
      exact posEq.symm
    exact word_bytes (by omega) wp posBytes
  · have placed : t.form = formPlace := by rw [sl₁] at place; exact place
    have wn : u64At M₁.read (a.cursor + 8) = u64At M₂.read (a.cursor + 8) := by
      rw [S₁.cnext.2, S₂.cnext.2]
      exact (nextEq placed).symm
    exact word_bytes (by omega) wn nextBytes
  · change Within (pos M₁.read ca) (endAddr M₁.read ca - pos M₁.read ca) p at payload
    rw [p₁, end₁] at payload
    have left := (top_callOk h₁.entry c₁.top).1.1.2.1
    have pe : pos m₁ a ≤ endAddr m₁ a := h₁.entry.2.2.2.2.2.2.1
    have rootBytes : Within (pos m₁ a) (endAddr m₁ a - pos m₁ a) p := by
      unfold Within at payload ⊢
      change s₁.pos ≤ p.toNat ∧ p.toNat < s₁.pos + (endAddr m₁ a - s₁.pos) at payload
      omega
    have rootBytes₂ : Within (pos m₂ a) (endAddr m₂ a - pos m₂ a) p := by rwa [A.cursorPos, A.endAddr]
    change M₁.read p = M₂.read p
    rw [S₁.enc p rootBytes, S₂.enc p rootBytes₂]
    exact (range_agree A.payload p rootBytes).symm

/-- Induction hypothesis for the two-run trace, at smaller reference call ranks. -/
def TraceIH (m : Bytes) (a : Args) : Prop :=
  ∀ mc ca, rank mc ca < rank m a → TraceAt mc ca

/-- The full bounded trace follows from the recursive cases at one rank, using the already
checked trace at every smaller call. -/
theorem measure_trace_of_inductive_cases
    (step : ∀ m a, TraceIH m a → RecursiveCasesAt m a) : DecodeMeasureTrace := by
  have all : ∀ k (m : Bytes) (a : Args), rank m a = k → TraceAt m a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m a eq
      apply measure_trace_at_of_recursive_cases
      apply step
      intro mc ca less
      rw [eq] at less
      exact ih _ less mc ca rfl
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂
  exact all _ m₁ a rfl e₁ e₂ m₂ f₁ f₂ r₁ r₂

private theorem callee_mode {e : Env} {m : Bytes} {a : Args} {u : Cpu} {J j : Nat}
    {t : SlotRef} {sc : Nat} {st : DState} (h : Setup e m a) (C : CallAt e m a u J j t sc st)
    (fits : 184 ≤ e.bound) (mode : ctxWrite m a.ctx = 0) :
    ctxWrite (mcall e u J).read a.ctx = 0 := by
  have S := h.child_setup_mod fits C h.regionOffStack
  have bytes := sameBytes_of_agree (S.shared.mono (fun p hp => Or.inr (Or.inl hp))) h.entry.1.2.2.1
  exact (ctx_fields_frame bytes).2.2.1.trans mode

private theorem measure_adm {e : Env} {m : Bytes} {a : Args} (h : machineW.admissible e m a)
    (mode : ctxWrite m a.ctx = 0) : bmachine.admissible e m a := by
  have noWrites : writes m a = false := by simp [writes, mode]
  refine ⟨admissible_sub ?_ ?_ h.1, h.2⟩
  · intro p rd
    exact Or.inl (Or.inl rd)
  · intro p hp
    rcases hp with cur | ⟨yes, _⟩
    · exact Or.inl cur
    · rw [noWrites] at yes
      cases yes

set_option maxHeartbeats 2500000 in
theorem self_call_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ f₁ f₂ : Cpu} {J j : Nat}
    {t : SlotRef} {sc : Nat} {s₁ s₂ : DState} {tr₁ tr₂ : List (Val × Instr)}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih : TraceIH m₁ a) (site : CallSite J) (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0)
    (c₁ : CallAt e₁ m₁ a u₁ J j t sc s₁) (c₂ : CallAt e₂ m₂ a u₂ J j t sc s₂)
    (posEq : s₂.pos = s₁.pos) (nextEq : t.form = formPlace → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (O₁ : ObservedSelfCall e₁ m₁ a u₁ f₁ J j tr₁) (O₂ : ObservedSelfCall e₂ m₂ a u₂ f₂ J j tr₂) :
    SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) ∧
      tr₁.length = tr₂.length := by
  have mode₁ : writes m₁ a = false := by simp [writes, w₁]
  have mode₂ : writes m₂ a = false := by simp [writes, w₂]
  obtain ⟨room₁, trace₁, rfl, ent₁, less, adm₁, roomEq₁, stack₁, ex₁⟩ := O₁
  obtain ⟨room₂, trace₂, rfl, ent₂, _, adm₂, roomEq₂, stack₂, ex₂⟩ := O₂
  have z₁ := roomEq₁ mode₁
  have z₂ := roomEq₂ mode₂
  subst room₁ room₂
  let mc₁ := (mcall e₁ u₁ J).read
  let mc₂ := (mcall e₂ u₂ J).read
  let ca := childArgs m₁ a j (rE e₁ - 168) 0
  let B₁ := boundW mc₁ ca
  let B₂ := boundW mc₂ ca
  have argsEq := child_args_agree E A h₁.entry j
  rw [argsEq] at ent₂ adm₂ stack₂ ex₂
  have agrees := child_inputs_agree h₁ h₂ E A c₁ c₂ posEq nextEq
  have A' : InputsAgree mc₁ mc₂ ca := inputs_agree ent₁ agrees
  have rankEq : B₁ = B₂ := by
    unfold B₁ B₂
    rw [boundW_eq, boundW_eq, A'.rank ent₁]
  have rb : rE e₂ = rE e₁ := by unfold rE; rw [E.rsp]
  have b₁ : 184 ≤ e₁.bound := by
    have := rank_two h₁.entry c₁.top
    rw [h₁.bound, boundW_eq]
    omega
  have b₂ : 184 ≤ e₂.bound := by rw [← E.bound]; exact b₁
  have modeC₁ : ctxWrite mc₁ ca.ctx = 0 := callee_mode (a := a) h₁ c₁ b₁ w₁
  have modeC₂ : ctxWrite mc₂ ca.ctx = 0 := callee_mode (a := a) h₂ c₂ b₂ w₂
  have nsp₁ : (cenv e₁ u₁ J B₁).cpu.regs.get .rsp = nv (rE e₁ - 176) := by
    change (X86.step (callI J) u₁).regs.get .rsp = _
    rw [h₁.call_step_eq site c₁.core.fr.live c₁.rip c₁.core.fr.rsp b₁]
    simp
  have nsp₂ : (cenv e₂ u₂ J B₂).cpu.regs.get .rsp = nv (rE e₂ - 176) := by
    change (X86.step (callI J) u₂).regs.get .rsp = _
    rw [h₂.call_step_eq site c₂.core.fr.live c₂.rip c₂.core.fr.rsp b₂]
    simp
  have E' : SameEnv (cenv e₁ u₁ J B₁) (cenv e₂ u₂ J B₂) :=
    ⟨E.link, by rw [nsp₁, nsp₂, rb], rankEq⟩
  have D := ih mc₁ ca less _ _ mc₂ f₁ f₂ _ _ ent₁ ent₂ (measure_adm adm₁ modeC₁) (measure_adm adm₂ modeC₂)
    modeC₁ modeC₂ E' agrees ex₁ ex₂
  have effect := call_same_run (s₁ := u₁) (s₂ := u₂) (i₁ := callI J) (i₂ := callI J) D E' E rfl rfl stack₁ stack₂
    (by simp only [callI, accessOf_call, c₁.core.fr.rsp, c₂.core.fr.rsp]; unfold SP; rw [E.rsp])
    (by simp only [callI, callName]; rw [c₁.rip, c₂.rip, E.link])
  exact ⟨effect.1, congrArg Nat.succ effect.2⟩

private theorem observed_result {SB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}
    {u f : Cpu} {J j : Nat} {trace : List (Val × Instr)}
    (ih : IH SB m a) (mode : writes m a = false) (O : ObservedSelfCall e m a u f J j trace) :
    resultW (mcall e u J).read (childArgs m a j (rE e - 168) 0) (f.regs.get .rax).toNat f.mem.read := by
  obtain ⟨room, t, _, he, less, adm, zero, _, ex⟩ := O
  have noRoom := zero mode
  subst room
  exact ((ih _ _ less he _ adm).2 f _ ex).1.result

/-- The actual paired child results agree in status, and on acceptance in both machine
cursor words. -/
theorem self_call_results_same {SB : Bytes → Args → Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    {u₁ u₂ f₁ f₂ : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {s₁ s₂ : DState} {tr₁ tr₂ : List (Val × Instr)}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH SB m₁ a) (ih₂ : IH SB m₂ a) (w₁ : writes m₁ a = false) (w₂ : writes m₂ a = false)
    (c₁ : CallAt e₁ m₁ a u₁ J j t sc s₁) (c₂ : CallAt e₂ m₂ a u₂ J j t sc s₂)
    (posEq : s₂.pos = s₁.pos) (nextEq : t.form = formPlace → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (O₁ : ObservedSelfCall e₁ m₁ a u₁ f₁ J j tr₁) (O₂ : ObservedSelfCall e₂ m₂ a u₂ f₂ J j tr₂) :
    f₁.regs.get .rax = f₂.regs.get .rax ∧ (f₁.regs.get .rax = 0 →
      u64At f₁.mem.read a.cursor = u64At f₂.mem.read a.cursor ∧
      u64At f₁.mem.read (a.cursor + 8) = u64At f₂.mem.read (a.cursor + 8)) := by
  let mc₁ := (mcall e₁ u₁ J).read
  let mc₂ := (mcall e₂ u₂ J).read
  let ca := childArgs m₁ a j (rE e₁ - 168) 0
  have result₁ := observed_result ih₁ w₁ O₁
  have result₂ := observed_result ih₂ w₂ O₂
  have argsEq := child_args_agree E A h₁.entry j
  rw [argsEq] at result₂
  have ent₁ : entry mc₁ ca := by
    obtain ⟨room, _, _, he, _, _, z, _, _⟩ := O₁
    have noRoom := z w₁
    subst room
    exact he
  have agree := child_inputs_agree h₁ h₂ E A c₁ c₂ posEq nextEq
  have W := walk_same (inputs_agree ent₁ agree) ent₁
  have walkRel : SameRun (walk mc₁ ca) (walk mc₂ ca) := by
    rw [walk_eq, walk_eq]
    exact W
  unfold resultW at result₁ result₂
  cases h₁' : walk mc₁ ca with
  | error code =>
    have h₂' := (walkRel.1 code).mpr h₁'
    rw [h₁'] at result₁
    rw [h₂'] at result₂
    have nonzero : code ≠ 0 := by
      rw [walk_eq] at h₁'
      exact Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ h₁'
    refine ⟨BitVec.eq_of_toNat_eq (result₁.trans result₂.symm), fun zero => ?_⟩
    rw [zero] at result₁
    exact absurd result₁.symm nonzero
  | ok st =>
    obtain ⟨st₂, h₂', hp, hn⟩ := walkRel.2 st h₁'
    rw [h₁'] at result₁
    rw [h₂'] at result₂
    exact ⟨BitVec.eq_of_toNat_eq (result₁.1.trans result₂.1.symm), fun _ =>
      ⟨result₁.2.1.trans (hp.symm.trans result₂.2.1.symm), result₁.2.2.1.trans (hn.symm.trans result₂.2.2.1.symm)⟩⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
