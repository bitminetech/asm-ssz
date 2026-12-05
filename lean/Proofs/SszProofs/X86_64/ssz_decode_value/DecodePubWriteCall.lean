import SszProofs.X86_64.ssz_decode_value.DecodePubCallPair
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteRoom

/-! Recursive writer executions compare at a single admissible ghost room. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (decodePublicBytes)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-- Writer trace at one reference entry. -/
def WriteTraceAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Cpu) (r₁ r₂ : Ssz.Contract.Run),
    entry m₁ a → entry m₂ a → machineW.admissible e₁ m₁ a → machineW.admissible e₂ m₂ a →
    writes m₁ a = true → writes m₂ a = true → SameEnv e₁ e₂ →
    (∀ p, decodePublicBytes m₁ a p → m₁ p = m₂ p) → Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ → SameRun r₁ r₂

def WriteTraceIH (m : Bytes) (a : Args) : Prop :=
  ∀ mc ca, rank mc ca < rank m a → WriteTraceAt mc ca

private theorem InputsAgree.withRoom {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a) (room : Nat) :
    InputsAgree m₁ m₂ (roomArg a room) :=
  ⟨A.descriptor, A.context, A.slotBytes, A.cursorPos, A.cursorNext, A.payload⟩

private theorem InputsAgree.reverse {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (he : entry m₁ a) : InputsAgree m₂ m₁ a := by
  have ds := descSame_of_agree he.1.1 A.descriptor
  refine ⟨?_, (fun k hk => (A.context k hk).symm), (fun k hk => (A.slotBytes k hk).symm), A.cursorPos.symm,
    (fun place => (A.cursorNext (by rwa [A.slot] at place)).symm), ?_⟩
  · intro p hp
    apply Eq.symm
    apply A.descriptor p
    change Within a.desc (descriptorAt m₂ a.desc).size p at hp
    rwa [ds.size] at hp
  · rw [A.cursorPos, A.endAddr]
    exact fun k hk => (A.payload k hk).symm

/-- Description of both actual calls, with their traces and public cursor results. -/
theorem self_call_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ f₁ f₂ : Cpu} {J j : Nat}
    {t : SlotRef} {sc : Nat} {s₁ s₂ : DState} {tr₁ tr₂ : List (Val × Instr)}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (pub : WriteTraceIH m₁ a) (site : CallSite J)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (C₁ : CallAt e₁ m₁ a u₁ J j t sc s₁) (C₂ : CallAt e₂ m₂ a u₂ J j t sc s₂)
    (posEq : s₂.pos = s₁.pos) (nextEq : t.form = formPlace → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (O₁ : ObservedSelfCall e₁ m₁ a u₁ f₁ J j tr₁) (O₂ : ObservedSelfCall e₂ m₂ a u₂ f₂ J j tr₂) :
    SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) ∧ tr₁.length = tr₂.length ∧
      f₁.regs.get .rax = 0 ∧ f₂.regs.get .rax = 0 ∧
      u64At f₁.mem.read a.cursor = u64At f₂.mem.read a.cursor ∧
      u64At f₁.mem.read (a.cursor + 8) = u64At f₂.mem.read (a.cursor + 8) := by
  obtain ⟨room₁, trace₁, rfl, ent₁, less₁, adm₁, _, stack₁, ex₁⟩ := O₁
  obtain ⟨room₂, trace₂, rfl, ent₂, less₂, adm₂, _, stack₂, ex₂⟩ := O₂
  let mc₁ := (mcall e₁ u₁ J).read
  let mc₂ := (mcall e₂ u₂ J).read
  let ca := childArgs m₁ a j (rE e₁ - 168) 0
  have eq := child_args_agree E A h₁.entry j
  have eq₂ : childArgs m₂ a j (rE e₂ - 168) room₂ = roomArg ca room₂ := by
    change roomArg (childArgs m₂ a j (rE e₂ - 168) 0) room₂ = _
    rw [eq]
  rw [eq₂] at ent₂ less₂ adm₂ stack₂ ex₂
  change entry mc₁ (roomArg ca room₁) at ent₁
  change entry mc₂ (roomArg ca room₂) at ent₂
  have agrees := child_inputs_agree h₁ h₂ E A C₁ C₂ posEq nextEq
  have Aa : InputsAgree mc₁ mc₂ (roomArg ca room₁) := inputs_agree ent₁ agrees
  have A' : InputsAgree mc₁ mc₂ ca := ⟨Aa.descriptor, Aa.context, Aa.slotBytes, Aa.cursorPos, Aa.cursorNext, Aa.payload⟩
  have Ab := Aa.reverse ent₁
  have A'' : InputsAgree mc₂ mc₁ ca := ⟨Ab.descriptor, Ab.context, Ab.slotBytes, Ab.cursorPos, Ab.cursorNext, Ab.payload⟩
  have b₁ : 184 ≤ e₁.bound := by
    have := rank_two h₁.entry C₁.top
    rw [h₁.bound, boundW_eq]
    omega
  have b₂ : 184 ≤ e₂.bound := by rw [← E.bound]; exact b₁
  have cs₁ := h₁.child_setup_mod b₁ C₁ h₁.regionOffStack
  have cs₂ := h₂.child_setup_mod b₂ C₂ h₂.regionOffStack
  have m₁Write : writes mc₁ ca = true :=
    ((Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := 0) h₁.entry.1 cs₁).2.2.2.2.2.2.2).trans wr₁
  have m₂Write : writes mc₂ ca = true := by
    change writes mc₂ (childArgs m₂ a j (rE e₂ - 168) 0) = true
    exact ((Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := 0) h₂.entry.1 cs₂).2.2.2.2.2.2.2).trans wr₂
  let a' := roomArg ca (min room₁ room₂)
  have ent₁' : entry mc₁ a' := entry_min_left ent₁ ent₂ m₁Write m₂Write A'
  have ent₂' : entry mc₂ a' := by
    unfold a'
    rw [Nat.min_comm room₁ room₂]
    exact entry_min_left ent₂ ent₁ m₂Write m₁Write A''
  let B₁ := boundW mc₁ a'
  let B₂ := boundW mc₂ a'
  have adm₁' : machineW.admissible (cenv e₁ u₁ J B₁) mc₁ a' :=
    admissible_shrink (a := roomArg ca room₁) (room := min room₁ room₂) (Nat.min_le_left _ _) adm₁
  have adm₂' : machineW.admissible (cenv e₂ u₂ J B₂) mc₂ a' :=
    admissible_shrink (a := roomArg ca room₂) (room := min room₁ room₂) (Nat.min_le_right _ _) adm₂
  have sameB : B₁ = B₂ := by
    unfold B₁ B₂
    rw [boundW_eq, boundW_eq, (A'.withRoom _).rank ent₁']
  have rb : rE e₂ = rE e₁ := by unfold rE; rw [E.rsp]
  have nsp₁ : (cenv e₁ u₁ J B₁).cpu.regs.get .rsp = nv (rE e₁ - 176) := by
    change (X86.step (callI J) u₁).regs.get .rsp = _
    rw [h₁.call_step_eq site C₁.core.fr.live C₁.rip C₁.core.fr.rsp b₁]
    simp
  have nsp₂ : (cenv e₂ u₂ J B₂).cpu.regs.get .rsp = nv (rE e₂ - 176) := by
    change (X86.step (callI J) u₂).regs.get .rsp = _
    rw [h₂.call_step_eq site C₂.core.fr.live C₂.rip C₂.core.fr.rsp b₂]
    simp
  have E' : SameEnv (cenv e₁ u₁ J B₁) (cenv e₂ u₂ J B₂) :=
    ⟨E.link, by rw [nsp₁, nsp₂, rb], sameB⟩
  have paired := pub mc₁ a' less₁ _ _ mc₂ f₁ f₂ _ _ ent₁' ent₂' adm₁' adm₂' m₁Write m₂Write E' agrees ex₁ ex₂
  have effect := call_same_run (s₁ := u₁) (s₂ := u₂) (i₁ := callI J) (i₂ := callI J) paired E' E rfl rfl stack₁ stack₂
    (by simp only [callI, accessOf_call, C₁.core.fr.rsp, C₂.core.fr.rsp]; unfold SP; rw [E.rsp])
    (by simp only [callI, callName]; rw [C₁.rip, C₂.rip, E.link])
  have res₁ : resultW mc₁ a' (f₁.regs.get .rax).toNat f₁.mem.read :=
    ((ih₁ mc₁ a' less₁ ent₁' _ adm₁').2 f₁ _ ex₁).1.result
  have res₂ : resultW mc₂ a' (f₂.regs.get .rax).toNat f₂.mem.read :=
    ((ih₂ mc₂ a' less₂ ent₂' _ adm₂').2 f₂ _ ex₂).1.result
  obtain ⟨r, accepted, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write mc₁ a' ent₁' m₁Write
  have matchWalk := (walk_same (A'.withRoom _) ent₁').2 r accepted
  obtain ⟨r₂, accepted₂, pEq, nEq⟩ := matchWalk
  unfold resultW at res₁ res₂
  rw [walk_eq, accepted] at res₁
  rw [walk_eq, accepted₂] at res₂
  exact ⟨effect.1, congrArg Nat.succ effect.2,
    BitVec.eq_of_toNat_eq res₁.1, BitVec.eq_of_toNat_eq res₂.1,
    res₁.2.1.trans (pEq.symm.trans res₂.2.1.symm), res₁.2.2.1.trans (nEq.symm.trans res₂.2.2.1.symm)⟩

theorem self_call_pair_write {m₁ : Bytes} {a : Args} (functional : specW.Equal .x86_64 stepBound machineW)
    (pub : WriteTraceIH m₁ a) (wr : writes m₁ a = true) : SelfCallPairAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ f₁ f₂ J j t sc s₁ s₂ tr₁ tr₂ h₁ h₂ E A site C₁ C₂ pos next O₁ O₂
  have wr₂ : writes m₂ a = true := by rw [writes_iff, A.write]; exact (writes_iff _ _).mp wr
  have run (m : Bytes) : IH stepBound m a := fun mc ca _ entry e adm => functional e mc ca entry adm
  obtain ⟨T, len, ax₁, ax₂, eq⟩ := self_call_write_same h₁ h₂ E A (run m₁) (run m₂) pub site wr wr₂ C₁ C₂ pos next O₁ O₂
  exact ⟨T, len, ax₁.trans ax₂.symm, fun _ => eq⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
