import SszProofs.X86_64.ssz_decode_value.DecodePubCall

/-! Shared interface for pairing actual self calls of the decoder. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec

/-- Paired observations and public results of one recursive call. -/
def SelfCallPairAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ f₁ f₂ : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat}
    {s₁ s₂ : DState} {tr₁ tr₂ : List (Val × Instr)},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a → CallSite J →
    CallAt e₁ m₁ a u₁ J j t sc s₁ → CallAt e₂ m₂ a u₂ J j t sc s₂ →
    s₂.pos = s₁.pos → (t.form = formPlace → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) →
    ObservedSelfCall e₁ m₁ a u₁ f₁ J j tr₁ → ObservedSelfCall e₂ m₂ a u₂ f₂ J j tr₂ →
    SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) ∧ tr₁.length = tr₂.length ∧
      f₁.regs.get .rax = f₂.regs.get .rax ∧ (f₁.regs.get .rax = 0 →
        u64At f₁.mem.read a.cursor = u64At f₂.mem.read a.cursor ∧
        u64At f₁.mem.read (a.cursor + 8) = u64At f₂.mem.read (a.cursor + 8))

theorem self_call_pair_measure {m₁ : Bytes} {a : Args} (functional : specW.Equal .x86_64 stepBound machineW)
    (pub : TraceIH m₁ a) (mode : ctxWrite m₁ a.ctx = 0) : SelfCallPairAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ f₁ f₂ J j t sc s₁ s₂ tr₁ tr₂ h₁ h₂ E A site C₁ C₂ pos next O₁ O₂
  have mode₂ : ctxWrite m₂ a.ctx = 0 := A.write.trans mode
  have w₁ : writes m₁ a = false := by simp [writes, mode]
  have w₂ : writes m₂ a = false := by simp [writes, mode₂]
  have run (m : Bytes) : IH stepBound m a := fun mc ca _ entry e adm => functional e mc ca entry adm
  obtain ⟨T, len⟩ := self_call_same h₁ h₂ E A pub site mode mode₂ C₁ C₂ pos next O₁ O₂
  obtain ⟨ax, eq⟩ := self_call_results_same h₁ h₂ E A (run m₁) (run m₂) w₁ w₂ C₁ C₂ pos next O₁ O₂
  exact ⟨T, len, ax, eq⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
