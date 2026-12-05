import SszProofs.X86_64.ssz_decode_value.DecodePubBitListHead
import SszProofs.X86_64.ssz_decode_value.PathA4

/-! A native refusal is always a measurement invocation. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)

private theorem refusal_measured {e : Env} {m : Bytes} {a : Args} {c : Nat} (h : Setup e m a)
    (bad : walk m a = .error c) : ctxWrite m a.ctx = 0 := by
  rcases h.write_cases with no | yes
  · exact no
  · have wr := (writes_iff _ _).mpr yes
    rw [pa_meas_of_err h.entry bad] at wr
    cases wr

theorem paired_refusal_any {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    {s₁ s₂ : DState} {j c : Nat} {v d : Val}
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂)
    (cur₁ : CurAt e₁ m₁ a u₁ s₁) (cur₂ : CurAt e₂ m₂ a u₂ s₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link j) (pc₂ : u₂.rip = pcOf dv e₂.link j)
    (bad₁ : walk m₁ a = .error c) (fit : c < 2 ^ 64)
    (mov : listed dv j [⟨.mov .d (.reg .rax) (.imm v), 5⟩] = true)
    (jump : listed dv (j + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (value : v &&& Size.d.mask &&& Size.d.mask = nv c)
    (target : nv (dv.offset + (j + 5)) + nv 2 + d = nv (dv.offset + 2131)) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have bad₂ : walk m₂ a = .error c := by
    rw [walk_eq] at bad₁ ⊢
    exact ((walk_same A h₁.entry).1 _).mpr bad₁
  exact paired_refusal_stub h₁ h₂ E A C₁ C₂ cur₁ cur₂ (refusal_measured h₁ bad₁) (refusal_measured h₂ bad₂)
    pc₁ pc₂ bad₁ fit mov jump value target

end Ssz.X86_64.ssz_decode_value.DecodePub
