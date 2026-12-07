import SszProofs.X86_64.ssz_encode_value.PubTwoBasic

/-! `TwoElemExit`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem exit_pre {ee c A : Nat} {u : Cpu} (L : LoopE e m a u ee c A c) :
    PathOk e m a [(727, i727)] u ∧ (runPath [(727, i727)] u).rip = pcAt e.link 733 ∧
      Cc.e.eval (runPath [(727, i727)] u).flags = true ∧ (runPath [(727, i727)] u).mem = u.mem ∧
      Base e m a (runPath [(727, i727)] u) := by
  have hb := L.base
  have dsp := h.depth_sub 136 (by decide)
  have pA : PathOk e m a [(727, i727)] u := by
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step]
    exact h.safe_frame false 40 8 (by decide)
  set ua := runPath [(727, i727)] u with hua
  have cnt := h.local_read u.mem 40 (by decide)
  rw [L.cnt, Nat.sub_self] at cnt
  have fa : ua.rip = pcAt e.link 733 ∧ Cc.e.eval ua.flags = true ∧ ua.mem = u.mem ∧
      ua.regs = u.regs ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, L.rip, hb.rsp, SP, cnt, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step,
        ssz_get_generalized_index.e_sub, df_sub, hb.df]
  exact ⟨pA, fa.1, fa.2.1, fa.2.2.1, ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [fa.2.2.2.1]; exact hb.rsp,
    by rw [fa.2.2.2.1]; exact hb.rbx, by rw [fa.2.2.2.1]; exact hb.r12, by rw [fa.2.2.2.1]; exact hb.r13,
    by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩⟩

end Setup

theorem two_elem_exit : TwoElemExit := by
  intro e₁ e₂ m₁ m₂ a P ee c A u₁ u₂ L₁ L₂
  obtain ⟨A₁, p₁, f₁, m₁', b₁⟩ := P.h₁.exit_pre L₁
  obtain ⟨A₂, p₂, f₂, m₂', b₂⟩ := P.h₂.exit_pre L₂
  have hR : R e₂ = R e₁ := by unfold R; rw [P.E.rsp]
  have pa : PathAcc [(727, i727)] u₁ u₂ := by
    ev_path [PathAcc, L₁.base.live, L₂.base.live, L₁.rip, L₂.rip, L₁.base.rsp, L₂.base.rsp, hR, SP,
      Ssz.X86_64.ssz_get_generalized_index.cmpMI_step]
  have X := path_two P.E _ u₁ u₂ (by decide +kernel) A₁ A₂ pa
  have J := two_jcc P.E 733 .e 0xcc 6 l_e733 943 (by decide) (by rw [ev_offset]; decide) p₁ p₂ b₁.live b₂.live
    (P.h₁.text_of b₁.mem) (P.h₂.text_of b₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  simp only [f₁, f₂, if_true] at J
  exact ⟨_, _, X.append J, ⟨b₁.rip _, rfl, by show Out m₁ a (runPath [(727, i727)] u₁).mem _; rw [m₁']; exact L₁.out⟩,
    ⟨b₂.rip _, rfl, by show Out m₂ a (runPath [(727, i727)] u₂).mem _; rw [m₂']; exact L₂.out⟩⟩

end Ssz.X86_64.ssz_encode_value
