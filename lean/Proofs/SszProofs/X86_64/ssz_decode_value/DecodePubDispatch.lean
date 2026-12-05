import SszProofs.X86_64.ssz_decode_value.DecodePubRead
import SszProofs.X86_64.ssz_decode_value.PathA3

/-! The first decoder dispatch tests the public slot form. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (piece_trace_eq)
open Ssz.X86_64.ssz_subtree_root (sameObs_block)

private theorem form_dispatch {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (A : At74 e m a u) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.mem = u.mem ∧ v.regs = u.regs ∧
      v.rip = pcOf dv e.link (if (slotRef m a).form = formPlace then 113 else 79) ∧
      t.map Prod.snd = [i74, i77] := by
  have test := ssz_get_generalized_index.testRR_step u A.core.fr.live .rax 3
  have noAccess : accessOf i74 u = [] := accessOf_binRegReg u 3 .test .q .rax .rax
  have compared := one_run dv member e.link 74 i74 i74_l u A.rip A.core.fr.live A.core.fr.text
  have nextPC : (X86.step i74 u).rip = pcOf dv e.link 77 := by
    rw [test]
    show u.rip + BitVec.ofNat 64 3 = _
    rw [A.rip, pcOf_next]
  have nextLive : (X86.step i74 u).ms = none := by rw [test]; exact A.core.fr.live
  have nextText : TextLoaded e.link (X86.step i74 u).mem := by rw [test]; exact A.core.fr.text
  have ran := compared.append (one_run dv member e.link 77 i77 i77_l (X86.step i74 u) nextPC nextLive nextText)
  by_cases place : (slotRef m a).form = formPlace
  · obtain ⟨t, v, p, c, mem, regs, pc⟩ :=
      h.pa_cj_taken A.core i74_l A.rip rfl rfl noAccess test i77_l 113 (by decide)
        (by rw [offset_eq]; rfl) (by rw [A.form, pa_e_test (form_lt m a), place]; decide)
    obtain rfl := piece_trace_eq p ran rfl
    exact ⟨_, _, p, c, mem, regs, by simpa only [if_pos place] using pc, rfl⟩
  · obtain ⟨t, v, p, c, mem, regs, pc⟩ :=
      h.pa_cj_fall A.core i74_l A.rip rfl rfl noAccess test i77_l
        (by rw [A.form, pa_e_test (form_lt m a)]; exact decide_eq_false place)
    obtain rfl := piece_trace_eq p ran rfl
    exact ⟨_, _, p, c, mem, regs, by simpa only [if_neg place] using pc, rfl⟩

theorem form_dispatch_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (a₁ : At74 e₁ m₁ a u₁) (a₂ : At74 e₂ m₂ a u₂) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 2 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 2 ∧
      Core e₁ m₁ a v₁ ∧ Core e₂ m₂ a v₂ ∧ v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧
      v₁.regs = u₁.regs ∧ v₂.regs = u₂.regs ∧
      v₁.rip = pcOf dv e₁.link (if (slotRef m₁ a).form = formPlace then 113 else 79) ∧
      v₂.rip = pcOf dv e₂.link (if (slotRef m₁ a).form = formPlace then 113 else 79) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, p₁, c₁, m₁', r₁, pc₁, tr₁⟩ := form_dispatch h₁ a₁
  obtain ⟨t₂, v₂, p₂, c₂, m₂', r₂, pc₂, tr₂⟩ := form_dispatch h₂ a₂
  rw [A.slot] at pc₂
  refine ⟨_, _, _, _, p₁, p₂, c₁, c₂, m₁', m₂', r₁, r₂, pc₁, pc₂,
    sameObs_block (s₁ := u₁) (s₂ := u₂) E tr₁ tr₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]

end Ssz.X86_64.ssz_decode_value.DecodePub
