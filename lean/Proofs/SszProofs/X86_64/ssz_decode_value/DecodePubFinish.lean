import SszProofs.X86_64.ssz_decode_value.DecodePubDispatch

/-! In measurement mode the successful decoder tail skips the nested-value size store. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.DeSer (piece_trace_eq)
open Ssz.X86_64.ssz_level_root (nv Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub)

theorem zero_tail {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {s : Cpu}
    (live : s.ms = none) (text : TextLoaded e.link s.mem) (df : s.flags.df = false)
    (rsp : s.regs.get .rsp = SP e) (saved : Saved e s.mem) (pc : s.rip = pcOf dv e.link 2024) :
    ∃ t v, DPiece e m a s v t 2 ∧ Exit e v ∧ t.map Prod.snd = [i2024, i2026] := by
  obtain ⟨t, v, P, ex, _, _⟩ := h.tail1997 live text df rsp saved pc
  let s' := X86.step i2024 s
  have step : s' = _ := zeroEax_step s live 2
  have pc' : s'.rip = pcOf dv e.link 2026 := by
    rw [step]
    show s.rip + BitVec.ofNat 64 2 = _
    rw [pc, pcOf_next]
  have live' : s'.ms = none := by rw [step]; exact live
  have text' : TextLoaded e.link s'.mem := by rw [step]; exact text
  have R := (one_run dv member e.link 2024 i2024 i2024_l s pc live text).append
    (one_run dv member e.link 2026 i2026 i2026_l s' pc' live' text')
  obtain rfl := piece_trace_eq P R rfl
  exact ⟨_, _, P, ex, rfl⟩

def finishAccess (sp ctx : Val) (nested : Bool) : List DataAccess :=
  [⟨false, sp + 0x38, 8⟩] ++ if nested then [⟨false, ctx + 0x10, 8⟩] else []

def finishCode (nested : Bool) : List Instr :=
  [i1994, i2000] ++ (if nested then [i2002, i2007] else []) ++ [i2024, i2026]

set_option maxRecDepth 4000 in
theorem finish_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {s : DState}
    (C : Core e m a u) (pc : u.rip = pcOf dv e.link 1994) (cur : CurAt e m a u s)
    (mode : (slotRef m a).form = formNested → ctxWrite m a.ctx = 0) :
    let nested := decide ((slotRef m a).form = formNested)
    ∃ t v, DPiece e m a u v t (if nested then 6 else 4) ∧ Exit e v ∧
      t.map Prod.snd = finishCode nested ∧
      accessList (observe u (t.map Prod.snd)) = finishAccess (SP e) (nv a.ctx) nested := by
  let u₁ := X86.step i1994 u
  have st₁ : u₁ = _ := ssz_get_generalized_index.cmpMI_step u C.fr.live .rsp 0x38 1 6
  have p₁ := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 1994 i1994 i1994_l u pc
    C.fr.live C.fr.text rfl rfl (by
      rw [show accessOf i1994 u = _ from accessOf_cmpMI .rsp 0x38 1 6 u]
      intro acc ha j hj
      simp only [List.mem_singleton] at ha
      subst acc
      left
      rw [C.fr.rsp]
      exact h.stack_local 0x38 (by omega) j hj)
    (by rw [C.fr.rsp]; exact h.dsp)
  have live₁ : u₁.ms = none := by rw [st₁]; exact C.fr.live
  have pc₁ : u₁.rip = pcOf dv e.link 2000 := by
    rw [st₁]
    show u.rip + BitVec.ofNat 64 6 = _
    rw [pc, pcOf_next]
  have tx₁ : TextLoaded e.link u₁.mem := by rw [st₁]; exact C.fr.text
  have sp₁ : u₁.regs.get .rsp = SP e := by rw [st₁]; exact C.fr.rsp
  have s₁ : Saved e u₁.mem := by rw [st₁]; exact C.fr.saved
  have df₁ : u₁.flags.df = false := by rw [p₁.run.df]; exact C.fr.df
  have flag₁ : Cc.ne.eval u₁.flags = !decide (nv (slotRef m a).form = nv 1) := by
    rw [st₁]
    show Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x38)) 1 u.flags) = _
    rw [ne_sub, C.fr.rsp, C.slotForm]
    rfl
  have notail (v : Cpu) : accessList (observe v [i2024, i2026]) = [] := by
    simp [observe, accessList, accessOf_binRegReg, accessOf_jmp]
  by_cases form : (slotRef m a).form = formNested
  · have b₁ : Cc.ne.eval u₁.flags = false := by
      rw [flag₁, form]
      rfl
    have p₂ := jcc_fall_piece (m := m) (a := a) 2000 .ne 0x16#64 2 i2000_l u₁ pc₁ live₁ tx₁ b₁
      (by rw [sp₁]; exact h.dsp)
    let u₂ : Cpu := {u₁ with rip := pcOf dv e.link 2002}
    have step₂ : X86.step i2000 u₁ = u₂ := by
      exact Run.final p₂.run
    have rbx₂ : u₂.regs.get .rbx = nv a.ctx := by
      show u₁.regs.get .rbx = _
      rw [st₁]
      exact C.rbx
    have read₂ : u₂.mem.readSize .q (u₂.regs.get .rbx + 0x10) = nv 0 := by
      rw [rbx₂]
      change u₁.mem.readSize .q (nv a.ctx + 0x10) = _
      rw [st₁]
      have word := h.ctx_write_word cur
      rw [mode form] at word
      exact word
    have p₃ := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2002 i2002 i2002_l u₂ rfl
      live₁ tx₁ rfl rfl (by
        rw [show accessOf i2002 u₂ = _ from accessOf_cmpMI .rbx 0x10 0 5 u₂]
        intro acc ha j hj
        simp only [List.mem_singleton] at ha
        subst acc
        rw [rbx₂]
        have allowed := h.pa_ctx_allowed 0x10 (by decide) j hj
        change Allowed m a false (BitVec.ofNat 64 (a.ctx + 16) + BitVec.ofNat 64 j) at allowed
        rw [BitVec.ofNat_add] at allowed
        exact Or.inr (Or.inr allowed))
      (by show (e.cpu.regs.get .rsp + 8 - u₁.regs.get .rsp).toNat ≤ e.bound; rw [sp₁]; exact h.dsp)
    let u₃ := X86.step i2002 u₂
    have st₃ : u₃ = _ := ssz_get_generalized_index.cmpMI_step u₂ live₁ .rbx 0x10 0 5
    have pc₃ : u₃.rip = pcOf dv e.link 2007 := by
      rw [st₃]
      show pcOf dv e.link 2002 + BitVec.ofNat 64 5 = _
      rw [pcOf_next]
    have live₃ : u₃.ms = none := by rw [st₃]; exact live₁
    have tx₃ : TextLoaded e.link u₃.mem := by rw [st₃]; exact tx₁
    have sp₃ : u₃.regs.get .rsp = SP e := by rw [st₃]; exact sp₁
    have s₃ : Saved e u₃.mem := by rw [st₃]; exact s₁
    have df₃ : u₃.flags.df = false := by rw [p₃.run.df]; exact df₁
    have b₃ : Cc.e.eval u₃.flags = true := by
      rw [st₃]
      show Cc.e.eval (Flags.sub .q (u₂.mem.readSize .q (u₂.regs.get .rbx + 0x10)) 0 u₂.flags) = _
      rw [read₂, e_sub]
      rfl
    have p₄ := jcc_taken_piece (m := m) (a := a) 2007 .e 0xf#64 2 i2007_l 2024 (by decide)
      (by rw [offset_eq]; rfl) u₃ pc₃ live₃ tx₃ b₃ (by rw [sp₃]; exact h.dsp) h.adm.valid
    have front := ((p₁.append p₂).append p₃).append p₄
    obtain ⟨t, v, tail, ex, iT⟩ := zero_tail h (s := {u₃ with rip := pcOf dv e.link 2024}) live₃ tx₃ df₃ sp₃ s₃ rfl
    refine ⟨((([(u.rip, i1994)] ++ [(u₁.rip, i2000)]) ++ [(u₂.rip, i2002)]) ++ [(u₃.rip, i2007)]) ++ t,
      v, ?_, ex, ?_, ?_⟩
    · simpa only [form, decide_true, ite_true] using front.append tail
    · simp [finishCode, form, iT]
    · rw [List.map_append, observe_append, Run.final front.run, accessList_append, iT, notail, List.append_nil]
      have publicRbx : (X86.step i2000 (X86.step i1994 u)).regs.get .rbx = nv a.ctx := by
        change (X86.step i2000 u₁).regs.get .rbx = _
        rw [step₂, rbx₂]
      simp [observe, accessList, accessOf_cmpMI, accessOf_jcc, finishAccess, form, C.fr.rsp, publicRbx]
  · have b₁ : Cc.ne.eval u₁.flags = true := by
      rw [flag₁]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun eq => form ((nv_eq_lit (form_lt m a) (by decide)).mp eq)
    have p₂ := jcc_taken_piece (m := m) (a := a) 2000 .ne 0x16#64 2 i2000_l 2024 (by decide)
      (by rw [offset_eq]; rfl) u₁ pc₁ live₁ tx₁ b₁ (by rw [sp₁]; exact h.dsp) h.adm.valid
    have front := p₁.append p₂
    obtain ⟨t, v, tail, ex, iT⟩ := zero_tail h (s := {u₁ with rip := pcOf dv e.link 2024}) live₁ tx₁ df₁ sp₁ s₁ rfl
    refine ⟨([(u.rip, i1994)] ++ [(u₁.rip, i2000)]) ++ t, v, ?_, ex, ?_, ?_⟩
    · simpa only [form, decide_false, Bool.false_eq_true, ite_false] using front.append tail
    · simp [finishCode, form, iT]
    · rw [List.map_append, observe_append, Run.final front.run, accessList_append, iT, notail, List.append_nil]
      simp [observe, accessList, accessOf_cmpMI, accessOf_jcc, finishAccess, form, C.fr.rsp]

theorem finish_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link 1994) (pc₂ : u₂.rip = pcOf dv e₂.link 1994)
    (cur₁ : CurAt e₁ m₁ a u₁ s₁) (cur₂ : CurAt e₂ m₂ a u₂ s₂)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      Exit e₁ v₁ ∧ Exit e₂ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, p₁, ex₁, i₁, a₁⟩ := finish_run h₁ C₁ pc₁ cur₁ (fun _ => mode₁)
  obtain ⟨t₂, v₂, p₂, ex₂, i₂, a₂⟩ := finish_run h₂ C₂ pc₂ cur₂ (fun _ => mode₂)
  rw [A.slot] at p₂ i₂ a₂
  refine ⟨_, _, _, _, _, p₁, p₂, ex₁, ex₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂)
    E i₁ i₂ ?_ ?_⟩
  · intro i hi
    unfold finishCode at hi
    split at hi <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [i₁] at a₁
    rw [i₂] at a₂
    rw [a₁, a₂, sp]

end Ssz.X86_64.ssz_decode_value.DecodePub
