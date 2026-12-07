import SszProofs.X86_64.ssz_decode_value.DecodePubVectorStep

/-! The paired fixed-size vector loop, by induction on the number of remaining entries. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (e_sub)

private theorem vector_exit_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {k : Nat} {st : DState}
    (L : LoopC e m a u k st) (done : k = (nd m a).length) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧ CurAt e m a v st ∧
      t.map Prod.snd = [i291, i297] ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x50, 8⟩] := by
  have C := L.core
  let s := X86.step i291 u
  have step : s = _ := ssz_get_generalized_index.cmpMI_step u C.fr.live .rsp 0x50#64 0x0#64 6
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 291 i291 i291_l u L.rip
    C.fr.live C.fr.text rfl rfl (by
      rw [show accessOf i291 u = _ from Ssz.X86_64.ssz_decode_value.accessOf_cmpMI .rsp 0x50 0 6 u]
      intro acc mem j hj
      simp only [List.mem_singleton] at mem
      subst acc
      left
      rw [C.fr.rsp]
      exact h.stack_local 0x50 (by omega) j hj)
    (by rw [C.fr.rsp]; exact h.dsp)
  have live : s.ms = none := by rw [step]; exact C.fr.live
  have pc : s.rip = pcOf dv e.link 297 := by
    rw [step]
    show u.rip + BitVec.ofNat 64 6 = _
    rw [L.rip, pcOf_next]
  have text : TextLoaded e.link s.mem := by rw [step]; exact C.fr.text
  have mem : s.mem = u.mem := by rw [step]
  have regs : s.regs = u.regs := by rw [step]
  have flag : Cc.e.eval s.flags = true := by
    rw [step]
    show Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x50#64)) 0x0#64 u.flags) = _
    rw [e_sub, C.fr.rsp, h.sp_add, L.l50, done, Nat.sub_self]
    rfl
  have q := jcc_taken_piece (m := m) (a := a) 297 .e 0x69b#64 6 i297_l 1994 (by decide)
    (by rw [offset_eq]; rfl) s pc live text flag (by rw [regs, C.fr.rsp]; exact h.dsp) h.adm.valid
  let v : Cpu := {s with rip := pcOf dv e.link 1994}
  have P := p.append q
  have last : Core e m a v :=
    Core.same C mem live (by rw [P.run.df]; exact C.fr.df) (by show s.regs.get .rsp = _; rw [regs])
      (by show s.regs.get .r13 = _; rw [regs]) (by show s.regs.get .rbx = _; rw [regs])
      (by show s.regs.get .r12 = _; rw [regs])
  refine ⟨_, v, P, last, rfl, CurAt.same L.cur mem, rfl, ?_⟩
  change accessList (observe u [i291, i297]) = _
  have read : accessOf i291 u = [⟨false, SP e + 0x50, 8⟩] := by
    rw [show accessOf i291 u = _ from Ssz.X86_64.ssz_decode_value.accessOf_cmpMI .rsp 0x50 0 6 u, C.fr.rsp]
  simp [observe, accessList, read, accessOf_jcc]

theorem vector_exit_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {k : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : LoopC e₁ m₁ a u₁ k s₁) (L₂ : LoopC e₂ m₂ a u₂ k s₂) (done : k = (nd m₁ a).length) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have done₂ : k = (nd m₂ a).length := by rwa [node]
  obtain ⟨t₁, v₁, p₁, c₁, pc₁, cu₁, i₁, a₁⟩ := vector_exit_run h₁ L₁ done
  obtain ⟨t₂, v₂, p₂, c₂, pc₂, cu₂, i₂, a₂⟩ := vector_exit_run h₂ L₂ done₂
  refine ⟨_, _, _, _, _, p₁, p₂, BodyEnd.success c₁ c₂ pc₁ pc₂ cu₁ cu₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · rw [i₁] at a₁
    rw [i₂] at a₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [a₁, a₂, sp]

private theorem vector_loop_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a) (sc : scope m₁ a = (nd m₁ a).sszSize)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {k : Nat} {s₁ s₂ : DState},
      k + d = (nd m₁ a).length → LoopC e₁ m₁ a u₁ k s₁ → LoopC e₂ m₂ a u₂ k s₂ →
      s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  induction d with
  | zero =>
    intro u₁ u₂ k s₁ s₂ bound L₁ L₂ _ _
    exact vector_exit_same h₁ h₂ E A L₁ L₂ (by omega)
  | succ d IH =>
    intro u₁ u₂ k s₁ s₂ bound L₁ L₂ pcEq nextEq
    obtain ⟨n, t₁, v₁, t₂, v₂, p₁, p₂, finish, S⟩ :=
      vector_iter_same h₁ h₂ E A ih₁ ih₂ traceIH F₁ F₂ sc L₁ L₂ (by omega) pcEq nextEq mode₁ mode₂
    cases finish with
    | stop last => exact ⟨_, _, _, _, _, p₁, p₂, last, S⟩
    | next V₁ V₂ pos next =>
      obtain ⟨n', x₁, z₁, x₂, z₂, q₁, q₂, last, T⟩ := IH (by omega) V₁ V₂ pos next
      exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S T⟩

set_option maxHeartbeats 2500000 in
theorem fixed_vector_case {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (L₁ : PlacedState e₁ m₁ a u₁) (L₂ : PlacedState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0) (kind : (nd m₁ a).kind = kindVector)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have n : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have F₁ := c_facts h₁.entry place fixed kind
  have place₂ : (slotRef m₂ a).form = formPlace := by rwa [A.slot]
  have fixed₂ : (nd m₂ a).sszSize ≠ 0 := by rwa [n]
  have kind₂ : (nd m₂ a).kind = kindVector := by rwa [n]
  have F₂ := c_facts h₂.entry place₂ fixed₂ kind₂
  by_cases sc : scope m₁ a = (nd m₁ a).sszSize
  · obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, C₁, C₂, S⟩ := vector_init_same h₁ h₂ E A L₁ L₂ F₁ F₂ sc
    obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, last, T⟩ :=
      vector_loop_same h₁ h₂ E A ih₁ ih₂ traceIH F₁ F₂ sc mode₁ mode₂ (nd m₁ a).length
        (by omega) C₁ C₂ A.cursorPos (by
          change next m₂ a % 2 ^ 64 = next m₁ a % 2 ^ 64
          rw [A.cursorNext place])
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S T⟩
  · exact vector_scope_refusal h₁ h₂ E A L₁ L₂ F₁ F₂ sc (by simp [writes, mode₁]) (by simp [writes, mode₂])

end Ssz.X86_64.ssz_decode_value.DecodePub
