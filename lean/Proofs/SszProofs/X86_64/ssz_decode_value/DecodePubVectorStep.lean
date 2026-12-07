import SszProofs.X86_64.ssz_decode_value.DecodePubVectorInit

/-! The same fixed-vector element is called in both measurement runs. The smaller-rank
trace supplies the observations of the child, and its checked result selects the same
loop continuation or refusal. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

theorem vector_return_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {f : Cpu}
    (C : Core e m a f) (pc : f.rip = pcOf dv e.link 357) :
    ∃ t v, DPiece e m a f v t 2 ∧ Core e m a v ∧ v.mem = f.mem ∧ v.regs = f.regs ∧
      v.rip = pcOf dv e.link (if f.regs.get .rax = 0 then 366 else 2131) ∧ t.map Prod.snd = [i357, i360] := by
  obtain ⟨t, v, p, c, mem, regs, dest, code⟩ := compare_dispatch h C i357_l pc rfl rfl
    (accessOf_binRegReg f 3 .test .q .rax .rax)
    (ssz_get_generalized_index.testRR_step f C.fr.live .rax 3)
    i360_l (T := 2131) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.ne.eval (Flags.logic .q (f.regs.get .rax)
      (f.oracle.bits f.oracle.cursor) f.flags) = !decide (f.regs.get .rax = 0) :=
    ssz_get_generalized_index.ne_logic _ _ _
  rw [flag] at dest
  refine ⟨_, _, p, c, mem, regs, ?_, code⟩
  by_cases z : f.regs.get .rax = 0 <;> simpa [z] using dest

private theorem after_locals {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u call f v : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st : DState}
    (ac : AfterCall e m a call f J j t sc st) (same : v.mem = f.mem)
    (loc : ∀ c, c = 0x48 ∨ c = 0x50 ∨ c = 0x58 →
      call.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c))) :
    ∀ c, c = 0x48 ∨ c = 0x50 ∨ c = 0x58 →
      v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c)) := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  intro c hc
  rw [same, ← loc c hc]
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  apply ac.frame
  · exact h.stack_nat _ (by rcases hc with rfl | rfl | rfl <;> omega) (by rcases hc with rfl | rfl | rfl <;> omega)
  · rw [h.sp_toNat, toNat_ofNat_lt (by rcases hc with rfl | rfl | rfl <;> omega)]
    omega

set_option maxHeartbeats 2500000 in
theorem vector_next_observed {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    (F : CFacts m a) {u call f v : Cpu} {k : Nat} {st r : DState} (L : LoopC e m a u k st)
    (hk : k < (nd m a).length) (ac : AfterCall e m a call f 352 (nd m a).element (tV m a k) (el m a).sszSize st)
    (cur : CurAt e m a f r) (child : kid m a (nd m a).element (tV m a k) (el m a).sszSize st = .ok r)
    (frame : ∀ c, c = 0x48 ∨ c = 0x50 ∨ c = 0x58 →
      call.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c)))
    (r15 : call.regs.get .r15 = u.regs.get .r15)
    (C : Core e m a v) (pc : v.rip = pcOf dv e.link 366) (mem : v.mem = f.mem) (regs : v.regs = f.regs) :
    ∃ tr w, DPiece e m a v w tr 5 ∧ LoopC e m a w (k + 1) r ∧
      tr.map Prod.snd = [i366, i371, i375, i380, i385] ∧
      accessList (observe v (tr.map Prod.snd)) =
        [⟨false, SP e + 0x48, 8⟩, ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 32, 8⟩,
          ⟨false, SP e + 0x58, 8⟩, ⟨true, SP e + 0x58, 8⟩,
          ⟨false, SP e + 0x50, 8⟩, ⟨true, SP e + 0x50, 8⟩] := by
  have kept := after_locals h ac mem frame
  have pre : decFixedEntries (kid m a) (nd m a).element (k + 1) (slotRef m a).p (el m a).memSize (slotRef m a).b
      (el m a).sszSize (st0 m a) = .ok r := by
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, L.pre]
    exact child
  exact h.c_next_observed h.regionOffStack F C pc (CurAt.same cur mem)
    (by rw [regs, ac.regs .r15 (by simp [calleeSaved]), r15]; exact L.r15) hk
    (by rw [kept 0x48 (by simp)]; exact L.l48)
    (by rw [kept 0x50 (by simp)]; exact L.l50)
    (by rw [kept 0x58 (by simp)]; exact L.l58) pre

/-- After a successful paired iteration both machines resume with the same logical position
and the same low 64 bits of the allocation cursor. -/
inductive VectorStepEnd (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (k : Nat) (v₁ v₂ : Cpu) : Prop where
  | stop : BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂ → VectorStepEnd e₁ e₂ m₁ m₂ a k v₁ v₂
  | next {r₁ r₂ : DState} : LoopC e₁ m₁ a v₁ (k + 1) r₁ → LoopC e₂ m₂ a v₂ (k + 1) r₂ →
      r₂.pos = r₁.pos → r₂.next % 2 ^ 64 = r₁.next % 2 ^ 64 → VectorStepEnd e₁ e₂ m₁ m₂ a k v₁ v₂

set_option maxHeartbeats 3500000 in
theorem vector_iter_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {k : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a) (sc : scope m₁ a = (nd m₁ a).sszSize)
    (L₁ : LoopC e₁ m₁ a u₁ k s₁) (L₂ : LoopC e₂ m₂ a u₂ k s₂) (hk : k < (nd m₁ a).length)
    (posEq : s₂.pos = s₁.pos) (nextEq : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      VectorStepEnd e₁ e₂ m₁ m₂ a k v₁ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have elem : el m₂ a = el m₁ a := A.element h₁.entry F₁
  have addrEq := A.elementAddr h₁.entry
  have sc₂ : scope m₂ a = (nd m₂ a).sszSize := by rwa [A.scope, node]
  have hk₂ : k < (nd m₂ a).length := by rwa [node]
  have tEq : tV m₂ a k = tV m₁ a k := by unfold tV; rw [A.slot, elem]
  have jEq : (nd m₂ a).element = (nd m₁ a).element := by rw [node]
  have sEq : (el m₂ a).sszSize = (el m₁ a).sszSize := by rw [elem]
  have w₁ : writes m₁ a = false := by simp [writes, mode₁]
  have w₂ : writes m₂ a = false := by simp [writes, mode₂]
  obtain ⟨t₁, w₁', p₁, C₁, frame₁, base₁, i₁, a₁⟩ := h₁.c_setup_observed h₁.regionOffStack F₁ sc L₁ hk
  obtain ⟨t₂, w₂', p₂, C₂, frame₂, base₂, i₂, a₂⟩ := h₂.c_setup_observed h₂.regionOffStack F₂ sc₂ L₂ hk₂
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have startObs : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂, sp, addrEq]
  obtain ⟨x₁, f₁, n₁, q₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack ih₁
    (fun m' a' lh => stepBound_child lh) (J := 352) (Or.inl rfl) C₁ (childIn_vec h₁.entry F₁ sc hk L₁.pre)
  obtain ⟨x₂, f₂, n₂, q₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack ih₂
    (fun m' a' lh => stepBound_child lh) (J := 352) (Or.inl rfl) C₂ (childIn_vec h₂.entry F₂ sc₂ hk₂ L₂.pre)
  have C₂' := C₂
  have O₂' := O₂
  rw [jEq, tEq, sEq] at C₂'
  rw [jEq] at O₂'
  obtain ⟨callObs, length⟩ := self_call_same h₁ h₂ E A traceIH (J := 352) (Or.inl rfl) mode₁ mode₂ C₁ C₂'
    posEq (fun _ => nextEq) O₁ O₂'
  obtain ⟨status, cursors⟩ := self_call_results_same h₁ h₂ E A ih₁ ih₂ w₁ w₂ C₁ C₂'
    posEq (fun _ => nextEq) O₁ O₂'
  have steps : n₁ = n₂ := by rwa [q₁.len, q₂.len] at length
  have first₁ := p₁.append q₁
  have first₂ := p₂.append (steps.symm ▸ q₂)
  have first := SameObs.run_app p₁.run p₂.run startObs callObs
  obtain ⟨b₁, v₁, r₁, c₁, m₁', g₁, pc₁, i₁⟩ := vector_return_run h₁ AC₁.core AC₁.rip
  obtain ⟨b₂, v₂, r₂, c₂, m₂', g₂, pc₂, i₂⟩ := vector_return_run h₂ AC₂.core AC₂.rip
  have retObs : SameObs e₁ e₂ (observe f₁ (b₁.map Prod.snd)) (observe f₂ (b₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have pre₁ := first₁.append r₁
  have pre₂ := first₂.append r₂
  have preObs := SameObs.run_app first₁.run first₂.run first retObs
  have res₁ := AC₁.res
  have res₂ := AC₂.res
  have top₁ := top_vec F₁ sc hk L₁.pre
  have top₂ := top_vec F₂ sc₂ hk₂ L₂.pre
  cases X₁ : kid m₁ a (nd m₁ a).element (tV m₁ a k) (el m₁ a).sszSize s₁ with
  | error err =>
    rw [X₁] at res₁
    obtain ⟨ax₁, fit₁, keep₁⟩ := res₁
    have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₁ a _ _ _ _ err h₁.entry top₁ X₁).1
    have axNe : f₁.regs.get .rax ≠ 0 := by
      rw [ax₁]
      exact fun eq => nz ((nv_eq_lit fit₁ (by decide)).mp eq)
    have axNe₂ : f₂.regs.get .rax ≠ 0 := status ▸ axNe
    rw [if_neg axNe] at pc₁
    rw [if_neg axNe₂] at pc₂
    cases X₂ : kid m₂ a (nd m₂ a).element (tV m₂ a k) (el m₂ a).sszSize s₂ with
    | error err₂ =>
      rw [X₂] at res₂
      obtain ⟨ax₂, fit₂, keep₂⟩ := res₂
      have eq : err₂ = err := (nv_eq_lit fit₂ fit₁).mp (ax₂.symm.trans (status.symm.trans ax₁))
      subst err₂
      have keep₁' : KeepM e₁ m₁ a v₁.mem := by rw [m₁']; exact keep₁ w₁
      have keep₂' : KeepM e₂ m₂ a v₂.mem := by rw [m₂']; exact keep₂ w₂
      refine ⟨_, _, _, _, _, pre₁, pre₂, VectorStepEnd.stop (BodyEnd.refusal c₁.fr c₂.fr pc₁ pc₂ keep₁' keep₂' fit₁
        (by rw [g₁, ax₁]) (by rw [g₂, ax₂]) (walk_err_of_kid top₁ X₁) (walk_err_of_kid top₂ X₂)), preObs⟩
    | ok r => rw [X₂] at res₂; exact absurd res₂.1 axNe₂
  | ok r =>
    rw [X₁] at res₁
    obtain ⟨ax₁, cu₁⟩ := res₁
    have ax₂ : f₂.regs.get .rax = 0 := status.symm.trans ax₁
    rw [if_pos ax₁] at pc₁
    rw [if_pos ax₂] at pc₂
    cases X₂ : kid m₂ a (nd m₂ a).element (tV m₂ a k) (el m₂ a).sszSize s₂ with
    | error err =>
      rw [X₂] at res₂
      obtain ⟨ax, fit, _⟩ := res₂
      have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₂ a _ _ _ _ err h₂.entry top₂ X₂).1
      exact absurd ((nv_eq_lit fit (by decide)).mp (ax.symm.trans ax₂)) nz
    | ok r' =>
      rw [X₂] at res₂
      obtain ⟨_, cu₂⟩ := res₂
      have ⟨pEq, nEq⟩ := cursors ax₁
      rw [cu₁.pos, cu₂.pos] at pEq
      rw [cu₁.next, cu₂.next] at nEq
      obtain ⟨y₁, z₁, k₁, Y₁, I₁, A₁⟩ := vector_next_observed h₁ F₁ L₁ hk AC₁ cu₁ X₁ frame₁ base₁ c₁ pc₁ m₁' g₁
      obtain ⟨y₂, z₂, k₂, Y₂, I₂, A₂⟩ := vector_next_observed h₂ F₂ L₂ hk₂ AC₂ cu₂ X₂ frame₂ base₂ c₂ pc₂ m₂' g₂
      have T : SameObs e₁ e₂ (observe v₁ (y₁.map Prod.snd)) (observe v₂ (y₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E I₁ I₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
        · rw [I₁] at A₁
          rw [I₂] at A₂
          rw [A₁, A₂, sp, addrEq]
      exact ⟨_, _, _, _, _, pre₁.append k₁, pre₂.append k₂, VectorStepEnd.next Y₁ Y₂ pEq.symm nEq.symm,
        SameObs.run_app pre₁.run pre₂.run preObs T⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
