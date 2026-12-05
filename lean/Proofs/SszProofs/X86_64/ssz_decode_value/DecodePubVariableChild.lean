import SszProofs.X86_64.ssz_decode_value.DecodePubVariableChildInit
import SszProofs.X86_64.ssz_decode_value.DecodePubCallPair
import SszProofs.X86_64.ssz_decode_value.PathEN4
import SszProofs.X86_64.ssz_decode_value.PathF9

/-! Paired recursive calls for every accepted variable-size sequence entry. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (ne_logic)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall nestedStart nestedStop nestedStep)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 7000000

def nestScope (m : Bytes) (a : Args) (count k : Nat) : Nat :=
  nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)

def nestSlot (s : DState) : SlotRef := ⟨s.next, s.next, formNested⟩

private theorem nest_top {m : Bytes} {a : Args} {r b count k : Nat} {p s : DState} {e : Env} {u : Cpu}
    (F : NestF m a r b p count) (I : NestTrace e m a u r b p count k s) (hk : k < count) :
    TopCall m a (nd m a).element (nestSlot s) (nestScope m a count k) s := by
  have hp := pe_pos F.part
  obtain ⟨kind, h₁, h₂⟩ := pe_kinds F.hs
  have arc := DecCall.elemNested r b p F.part kind h₁ h₂ F.hes F.hne count (by rw [hp]; exact F.htab)
    (by rw [hp]; exact F.hchk) k hk s (by rw [hp]; exact I.walk)
  rw [hp] at arc
  exact arc

private theorem nest_scope_same {m₁ m₂ : Bytes} {a : Args} {r b count k : Nat} {p : DState}
    (A : InputsAgree m₁ m₂ a) (F : NestF m₁ a r b p count) (lt : k < count) :
    nestScope m₂ a count k = nestScope m₁ a count k := by
  have fit := F.fit
  unfold nestScope nestedStop
  have off := A.offset32 (x := pos m₁ a + 4 * k) (by omega)
  rw [A.cursorPos, A.scope, off]
  split
  · rw [A.offset32 (x := pos m₁ a + 4 * (k + 1)) (by omega)]
  · rfl

private theorem nest_call_error_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) (pc : u.rip = pcOf dv e.link 1978) (rax : u.regs.get .rax ≠ 0) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 2131 ∧ v.mem = u.mem ∧ v.regs = u.regs ∧
      t.map Prod.snd = [i1978, i1981] := by
  obtain ⟨t, w, P, C', ip, R, M, flag⟩ := h.pf_testC C i1978_l pc
  have taken : Cc.ne.eval w.flags = true := by
    rw [flag, Bool.not_eq_true']
    exact decide_eq_false rax
  obtain ⟨q, v, Q, C'', M', R', ip'⟩ :=
    h.pa_jcc_taken C' i1981_l ip 2131 (by decide) (by rw [offset_eq]; rfl) taken
  have I := PF.mapped_piece P C pc i1978_l
  have J := PF.mapped_piece Q C' ip i1981_l
  exact ⟨_, _, P.append Q, C'', ip', M'.trans M, R'.trans R, by simp [List.map_append, I, J]⟩

inductive NestEnd (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (r b count : Nat) (p₁ p₂ : DState)
    (k : Nat) (v₁ v₂ : Cpu) : Prop where
  | refused : BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂ → NestEnd e₁ e₂ m₁ m₂ a r b count p₁ p₂ k v₁ v₂
  | next {s₁ s₂ : DState} : NestTrace e₁ m₁ a v₁ r b p₁ count (k + 1) s₁ →
      NestTrace e₂ m₂ a v₂ r b p₂ count (k + 1) s₂ → s₂.pos = s₁.pos →
      s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → NestEnd e₁ e₂ m₁ m₂ a r b count p₁ p₂ k v₁ v₂

private theorem nest_head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b count k : Nat} {p₁ p₂ s₁ s₂ : DState} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (F₁ : NestF m₁ a r b p₁ count) (F₂ : NestF m₂ a r b p₂ count)
    (L₁ : NestTrace e₁ m₁ a u₁ r b p₁ count k s₁) (L₂ : NestTrace e₂ m₂ a u₂ r b p₂ count k s₂)
    (lt : k < count) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ (if count ≤ k + 1 then 9 else 10) ∧
      DPiece e₂ m₂ a u₂ v₂ t₂ (if count ≤ k + 1 then 9 else 10) ∧
      TracePoint e₁ m₁ a v₁ 1926 s₁ ∧ TracePoint e₂ m₂ a v₂ 1926 s₂ ∧
      v₁.regs.get .rax = nv (u32At m₁ (pos m₁ a + 4 * k)) ∧ v₂.regs.get .rax = nv (u32At m₂ (pos m₂ a + 4 * k)) ∧
      v₁.regs.get .r9 = nv (nestedStop m₁ (pos m₁ a) (scope m₁ a) count k) ∧
      v₂.regs.get .r9 = nv (nestedStop m₂ (pos m₂ a) (scope m₂ a) count k) ∧
      v₁.regs.get .rbp = nv (scope m₁ a) ∧ v₂.regs.get .rbp = nv (scope m₂ a) ∧ v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, P₁, B₁, ax₁, r9₁, _, bp₁, M₁, I₁, A₁⟩ := h₁.nest_head_observed F₁ L₁ lt
  obtain ⟨t₂, v₂, P₂, B₂, ax₂, r9₂, _, bp₂, M₂, I₂, A₂⟩ := h₂.nest_head_observed F₂ L₂ lt
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁, P₂, B₁, B₂, ax₁, ax₂, r9₁, r9₂, bp₁, bp₂, M₁, M₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    unfold nestHeadCode at hi
    by_cases last : count ≤ k + 1 <;> simp only [last, if_true, if_false, List.append_nil, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    rw [A₁, A₂]
    unfold nestHeadAccess
    rw [sp, A.cursorPos]

theorem nest_iter_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b count k : Nat} {p₁ p₂ s₁ s₂ : DState} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (pair : SelfCallPairAt m₁ a)
    (F₁ : NestF m₁ a r b p₁ count) (F₂ : NestF m₂ a r b p₂ count)
    (L₁ : NestTrace e₁ m₁ a u₁ r b p₁ count k s₁) (L₂ : NestTrace e₂ m₂ a u₂ r b p₂ count k s₂)
    (posEq : s₂.pos = s₁.pos) (nextEq : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) (lt : k < count) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      NestEnd e₁ e₂ m₁ m₂ a r b count p₁ p₂ k v₁ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have top₁ := nest_top F₁ L₁ lt
  have top₂ := nest_top F₂ L₂ lt
  have elem₁ := pe_elem h₁.entry F₁.hs
  have elem₂ := pe_elem h₂.entry F₂.hs
  obtain ⟨t₁, w₁, t₂, w₂, P₁, P₂, B₁, B₂, ax₁, ax₂, r9₁, r9₂, bp₁, bp₂, M₁, M₂, O⟩ :=
    nest_head_same h₁ h₂ E A F₁ F₂ L₁ L₂ lt
  have lm₁ (c) : lw e₁ w₁ c = lw e₁ u₁ c := by unfold lw; rw [M₁]
  have lm₂ (c) : lw e₂ w₂ c = lw e₂ u₂ c := by unfold lw; rw [M₂]
  obtain ⟨x₁, c₁, Q₁, CA₁, l48₁, l50₁, l58₁, l60₁, cbp₁, I₁, A₁⟩ :=
    h₁.nest_setup_observed h₁.regionOffStack F₁ lt elem₁ top₁ B₁ ax₁ r9₁ bp₁
      ((lm₁ _).trans L₁.l48) ((lm₁ _).trans L₁.l50) ((lm₁ _).trans L₁.l58) ((lm₁ _).trans L₁.l60)
  obtain ⟨x₂, c₂, Q₂, CA₂, l48₂, l50₂, l58₂, l60₂, cbp₂, I₂, A₂⟩ :=
    h₂.nest_setup_observed h₂.regionOffStack F₂ lt elem₂ top₂ B₂ ax₂ r9₂ bp₂
      ((lm₂ _).trans L₂.l48) ((lm₂ _).trans L₂.l50) ((lm₂ _).trans L₂.l58) ((lm₂ _).trans L₂.l60)
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have S : SameObs e₁ e₂ (observe w₁ (x₁.map Prod.snd)) (observe w₂ (x₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := w₁) (s₂ := w₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂, sp]
  have ci₁ := childInN h₁.entry F₁.part F₁.walk F₁.hes F₁.hne F₁.htab F₁.hchk lt L₁.walk
  have ci₂ := childInN h₂.entry F₂.part F₂.walk F₂.hes F₂.hne F₂.htab F₂.hchk lt L₂.walk
  have site : CallSite 1973 := by unfold CallSite; omega
  obtain ⟨tr₁, f₁, n₁, R₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack ih₁
    (K := 2 ^ (72 * rank m₁ a)) (fun _ _ less => stepBound_child less) site CA₁ ci₁
  obtain ⟨tr₂, f₂, n₂, R₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack ih₂
    (K := 2 ^ (72 * rank m₂ a)) (fun _ _ less => stepBound_child less) site CA₂ ci₂
  have jEq := congrArg TypeNode.element (A.nodeRecord h₁.entry)
  have qEq := nest_scope_same A F₁ lt
  have nextFit₁ := ((Ssz.Proofs.Reference.DecodeRequests2.top_fit m₁ a h₁.entry top₁).2.2 (Or.inr F₁.hes)).2
  have nextFit₂ := ((Ssz.Proofs.Reference.DecodeRequests2.top_fit m₂ a h₂.entry top₂).2.2 (Or.inr F₂.hes)).2
  have next : s₂.next = s₁.next := by
    rw [Nat.mod_eq_of_lt nextFit₁, Nat.mod_eq_of_lt nextFit₂] at nextEq
    exact nextEq
  have tEq : nestSlot s₂ = nestSlot s₁ := by unfold nestSlot; rw [next]
  have CA₂' := CA₂
  have O₂' := O₂
  change CallAt e₂ m₂ a c₂ 1973 (nd m₂ a).element (nestSlot s₂) (nestScope m₂ a count k) s₂ at CA₂'
  rw [jEq, tEq, qEq] at CA₂'
  rw [jEq] at O₂'
  obtain ⟨call, length, status, cursors⟩ := pair h₁ h₂ E A site CA₁ CA₂' posEq (fun _ => nextEq) O₁ O₂'
  have steps : n₁ = n₂ := by rwa [R₁.len, R₂.len] at length
  have front₁ := (P₁.append Q₁).append R₁
  have front₂ := (P₂.append Q₂).append (steps.symm ▸ R₂)
  have T := SameObs.run_app (P₁.append Q₁).run (P₂.append Q₂).run (SameObs.run_app P₁.run P₂.run O S) call
  have child₁ := AC₁.res
  have child₂ := AC₂.res
  change (match kid m₁ a (nd m₁ a).element (nestSlot s₁) (nestScope m₁ a count k) s₁ with
    | .error c => _ | .ok st => _) at child₁
  change (match kid m₂ a (nd m₂ a).element (nestSlot s₂) (nestScope m₂ a count k) s₂ with
    | .error c => _ | .ok st => _) at child₂
  cases X₁ : kid m₁ a (nd m₁ a).element (nestSlot s₁) (nestScope m₁ a count k) s₁ with
  | error err =>
    rw [X₁] at child₁
    obtain ⟨rax₁, fit₁, keep₁⟩ := child₁
    have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₁ a _ _ _ _ err h₁.entry top₁ X₁).1
    have ne₁ : f₁.regs.get .rax ≠ 0 := by rw [rax₁]; exact fun eq => nz ((nv_eq_lit fit₁ (by decide)).mp eq)
    have ne₂ : f₂.regs.get .rax ≠ 0 := status ▸ ne₁
    cases X₂ : kid m₂ a (nd m₂ a).element (nestSlot s₂) (nestScope m₂ a count k) s₂ with
    | error err₂ =>
      rw [X₂] at child₂
      obtain ⟨rax₂, fit₂, keep₂⟩ := child₂
      have eq : err₂ = err := (nv_eq_lit fit₂ fit₁).mp (rax₂.symm.trans (status.symm.trans rax₁))
      subst err₂
      obtain ⟨z₁, y₁, V₁, H₁, ip₁, N₁, G₁, J₁⟩ := nest_call_error_run h₁ AC₁.core AC₁.rip ne₁
      obtain ⟨z₂, y₂, V₂, H₂, ip₂, N₂, G₂, J₂⟩ := nest_call_error_run h₂ AC₂.core AC₂.rip ne₂
      have U : SameObs e₁ e₂ (observe f₁ (z₁.map Prod.snd)) (observe f₂ (z₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E J₁ J₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl
        · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
      have K₁ : KeepM e₁ m₁ a y₁.mem := by rw [N₁]; exact keep₁ (pa_meas_of_err h₁.entry (walk_err_of_kid top₁ X₁))
      have K₂ : KeepM e₂ m₂ a y₂.mem := by rw [N₂]; exact keep₂ (pa_meas_of_err h₂.entry (walk_err_of_kid top₂ X₂))
      exact ⟨_, _, _, _, _, front₁.append V₁, front₂.append V₂,
        NestEnd.refused (BodyEnd.refusal H₁.fr H₂.fr ip₁ ip₂ K₁ K₂ fit₁ (by rw [G₁, rax₁]) (by rw [G₂, rax₂])
          (walk_err_of_kid top₁ X₁) (walk_err_of_kid top₂ X₂)), SameObs.run_app front₁.run front₂.run T U⟩
    | ok s => rw [X₂] at child₂; exact absurd child₂.1 ne₂
  | ok s₁' =>
    rw [X₁] at child₁
    obtain ⟨rax₁, cu₁⟩ := child₁
    have rax₂ : f₂.regs.get .rax = 0 := status.symm.trans rax₁
    cases X₂ : kid m₂ a (nd m₂ a).element (nestSlot s₂) (nestScope m₂ a count k) s₂ with
    | error err =>
      rw [X₂] at child₂
      obtain ⟨ax, fit, _⟩ := child₂
      have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₂ a _ _ _ _ err h₂.entry top₂ X₂).1
      exact absurd ((nv_eq_lit fit (by decide)).mp (ax.symm.trans rax₂)) nz
    | ok s₂' =>
      rw [X₂] at child₂
      obtain ⟨_, cu₂⟩ := child₂
      have ⟨eqPos, eqNext⟩ := cursors rax₁
      rw [cu₁.pos, cu₂.pos] at eqPos
      rw [cu₁.next, cu₂.next] at eqNext
      have pre₁ := en_nest_ok_step _ _ _ _ _ L₁.walk X₁
      have pre₂ := en_nest_ok_step _ _ _ _ _ L₂.walk X₂
      obtain ⟨z₁, y₁, V₁, H₁, J₁, D₁⟩ := h₁.nest_next_observed h₁.regionOffStack
        ⟨AC₁.core, cu₁, AC₁.rip⟩ rax₁ lt (by rw [AC₁.regs .rbp (by simp [calleeSaved]), cbp₁])
        (by rw [h₁.lw_after AC₁ 0x48 (by decide), l48₁]) (by rw [h₁.lw_after AC₁ 0x50 (by decide), l50₁])
        (by rw [h₁.lw_after AC₁ 0x58 (by decide), l58₁]) (by rw [h₁.lw_after AC₁ 0x60 (by decide), l60₁]) pre₁
      obtain ⟨z₂, y₂, V₂, H₂, J₂, D₂⟩ := h₂.nest_next_observed h₂.regionOffStack
        ⟨AC₂.core, cu₂, AC₂.rip⟩ rax₂ lt (by rw [AC₂.regs .rbp (by simp [calleeSaved]), cbp₂])
        (by rw [h₂.lw_after AC₂ 0x48 (by decide), l48₂]) (by rw [h₂.lw_after AC₂ 0x50 (by decide), l50₂])
        (by rw [h₂.lw_after AC₂ 0x58 (by decide), l58₂]) (by rw [h₂.lw_after AC₂ 0x60 (by decide), l60₂]) pre₂
      have U : SameObs e₁ e₂ (observe f₁ (z₁.map Prod.snd)) (observe f₂ (z₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E J₁ J₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> rfl
        · rw [J₁] at D₁
          rw [J₂] at D₂
          rw [D₁, D₂, sp]
      exact ⟨_, _, _, _, _, front₁.append V₁, front₂.append V₂,
        NestEnd.next H₁ H₂ eqPos.symm eqNext.symm, SameObs.run_app front₁.run front₂.run T U⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
