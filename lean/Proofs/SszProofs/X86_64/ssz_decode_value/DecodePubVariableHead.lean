import SszProofs.X86_64.ssz_decode_value.DecodePubRefusalMode
import SszProofs.X86_64.ssz_decode_value.DecodePubSeqPoint
import SszProofs.X86_64.ssz_decode_value.PathEV4

/-! Variable sequences select their public kind and check the list's initial table scope. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (testRR_step e_logic ne_sub)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

structure VariableSeqState (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link j
  cursor : CurAt e m a u s
  dest : u.regs.get .r14 = nv r
  base : u.regs.get .r15 = nv b
  scope : u.regs.get .rbp = nv (scope m a)
  localElement : u.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv ((D m a).nodeAddr (nd m a).element)

private theorem kind_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : SequenceHead e m a u r b s 1619) :
    ∃ t v, DPiece e m a u v t 3 ∧ VariableSeqState e m a v r b s (if (nd m a).kind = kindVector then 1630 else 1693) ∧
      t.map Prod.snd = [i1619, i1624, i1628] ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x40#64, 8⟩] := by
  have G : TracePoint e m a u 1619 s := ⟨L.core, L.cursor, L.pc⟩
  obtain ⟨safe, word⟩ := h.rdS L.core 0x40 (by decide)
  obtain ⟨x, P, C, R, M, _⟩ := h.piece_adv G i1619_l rfl rfl
    (by rw [accessOf_load u 5 .rcx .rsp 0x40#64]; exact safe)
    (movLoad_step u L.core.fr.live .rcx .rsp 0x40#64 5) (keepR .rcx (by decide) _ _) rfl
  obtain ⟨t₂, v, Q, D, M₂, R₂, pc₂, code₂⟩ := compare_dispatch h C.core i1624_l C.rip rfl rfl
    (accessOf_binRegImm x 4 .cmp .q .rcx 0x7#64) (cmpRegImm_step x C.core.fr.live .rcx 0x7#64 4)
    i1628_l (T := 1693) (by decide) (by rw [offset_eq]; rfl)
  have rcx : x.regs.get .rcx = nv (nd m a).kind := by
    rw [R, Regs.get_set_same, L.core.fr.rsp]
    exact L.core.kind
  have flag : Cc.ne.eval (Flags.sub .q (x.regs.get .rcx) 0x7#64 x.flags) = !decide ((nd m a).kind = kindVector) := by
    rw [ne_sub, rcx]
    exact congrArg Bool.not (decide_eq_decide.mpr (nv_eq_lit (kind_lt m a) (by decide)))
  rw [flag] at pc₂
  have pc : v.rip = pcOf dv e.link (if (nd m a).kind = kindVector then 1630 else 1693) := by
    by_cases k : (nd m a).kind = kindVector <;> simpa [k] using pc₂
  have regs : ∀ g, g ≠ .rcx → v.regs.get g = u.regs.get g := by
    intro g ne
    rw [R₂, R, Regs.get_set_ne _ _ _ _ ne.symm]
  have A₁ : accessList (observe u [i1619]) = [⟨false, SP e + 0x40#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, L.core.fr.rsp]
  have A₂ : accessList (observe x (t₂.map Prod.snd)) = [] := by simp [code₂, observe, accessList, accessOf_binRegImm, accessOf_jcc]
  have mem := M₂.trans M
  refine ⟨_, _, P.append Q, ⟨D, pc, CurAt.same L.cursor mem, (regs _ (by decide)).trans L.dest,
    (regs _ (by decide)).trans L.base, (regs _ (by decide)).trans L.scope, by rw [mem, L.localElement]⟩, ?_, ?_⟩
  · change ([(u.rip, i1619)] ++ t₂).map Prod.snd = _
    rw [List.map_append, code₂] <;> rfl
  · simpa only [List.append_nil] using piece_access_append P Q A₁ A₂

theorem variable_kind_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : SequenceHead e₁ m₁ a u₁ r b s₁ 1619) (L₂ : SequenceHead e₂ m₂ a u₂ r b s₂ 1619) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 3 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 3 ∧
      VariableSeqState e₁ m₁ a v₁ r b s₁ (if (nd m₁ a).kind = kindVector then 1630 else 1693) ∧
      VariableSeqState e₂ m₂ a v₂ r b s₂ (if (nd m₁ a).kind = kindVector then 1630 else 1693) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := kind_run h₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := kind_run h₂ L₂
  rw [node] at C₂
  refine ⟨_, _, _, _, P₁, P₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [A₁, A₂, sp]

private theorem list_zero_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : VariableSeqState e m a u r b s 1693) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableSeqState e m a v r b s (if scope m a = 0 then 1587 else 1698) ∧
      t.map Prod.snd = [i1693, i1696] := by
  obtain ⟨t, v, P, C, M, R, ip, I⟩ := compare_dispatch h L.core i1693_l L.pc rfl rfl
    (accessOf_binRegReg u 3 .test .q .rbp .rbp) (testRR_step u L.core.fr.live .rbp 3)
    i1696_l (T := 1587) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.e.eval (Flags.logic .q (u.regs.get .rbp) (u.oracle.bits u.oracle.cursor) u.flags) =
      decide (scope m a = 0) := by rw [e_logic, L.scope]; exact decide_eq_decide.mpr (nvz (sc_lt m a))
  rw [flag] at ip
  exact ⟨_, _, P, ⟨C, by simpa using ip, CurAt.same L.cursor M, by rw [R, L.dest], by rw [R, L.base],
    by rw [R, L.scope], by rw [M, L.localElement]⟩, I⟩

private theorem list_scope_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : VariableSeqState e m a u r b s 1698) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableSeqState e m a v r b s (if scope m a < 4 then 2091 else 1708) ∧
      t.map Prod.snd = [i1698, i1702] := by
  obtain ⟨t, v, P, C, M, R, ip, I⟩ := compare_dispatch h L.core i1698_l L.pc rfl rfl
    (accessOf_binRegImm u 4 .cmp .q .rbp 4#64) (cmpRegImm_step u L.core.fr.live .rbp 4#64 4)
    i1702_l (T := 2091) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.b.eval (Flags.sub .q (u.regs.get .rbp) 4#64 u.flags) = decide (scope m a < 4) := by
    rw [Ssz.X86_64.ssz_decode_value.b_sub, L.scope, toNat_ofNat_lt (sc_lt m a)]
    rfl
  rw [flag] at ip
  exact ⟨_, _, P, ⟨C, by simpa using ip, CurAt.same L.cursor M, by rw [R, L.dest], by rw [R, L.base],
    by rw [R, L.scope], by rw [M, L.localElement]⟩, I⟩

def VariableListTableCoreAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (el m₁ a).sszSize = 0 → (nd m₁ a).kind = kindList → 4 ≤ scope m₁ a →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    VariableSeqState e₁ m₁ a u₁ r b s₁ 1708 → VariableSeqState e₂ m₂ a u₂ r b s₂ 1708 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

def VariableListTableAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    (el m₁ a).sszSize = 0 → (nd m₁ a).kind = kindList → 4 ≤ scope m₁ a →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    VariableSeqState e₁ m₁ a u₁ r b s₁ 1708 → VariableSeqState e₂ m₂ a u₂ r b s₂ 1708 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 2500000 in
theorem variable_list_of_table_general {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (pos : s₂.pos = s₁.pos)
    (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) (size : (el m₁ a).sszSize = 0) (kind : (nd m₁ a).kind = kindList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂)
    (L₁ : VariableSeqState e₁ m₁ a u₁ r b s₁ 1693) (L₂ : VariableSeqState e₂ m₂ a u₂ r b s₂ 1693)
    (empty : ∀ {v₁ v₂}, scope m₁ a = 0 →
      VariableSeqState e₁ m₁ a v₁ r b s₁ 1587 → VariableSeqState e₂ m₂ a v₂ r b s₂ 1587 →
      PairedRest e₁ e₂ m₁ m₂ a v₁ v₂)
    (tail : VariableListTableCoreAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, I₁⟩ := list_zero_run h₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂⟩ := list_zero_run h₂ L₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  apply paired_prefix P₁ P₂ S
  rw [A.scope] at C₂
  by_cases zero : scope m₁ a = 0
  · exact empty zero (by simpa [zero] using C₁) (by simpa [zero] using C₂)
  · obtain ⟨x₁, z₁, Q₁, B₁, J₁⟩ := list_scope_run h₁ (by simpa [zero] using C₁)
    obtain ⟨x₂, z₂, Q₂, B₂, J₂⟩ := list_scope_run h₂ (by simpa [zero] using C₂)
    have T : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl
      · simp [observe, accessList, accessOf_binRegImm, accessOf_jcc]
    apply paired_prefix Q₁ Q₂ T
    rw [A.scope] at B₂
    by_cases short : scope m₁ a < 4
    · have nvec : (nd m₁ a).kind ≠ kindVector := by rw [kind]; decide
      have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.SCOPE_TOO_SMALL := by
        unfold varTable
        rw [if_neg nvec, if_pos short]
      exact paired_refusal_any h₁ h₂ E A B₁.core B₂.core B₁.cursor B₂.cursor
        (by simpa [short] using B₁.pc) (by simpa [short] using B₂.pc) (ev_walk_tab walk₁ size (fun h => zero h.2) table)
        (by decide) i2091_l i2096_l (by decide) (by rw [offset_eq]; rfl)
    · exact tail h₁ h₂ E A pos next size kind (Nat.le_of_not_lt short) at₁ at₂ walk₁ walk₂
        (by simpa [short] using B₁) (by simpa [short] using B₂)

theorem variable_list_of_table {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0) (pos : s₂.pos = s₁.pos)
    (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) (size : (el m₁ a).sszSize = 0) (kind : (nd m₁ a).kind = kindList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂)
    (L₁ : VariableSeqState e₁ m₁ a u₁ r b s₁ 1693) (L₂ : VariableSeqState e₂ m₂ a u₂ r b s₂ 1693)
    (tail : VariableListTableAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  apply variable_list_of_table_general h₁ h₂ E A pos next size kind at₁ at₂ walk₁ walk₂ L₁ L₂
  · intro v₁ v₂ _ D₁ D₂
    exact sequence_empty_same h₁ h₂ E D₁.core D₂.core D₁.cursor D₂.cursor D₁.pc D₂.pc w₁ w₂
  · intro x₁ x₂ m' v₁ v₂ r' b' q₁ q₂ H₁ H₂ E' A' p nx hs kt hm t₁ t₂ wk₁ wk₂ B₁ B₂
    exact tail H₁ H₂ E' A' w₁ (A'.write.trans w₁) p nx hs kt hm t₁ t₂ wk₁ wk₂ B₁ B₂

end Ssz.X86_64.ssz_decode_value.DecodePub
