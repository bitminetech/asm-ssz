import SszProofs.X86_64.ssz_decode_value.DecodePubPartHead
import SszProofs.X86_64.ssz_decode_value.DecodePubCall
import SszProofs.X86_64.ssz_decode_value.PathD6

/-! A container part prepares the same nested slot and calls the same child in both runs. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

theorem container_return {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {f : Cpu}
    (C : Core e m a f) (pc : f.rip = pcOf dv e.link 447) :
    ∃ t v, DPiece e m a f v t 2 ∧ Core e m a v ∧ v.mem = f.mem ∧ v.regs = f.regs ∧
      v.rip = pcOf dv e.link (if f.regs.get .rax = 0 then 456 else 2131) ∧ t.map Prod.snd = [i447, i450] := by
  obtain ⟨t, v, p, c, mem, regs, dest, code⟩ := compare_dispatch h C i447_l pc rfl rfl
    (accessOf_binRegReg f 3 .test .q .rax .rax)
    (ssz_get_generalized_index.testRR_step f C.fr.live .rax 3)
    i450_l (T := 2131) (by decide) (by rw [offset_eq]; rfl)
  rw [ssz_get_generalized_index.ne_logic] at dest
  refine ⟨_, _, p, c, mem, regs, ?_, code⟩
  by_cases z : f.regs.get .rax = 0 <;> simpa [z] using dest

private theorem finish_container {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {call f v : Cpu} {r : DState}
    (ac : AfterCall e m a call f 442 (nodeIndex m a) (tC m a) (scope m a) (st0 m a))
    (c : Core e m a v) (mem : v.mem = f.mem) (pc : v.rip = pcOf dv e.link 456)
    (l48 : call.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a))
    (cur : CurAt e m a f r) (mode : ctxWrite m a.ctx = 0) :
    ∃ tr z, DPiece e m a v z tr 5 ∧ Core e m a z ∧ z.rip = pcOf dv e.link 1994 ∧ CurAt e m a z r ∧
      tr.map Prod.snd = [i456, i461, i467, i472, i487] ∧
      accessList (observe v (tr.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩] := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have local48 : v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a) := by
    rw [mem, ← l48]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    apply ac.frame
    · exact h.stack_nat _ (by omega) (by omega)
    · rw [h.sp_toNat, toNat_ofNat_lt (by omega)]
      omega
  obtain ⟨x, w, P, live, ip, memory, regs, _, _, flag, code, access⟩ :=
    h.d_pre_observed c (CurAt.same cur mem) pc local48
  have core := Core.same c memory live (by rw [P.run.df]; exact c.fr.df)
    (regs _ (by decide) (by decide)) (regs _ (by decide) (by decide))
    (regs _ (by decide) (by decide)) (regs _ (by decide) (by decide))
  have hold : Cc.e.eval w.flags = true := by rw [flag, mode]; rfl
  have q1 := jcc_taken_piece (m := m) (a := a) 472 .e 0xd#64 2 i472_l 487 (by decide) (by rw [offset_eq]; rfl)
    w ip live core.fr.text hold (by rw [core.fr.rsp]; exact h.dsp) h.adm.valid
  have q2 := jmp_piece (m := m) (a := a) 487 0x5de#64 5 i487_l 1994 (by decide) (by rw [offset_eq]; rfl)
    {w with rip := pcOf dv e.link 487} rfl live core.fr.text
    (by show (e.cpu.regs.get .rsp + 8 - w.regs.get .rsp).toNat ≤ e.bound; rw [core.fr.rsp]; exact h.dsp) h.adm.valid
  have Q := q1.append q2
  have last := Core.same core (v := {w with rip := pcOf dv e.link 1994}) rfl live core.fr.df rfl rfl rfl rfl
  refine ⟨_, _, P.append Q, last, rfl, CurAt.same (CurAt.same cur mem) memory, ?_, ?_⟩
  · rw [List.map_append, code]
    rfl
  · have empty : accessList (observe w [i472, i487]) = [] := by
      simp [observe, accessList, accessOf_jcc, accessOf_jmp]
    simpa only [List.append_nil] using piece_access_append P Q access empty

set_option maxHeartbeats 5500000 in
theorem part_container_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (L₁ : PartHead e₁ m₁ a u₁ r b s₁) (L₂ : PartHead e₂ m₂ a u₂ r b s₂)
    (kind₁ : (nd m₁ a).kind = kindContainer) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₂ : (nd m₂ a).kind = kindContainer := by rwa [node]
  have ⟨place₁, fixed₁, Z₁⟩ : (slotRef m₁ a).form = formPlace ∧ (nd m₁ a).sszSize = 0 ∧ s₁ = st0 m₁ a := by
    rcases L₁.atPart with ⟨_, diff, _, _, _⟩ | ⟨p, f, _, _, eq⟩
    · exact (diff kind₁).elim
    · exact ⟨p, f, eq⟩
  have ⟨place₂, fixed₂, Z₂⟩ : (slotRef m₂ a).form = formPlace ∧ (nd m₂ a).sszSize = 0 ∧ s₂ = st0 m₂ a := by
    rcases L₂.atPart with ⟨_, diff, _, _, _⟩ | ⟨p, f, _, _, eq⟩
    · exact (diff kind₂).elim
    · exact ⟨p, f, eq⟩
  subst s₁ s₂
  have top₁ := top_cont place₁ fixed₁ kind₁
  have top₂ := top_cont place₂ fixed₂ kind₂
  have pc₁ : u₁.rip = pcOf dv e₁.link 398 := by simpa [partTarget, kind₁] using L₁.pc
  have pc₂ : u₂.rip = pcOf dv e₂.link 398 := by simpa [partTarget, kind₂] using L₂.pc
  obtain ⟨t₁, v₁, P₁, C₁, l₁, _, _, i₁, a₁⟩ := h₁.d_setup_observed h₁.regionOffStack L₁.core pc₁ L₁.cursor L₁.scope top₁
  obtain ⟨t₂, v₂, P₂, C₂, l₂, _, _, i₂, a₂⟩ := h₂.d_setup_observed h₂.regionOffStack L₂.core pc₂ L₂.cursor L₂.scope top₂
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have start : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂, sp]
  obtain ⟨tr₁, f₁, n₁, Q₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack ih₁
    (K := 2 ^ (72 * rank m₁ a)) (fun _ _ less => stepBound_child less) (J := 442) (Or.inr (Or.inl rfl))
    C₁ (childIn_cont place₁ fixed₁ kind₁)
  obtain ⟨tr₂, f₂, n₂, Q₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack ih₂
    (K := 2 ^ (72 * rank m₂ a)) (fun _ _ less => stepBound_child less) (J := 442) (Or.inr (Or.inl rfl))
    C₂ (childIn_cont place₂ fixed₂ kind₂)
  have jEq : nodeIndex m₂ a = nodeIndex m₁ a := A.nodeIndex h₁.entry
  have tEq : tC m₂ a = tC m₁ a := by
    change (⟨next m₂ a, next m₂ a, formNested⟩ : SlotRef) = ⟨next m₁ a, next m₁ a, formNested⟩
    rw [A.cursorNext place₁]
  have C₂' : CallAt e₂ m₂ a v₂ 442 (nodeIndex m₂ a) (tC m₂ a) (scope m₂ a) (st0 m₂ a) := C₂
  rw [jEq, tEq, A.scope] at C₂'
  rw [jEq] at O₂
  have nextEq : (tC m₁ a).form = formPlace → (st0 m₂ a).next % 2 ^ 64 = (st0 m₁ a).next % 2 ^ 64 := by
    intro _
    change next m₂ a % 2 ^ 64 = next m₁ a % 2 ^ 64
    rw [A.cursorNext place₁]
  have noWrite₁ : writes m₁ a = false := by simp [writes, mode₁]
  have noWrite₂ : writes m₂ a = false := by simp [writes, mode₂]
  obtain ⟨call, length⟩ := self_call_same h₁ h₂ E A traceIH (J := 442) (Or.inr (Or.inl rfl))
    mode₁ mode₂ C₁ C₂' A.cursorPos nextEq O₁ O₂
  obtain ⟨status, _⟩ := self_call_results_same h₁ h₂ E A ih₁ ih₂ noWrite₁ noWrite₂ C₁ C₂'
    A.cursorPos nextEq O₁ O₂
  have nEq : n₁ = n₂ := by rwa [Q₁.len, Q₂.len] at length
  have left := P₁.append Q₁
  have right := P₂.append (nEq.symm ▸ Q₂)
  have H := SameObs.run_app P₁.run P₂.run start call
  obtain ⟨post₁, x₁, R₁, c₁, m₁', g₁, r₁, i₁'⟩ := container_return h₁ AC₁.core AC₁.rip
  obtain ⟨post₂, x₂, R₂, c₂, m₂', g₂, r₂, i₂'⟩ := container_return h₂ AC₂.core AC₂.rip
  have ret : SameObs e₁ e₂ (observe f₁ (post₁.map Prod.snd)) (observe f₂ (post₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E i₁' i₂' ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have before₁ := left.append R₁
  have before₂ := right.append R₂
  have O := SameObs.run_app left.run right.run H ret
  have res₁ := AC₁.res
  have res₂ := AC₂.res
  cases K₁ : kid m₁ a (nodeIndex m₁ a) (tC m₁ a) (scope m₁ a) (st0 m₁ a) with
  | error err =>
    rw [K₁] at res₁
    obtain ⟨ax₁, fit₁, keep₁⟩ := res₁
    have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₁ a _ _ _ _ err h₁.entry top₁ K₁).1
    have axNe : f₁.regs.get .rax ≠ 0 := by
      rw [ax₁]
      exact fun eq => nz ((nv_eq_lit fit₁ (by decide)).mp eq)
    have axNe₂ : f₂.regs.get .rax ≠ 0 := status ▸ axNe
    rw [if_neg axNe] at r₁
    rw [if_neg axNe₂] at r₂
    cases K₂ : kid m₂ a (nodeIndex m₂ a) (tC m₂ a) (scope m₂ a) (st0 m₂ a) with
    | error err₂ =>
      rw [K₂] at res₂
      obtain ⟨ax₂, fit₂, keep₂⟩ := res₂
      have eq : err₂ = err := (nv_eq_lit fit₂ fit₁).mp (ax₂.symm.trans (status.symm.trans ax₁))
      subst err₂
      have keep₁' : KeepM e₁ m₁ a x₁.mem := by rw [m₁']; exact keep₁ noWrite₁
      have keep₂' : KeepM e₂ m₂ a x₂.mem := by rw [m₂']; exact keep₂ noWrite₂
      exact ⟨_, _, _, _, _, before₁, before₂, BodyEnd.refusal c₁.fr c₂.fr r₁ r₂ keep₁' keep₂' fit₁
        (by rw [g₁, ax₁]) (by rw [g₂, ax₂]) (walk_cont_err place₁ fixed₁ kind₁ K₁)
        (walk_cont_err place₂ fixed₂ kind₂ K₂), O⟩
    | ok value => rw [K₂] at res₂; exact absurd res₂.1 axNe₂
  | ok value =>
    rw [K₁] at res₁
    obtain ⟨ax₁, cu₁⟩ := res₁
    have ax₂ : f₂.regs.get .rax = 0 := status.symm.trans ax₁
    rw [if_pos ax₁] at r₁
    rw [if_pos ax₂] at r₂
    cases K₂ : kid m₂ a (nodeIndex m₂ a) (tC m₂ a) (scope m₂ a) (st0 m₂ a) with
    | error err =>
      rw [K₂] at res₂
      obtain ⟨ax, fit, _⟩ := res₂
      have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₂ a _ _ _ _ err h₂.entry top₂ K₂).1
      exact absurd ((nv_eq_lit fit (by decide)).mp (ax.symm.trans ax₂)) nz
    | ok value₂ =>
      rw [K₂] at res₂
      obtain ⟨_, cu₂⟩ := res₂
      obtain ⟨y₁, z₁, S₁, core₁, pc₁', cur₁, code₁, access₁⟩ := finish_container h₁ AC₁ c₁ m₁' r₁ l₁ cu₁ mode₁
      obtain ⟨y₂, z₂, S₂, core₂, pc₂', cur₂, code₂, access₂⟩ := finish_container h₂ AC₂ c₂ m₂' r₂ l₂ cu₂ mode₂
      have T : SameObs e₁ e₂ (observe x₁ (y₁.map Prod.snd)) (observe x₂ (y₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := x₁) (s₂ := x₂) E code₁ code₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
        · rw [code₁] at access₁
          rw [code₂] at access₂
          rw [access₁, access₂, sp]
      exact ⟨_, _, _, _, _, before₁.append S₁, before₂.append S₂,
        BodyEnd.success core₁ core₂ pc₁' pc₂' cur₁ cur₂, SameObs.run_app before₁.run before₂.run O T⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
