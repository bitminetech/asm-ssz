import SszProofs.X86_64.ssz_get_generalized_index.Final

/-! The whole run of `ssz_get_generalized_index`: ENTER, the set-up, the loop, the
exit, LEAVE and `ret`. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

theorem leaf_err (D : Descriptor) (st : GState) (n : TypeNode) (s c : Nat) (h : gindexLeaf D st n s = .error c) :
    c ≤ 23 := by
  unfold gindexLeaf at h
  split_ifs at h <;> first | (cases h; decide) | cases h

theorem step_err (D : Descriptor) (st : GState) (s : Nat) (l : Bool) (c : Nat) (h : asmStep D st s l = .fail c) :
    c ≤ 23 := by
  revert h
  dsimp only [asmStep]
  generalize nodeRec D st.node = n
  generalize hL : gindexLeaf D st n s = L
  intro h
  cases L with
  | error c' =>
    split_ifs at h <;> (try simp only at h) <;>
      first | (simp only [GOut.fail.injEq] at h; subst h; decide) |
        (simp only [GOut.fail.injEq] at h; subst h; exact leaf_err D st n s _ hL) | cases h
  | ok v =>
    obtain ⟨leaf, nx, pk⟩ := v
    split_ifs at h <;> (try simp only at h) <;> first | (simp only [GOut.fail.injEq] at h; subst h; decide) | cases h

theorem run_err (D : Descriptor) : ∀ (l : List Nat) (st : GState) (c : Nat), asmRun D st l = .error c → c ≤ 23
  | [], _, _, h => by simp [asmRun] at h
  | s :: rest, st, c, h => by
    unfold asmRun at h
    revert h
    have := step_err D st s rest.isEmpty
    generalize asmStep D st s rest.isEmpty = o at this
    cases o with
    | next st' => exact run_err D rest st' c
    | stop st' => intro h; cases h
    | fail c' => intro h; cases h; exact this _ rfl

theorem status_lt (r : Except Nat GState) (D : Descriptor) (st : GState) (l : List Nat) (hr : r = asmRun D st l) :
    status r < 2 ^ 64 := by
  cases r with
  | error c => have := run_err D l st c hr.symm; simp only [status]; omega
  | ok st' => simp only [status]; split <;> decide

attribute [local irreducible] asmRun asmStep walkAcc walkLen exitAcc exitLen status LoopOut

/-- The steps of the path, as the loop reads them. -/
abbrev stepsOf (m : Bytes) (a : Args) : List Nat := (List.range (cnt m a)).map (stepAt m a)

/-- The asm walk's run from the start state. -/
abbrev runOf (m : Bytes) (a : Args) : Except Nat GState := asmRun (dOf m a) (st0 (dOf m a)) (stepsOf m a)

/-- Every data access of the run, in order. -/
def allAcc (e : Env) (m : Bytes) (a : Args) : List DataAccess :=
  enterAcc (e.cpu.regs.get .rsp).toNat ++ initAcc (sp e) a.type a.path ++
    walkAcc (sp e) (stepsBase m a) (dOf m a) 0 (st0 (dOf m a)) (stepsOf m a) ++
    exitAcc (sp e) a.gindex (runOf m a) ++ leaveAcc (sp e) ++ [⟨false, e.cpu.regs.get .rsp, 8⟩]

def allLen (m : Bytes) (a : Args) : Nat :=
  7 + 15 + walkLen (dOf m a) (st0 (dOf m a)) (stepsOf m a) + exitLen (runOf m a) + 7 + 1

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option linter.constructorNameAsVariable false in
theorem whole : ∃ trace f, Ssz.X86_64.Run e.link e.cpu trace f ∧ closes 0 trace = true ∧
    accessList (observe e.cpu (trace.map Prod.snd)) = allAcc e m a ∧ trace.length = allLen m a ∧
    (∀ x ∈ observe e.cpu (trace.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 96) ∧
    (∀ x ∈ trace, isCall x.2 = false) ∧
    (f.regs.get .rax).toNat = status (runOf m a) ∧
    (∀ p, ¬stack e p → ¬Within a.gindex 8 p → f.mem.read p = m p) ∧
    (∀ st, runOf m a = .ok st → st.over = false → u64At f.mem.read a.gindex = st.index) ∧
    Returned e f := by
  have room := h.room
  obtain ⟨tr1, T, p1, l1, rp1, rsp1, oth1, m1⟩ := seg_enter h
  obtain ⟨tr2, I, p2, hd2⟩ := seg_init h l1 rp1 rsp1 oth1 m1
  have hw : WalkOk (dOf m a) (st0 (dOf m a)) := ⟨h.dvalid.2.2.2.2.2.2.2.1, show (1 : Nat) < 2 ^ 64 by decide, fun _ => le_refl 1⟩
  obtain ⟨tr3, L, p3, lo⟩ := loop h (stepsOf m a) 0 (st0 (dOf m a)) I hd2 hw (Nat.zero_le _) List.drop_zero.symm
  obtain ⟨tr4, U, p4, l4, rp4, rsp4, rax4, tx4, sl4, dat4, res4⟩ := seg_exit h (r := runOf m a) (t := L) lo
  obtain ⟨tr5, W, p5, l5, rp5, rsp5, m5, rax5, tx5, ret5, sv5⟩ := seg_tail h l4 rp4 rsp4 tx4 sl4
  have P := (((p1.append p2).append p3).append p4).append p5
  have rr : Ssz.X86_64.Run e.link W [(W.rip, retI)] (X86.step retI W) :=
    one_run e.link 694 retI ret_listed W rp5 l5 tx5
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ [(W.rip, retI)], X86.step retI W, P.run.append rr, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [closes_plain 0 _ _ P.plain]; rfl
  · have obs : observe e.cpu ((tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ [(W.rip, retI)]).map Prod.snd) =
        observe e.cpu ((tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5).map Prod.snd) ++ [(W, retI)] := by
      rw [List.map_append, observe_append, Run.final P.run]; rfl
    rw [obs, accessList_append, P.acc]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [retI, accessOf_ret, rsp5]
    simp [allAcc, List.append_assoc]
  · simp only [List.length_append, P.len, List.length_singleton, allLen]
  · have obs : observe e.cpu ((tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ [(W.rip, retI)]).map Prod.snd) =
        observe e.cpu ((tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5).map Prod.snd) ++ [(W, retI)] := by
      rw [List.map_append, observe_append, Run.final P.run]; rfl
    rw [obs]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact P.depth x hx
    · simp only [List.mem_singleton] at hx; subst hx
      rw [rsp5]
      have := (e.cpu.regs.get .rsp).isLt
      rw [BitVec.toNat_sub, BitVec.toNat_add, show (8 : Val).toNat = 8 from rfl]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (P.plain x hx).2
    · simp only [List.mem_singleton] at hx; subst hx; rfl
  · rw [ret5]; simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rax)]
    rw [rax5, rax4, nv_toNat (status_lt _ _ _ _ rfl)]
  · intro p ns nw; rw [ret5]; simp only []; rw [m5]; exact dat4 p ns nw
  · intro st hst hov; rw [ret5]; simp only []; rw [m5]; exact res4 st hst hov
  · refine ⟨by rw [ret5], by rw [ret5]; simp, ?_, ((P.run.append rr).df).trans h.adm.direction⟩
    rw [ret5]
    intro g hg
    have ne : GPR.rsp ≠ g := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [Regs.get_set_ne _ _ _ _ ne]
    exact sv5 g hg

end

end Ssz.X86_64.ssz_get_generalized_index
