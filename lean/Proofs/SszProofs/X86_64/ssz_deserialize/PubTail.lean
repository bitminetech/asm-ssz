import SszProofs.X86_64.ssz_deserialize.Measure
import SszProofs.X86_64.ssz_deserialize.WriteTail
import SszProofs.X86_64.ssz_deserialize.PubFill
import SszProofs.X86_64.ssz_deserialize.PubMeasureCall
import SszProofs.X86_64.ssz_deserialize.PubHead
import SszProofs.X86_64.ssz_deserialize.Tail6

/-! Data addresses in the post-call blocks use only RSP, RBX, R12, and R14. These registers are
preserved by every post-call instruction. -/
namespace Ssz.X86_64.ssz_deserialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv ld stR zeroD)
open Ssz.X86_64.DeSer (dsr testRR subRR cmpRI movImmD jcc8 jcc32 jmp8)
open Ssz.Proofs.Reference.Frame

open Ssz.X86_64.DeSer (MVerdict)

def MeasureVerdict (m : Bytes) (a : Args) (code size : Nat) : Prop :=
  (code = 0 ∧ size < 2 ^ 64 ∧ ∃ st, measureWalk m a = .ok (st, size)) ∨
    (code ≠ 0 ∧ measureWalk m a = .error code)

private def tailRegs : List GPR := [.rsp, .rbx, .r12, .r14]

private def TailRegsEq (s t : Cpu) : Prop := ∀ g ∈ tailRegs, s.regs.get g = t.regs.get g

private structure TailInstr (i : Instr) : Prop where
  noCall : isCall i = false
  keeps : ∀ s, s.ms = none → TailRegsEq (X86.step i s) s
  accesses : ∀ s t, TailRegsEq s t → accessOf i s = accessOf i t

private theorem tail_dests {g : GPR} (hg : g ∈ tailRegs) : g ≠ .rcx ∧ g ≠ .rax := by
  simp only [tailRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide

private theorem tail_ld (dst base : GPR) (d : Val) (n : Nat) (hd : dst = .rax ∨ dst = .rcx)
    (hb : base ∈ tailRegs) : TailInstr (ld dst base d n) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold ld
    rw [movLoad_step s live]
    change (s.regs.set dst _).get g = _
    rcases hd with rfl | rfl
    · exact Regs.get_set_ne _ _ _ _ (Ne.symm (tail_dests hg).2)
    · exact Regs.get_set_ne _ _ _ _ (Ne.symm (tail_dests hg).1)
  · simp only [ld, accessOf_load, ag base hb]

private theorem tail_store (base src : GPR) (d : Val) (n : Nat) (hb : base ∈ tailRegs) :
    TailInstr (stR base src d n) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold stR
    rw [movStore_step s live]
  · simp only [stR, accessOf_store, ag base hb]

private theorem tail_test : TailInstr (testRR .rax) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold testRR
    rw [ssz_get_generalized_index.testRR_step s live]
  · simp [testRR, accessOf_binRegReg]

private theorem tail_cmp (k : Val) : TailInstr (cmpRI .rcx k) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold cmpRI
    rw [cmpRegImm_step s live]
  · simp [cmpRI, accessOf_binRegImm]

private theorem tail_endCmp : TailInstr endCmp := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold endCmp
    rw [MerkleSteps.cmpRM_step s live]
  · have e := ag .rbx (by simp [tailRegs])
    unfold endCmp
    rw [acc_cmpRM, acc_cmpRM, e]

private theorem tail_mov (v : Val) : TailInstr (movImmD v) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold movImmD
    rw [ssz_get_generalized_index.movImmD_step s live]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm (tail_dests hg).2)
  · simp [movImmD, accessOf_movImmD]

private theorem tail_sub : TailInstr (subRR .rax .r15) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold subRR
    rw [subRR_stepD s live]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm (tail_dests hg).2)
  · simp [subRR, accessOf_binRegReg]

private theorem tail_zero : TailInstr zeroD := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · unfold zeroD
    rw [zeroEax_step s live]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm (tail_dests hg).2)
  · simp [zeroD, accessOf_binRegReg]

private theorem tail_branch (d : Val) (c : Cc) : TailInstr (jcc8 c d) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · simp [jcc8, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, Cpu.halt, apply_ite]
  · simp [jcc8, accessOf_jcc]

private theorem tail_branchLong (d : Val) (c : Cc) : TailInstr (jcc32 c d) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · simp [jcc32, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, Cpu.halt, apply_ite]
  · simp [jcc32, accessOf_jcc]

private theorem tail_jump (d : Val) : TailInstr (jmp8 d) := by
  refine ⟨rfl, fun s live g hg => ?_, fun s t ag => ?_⟩
  · simp [jmp8, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, Cpu.halt, apply_ite]
  · simp [jmp8, accessOf_jmp]

private theorem tail_access_same {link₁ link₂ : Link} {s₁ s₂ f₁ f₂ : Cpu} {t₁ t₂ : List (Val × Instr)}
    (R₁ : Ssz.X86_64.Run link₁ s₁ t₁ f₁) (R₂ : Ssz.X86_64.Run link₂ s₂ t₂ f₂)
    (same : t₁.map Prod.snd = t₂.map Prod.snd)
    (valid : ∀ i ∈ t₁.map Prod.snd, TailInstr i) (regs : TailRegsEq s₁ s₂) :
    accessList (observe s₁ (t₁.map Prod.snd)) = accessList (observe s₂ (t₂.map Prod.snd)) := by
  induction R₁ generalizing s₂ t₂ with
  | nil =>
    cases R₂ with
    | nil => rfl
    | step => simp at same
  | @step s₁ i₁ t₁ out live₁ fetch₁ rest₁ ih =>
    cases R₂ with
    | nil => simp at same
    | @step s₂ i₂ t₂ out live₂ fetch₂ rest₂ =>
      change i₁ :: t₁.map Prod.snd = i₂ :: t₂.map Prod.snd at same
      obtain ⟨rfl, ts⟩ := List.cons.inj same
      have hI := valid i₁ (by simp)
      have eq : TailRegsEq (X86.step i₁ s₁) (X86.step i₁ s₂) := by
        intro g hg
        exact (hI.keeps s₁ live₁ g hg).trans ((regs g hg).trans (hI.keeps s₂ live₂ g hg).symm)
      simp only [List.map_cons, observe, accessList, List.flatMap_cons]
      rw [hI.accesses s₁ s₂ regs]
      exact congrArg (accessOf i₁ s₂ ++ ·) (ih rest₂ ts (fun x hx => valid x (by simp [hx])) eq)

private theorem err_plain (i : Instr) (hi : i ∈ errInstr) : TailInstr i := by
  simp only [errInstr, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact tail_test
  · exact tail_branchLong _ _

private theorem ok_plain (i : Instr) (hi : i ∈ okInstr) : TailInstr i := by
  simp only [okInstr, List.singleton_append, List.mem_cons] at hi
  rcases hi with rfl | hi
  · exact tail_zero
  · exact err_plain i hi

private theorem end_plain (b : Bool) (i : Instr) (hi : i ∈ Setup.endInstr b) : TailInstr i := by
  simp only [Setup.endInstr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl | rfl | rfl) | h
  · exact tail_ld _ _ _ _ (Or.inr rfl) (by simp [tailRegs])
  · exact tail_mov _
  · exact tail_endCmp
  · exact tail_branch _ _
  · cases b
    · exact err_plain i h
    · exact ok_plain i h

private theorem fixed_plain (walk : Except Nat Ssz.Reference.DState) (fin : Nat)
    (i : Instr) (hi : i ∈ fixedTailInstr walk fin) : TailInstr i := by
  cases walk with
  | error =>
    simp only [fixedTailInstr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | h
    · exact tail_test
    · exact tail_branch _ _
    · exact err_plain i h
  | ok st =>
    simp only [fixedTailInstr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | (rfl | rfl | rfl) | h
    · exact tail_test
    · exact tail_branch _ _
    · exact tail_ld _ _ _ _ (Or.inl rfl) (by simp [tailRegs])
    · exact tail_store _ _ _ _ (by simp [tailRegs])
    · exact tail_jump _
    · exact end_plain _ i h

private theorem variable_plain (walk : Except Nat Ssz.Reference.DState) (kind fin : Nat)
    (i : Instr) (hi : i ∈ variableTailInstr walk kind fin) : TailInstr i := by
  cases walk with
  | error =>
    simp only [variableTailInstr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | h
    · exact tail_test
    · exact tail_branch _ _
    · exact err_plain i h
  | ok st =>
    simp only [variableTailInstr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) | h
    · exact tail_test
    · exact tail_branch _ _
    · exact tail_ld _ _ _ _ (Or.inl rfl) (by simp [tailRegs])
    · exact tail_sub
    · exact tail_store _ _ _ _ (by simp [tailRegs])
    · exact tail_ld _ _ _ _ (Or.inr rfl) (by simp [tailRegs])
    · exact tail_cmp _
    · exact tail_branch _ _
    · split at h
      · exact ok_plain i h
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl) | h
        · exact tail_cmp _
        · exact tail_branch _ _
        · split at h
          · exact ok_plain i h
          · exact end_plain _ i h

private theorem regs_after {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    {X₁ X₂ : Address → Prop} {j form : Nat} {w₁ w₂ f₁ f₂ : Cpu}
    (c₁ : AtCall r e₁ m₁ a 0 X₁ 0 j form w₁) (c₂ : AtCall r e₂ m₂ a 0 X₂ 0 j form w₂)
    (u₁ : AfterCall r e₁ m₁ a 0 X₁ j w₁ f₁) (u₂ : AfterCall r e₂ m₂ a 0 X₂ j w₂ f₂) :
    TailRegsEq f₁ f₂ := by
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  intro g hg
  simp only [tailRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rw [u₁.rsp, u₂.rsp, sp]
  · rw [u₁.regs _ (by simp [calleeSaved]), u₂.regs _ (by simp [calleeSaved]), c₁.rbx, c₂.rbx]
  · rw [u₁.regs _ (by simp [calleeSaved]), u₂.regs _ (by simp [calleeSaved]), c₁.r12, c₂.r12, A.rootAddr h₁.desc_valid]
  · rw [u₁.regs _ (by simp [calleeSaved]), u₂.regs _ (by simp [calleeSaved]), c₁.r14, c₂.r14]

private theorem same_instr_obs {e₁ e₂ : Env} {s₁ s₂ f₁ f₂ : Cpu} {t₁ t₂ : List (Val × Instr)}
    (E : SameEnv e₁ e₂) (R₁ : Ssz.X86_64.Run e₁.link s₁ t₁ f₁) (R₂ : Ssz.X86_64.Run e₂.link s₂ t₂ f₂)
    (same : t₁.map Prod.snd = t₂.map Prod.snd)
    (valid : ∀ i ∈ t₁.map Prod.snd, TailInstr i) (regs : TailRegsEq s₁ s₂) :
    SameObs e₁ e₂ (observe s₁ (t₁.map Prod.snd)) (observe s₂ (t₂.map Prod.snd)) :=
  ssz_subtree_root.sameObs_block E rfl same.symm (fun i hi => (valid i hi).noCall)
    (by
      have eq := tail_access_same R₁ R₂ same valid regs
      rw [← same] at eq
      exact eq)

theorem err_exit_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {X₁ X₂ : Address → Prop}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    {u₁ u₂ : Cpu} {code : Nat} (hc : code ≠ 0) (fit : code < 2 ^ 64)
    (x₁ : ErrSt dsr e₁ m₁ a 0 X₁ 0x173 code u₁) (x₂ : ErrSt dsr e₂ m₂ a 0 X₂ 0x173 code u₂) :
    ∃ t₁ g₁ t₂ g₂, SPiece e₁ m₁ a u₁ g₁ t₁ 2 ∧ SPiece e₂ m₂ a u₂ g₂ t₂ 2 ∧
      DExit e₁ m₁ a X₁ g₁ code 0 ∧ DExit e₂ m₂ a X₂ g₂ code 0 ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, g₁, p₁, z₁, i₁⟩ := h₁.err_exit x₁ hc fit
  obtain ⟨t₂, g₂, p₂, z₂, i₂⟩ := h₂.err_exit x₂ hc fit
  exact ⟨_, _, _, _, p₁, p₂, z₁, z₂,
    ssz_subtree_root.sameObs_block E i₁ i₂ (fun i hi => (err_plain i hi).noCall)
      (by simp [errInstr, observe, accessList, testRR, jcc32, accessOf_binRegReg, accessOf_jcc])⟩

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {X₁ X₂ : Address → Prop}
variable (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
variable (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {w₁ w₂ f₁ f₂ : Cpu}
include h₁ h₂ E A hb₁ hb₂

theorem fix_tail_same
    (hv : (rootNode m₁ a.type).sszSize ≠ 0) (go : Setup.FixPass m₁ a)
    (c₁ : AtCall dsr e₁ m₁ a 0 X₁ 0 0x10d 0 w₁) (c₂ : AtCall dsr e₂ m₂ a 0 X₂ 0 0x10d 0 w₂)
    (u₁ : AfterCall dsr e₁ m₁ a 0 X₁ 0x10d w₁ f₁) (u₂ : AfterCall dsr e₂ m₂ a 0 X₂ 0x10d w₂ f₂) :
    ∃ t₁ g₁ t₂ g₂ n st sz, SPiece e₁ m₁ a f₁ g₁ t₁ n ∧ SPiece e₂ m₂ a f₂ g₂ t₂ n ∧
      DExit e₁ m₁ a X₁ g₁ st sz ∧ DExit e₂ m₂ a X₂ g₂ st sz ∧
      MeasureVerdict m₁ a st sz ∧ SameObs e₁ e₂ (observe f₁ (t₁.map Prod.snd)) (observe f₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, g₁, n₁, _, p₁, err₁, trailing₁, ok₁, i₁⟩ := h₁.fix_tail hb₁ c₁ u₁
  obtain ⟨t₂, g₂, n₂, _, p₂, err₂, trailing₂, ok₂, i₂⟩ := h₂.fix_tail hb₂ c₂ u₂
  have same := mwalk_same h₁ A
  have rel := h₁.measure_fixed hv go
  have node := A.rootNode h₁.desc_valid
  have views : ∃ st sz, DExit e₁ m₁ a X₁ g₁ st sz ∧ DExit e₂ m₂ a X₂ g₂ st sz ∧ MeasureVerdict m₁ a st sz := by
    rcases w : mwalk m₁ a with code | st
    · have nz := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ w
      exact ⟨code, 0, err₁ code w, err₂ code ((same.1 code).mpr w), Or.inr ⟨nz, by rw [rel, w]; rfl⟩⟩
    · obtain ⟨st₂, w₂, pos₂, _⟩ := same.2 st w
      by_cases p : st.pos = startOf m₁ a + countOf m₁ a
      · have z₂ := ok₂ st₂ w₂ (by rw [pos₂, A.start, A.count, p])
        rw [node] at z₂
        exact ⟨0, (rootNode m₁ a.type).memSize, ok₁ st w p, z₂,
          Or.inl ⟨rfl, h₁.mem_lt, st, by simp [rel, w, p, Except.bind]⟩⟩
      · exact ⟨6, 0, trailing₁ st w p, trailing₂ st₂ w₂ (by rwa [pos₂, A.start, A.count]),
          Or.inr ⟨by decide, by simp [rel, w, p, Except.bind, Status.TRAILING_BYTES]⟩⟩
  obtain ⟨st, sz, z₁, z₂, decision⟩ := views
  have instrs : t₁.map Prod.snd = t₂.map Prod.snd := by
    rw [i₁, i₂, A.start, A.count]
    rcases w : mwalk m₁ a with code | st
    · rw [(same.1 code).mpr w]
    · obtain ⟨st₂, w₂, pos₂, _⟩ := same.2 st w
      rw [w₂]
      simp [fixedTailInstr, pos₂]
  have nEq : n₁ = n₂ := by
    rw [← p₁.len, ← p₂.len, ← List.length_map (f := Prod.snd) (as := t₁),
      ← List.length_map (f := Prod.snd) (as := t₂), instrs]
  exact ⟨_, _, _, _, n₁, st, sz, p₁, nEq.symm ▸ p₂, z₁, z₂, decision,
    same_instr_obs E p₁.run p₂.run instrs (by rw [i₁]; exact fixed_plain _ _) (regs_after h₁ E A c₁ c₂ u₁ u₂)⟩

theorem var_tail_same
    (hv : (rootNode m₁ a.type).sszSize = 0)
    (c₁ : AtCall dsr e₁ m₁ a 0 X₁ 0 0x13a 2 w₁) (c₂ : AtCall dsr e₂ m₂ a 0 X₂ 0 0x13a 2 w₂)
    (u₁ : AfterCall dsr e₁ m₁ a 0 X₁ 0x13a w₁ f₁) (u₂ : AfterCall dsr e₂ m₂ a 0 X₂ 0x13a w₂ f₂) :
    ∃ t₁ g₁ t₂ g₂ n st sz, SPiece e₁ m₁ a f₁ g₁ t₁ n ∧ SPiece e₂ m₂ a f₂ g₂ t₂ n ∧
      DExit e₁ m₁ a X₁ g₁ st sz ∧ DExit e₂ m₂ a X₂ g₂ st sz ∧
      MeasureVerdict m₁ a st sz ∧ SameObs e₁ e₂ (observe f₁ (t₁.map Prod.snd)) (observe f₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, g₁, n₁, _, p₁, err₁, short₁, trailing₁, ok₁, i₁⟩ := h₁.var_tail hb₁ c₁ u₁
  obtain ⟨t₂, g₂, n₂, _, p₂, err₂, short₂, trailing₂, ok₂, i₂⟩ := h₂.var_tail hb₂ c₂ u₂
  have same := mwalk_same h₁ A
  have rel := h₁.measure_variable hv
  have node := A.rootNode h₁.desc_valid
  have views : ∃ st sz, DExit e₁ m₁ a X₁ g₁ st sz ∧ DExit e₂ m₂ a X₂ g₂ st sz ∧ MeasureVerdict m₁ a st sz := by
    rcases w : mwalk m₁ a with code | st
    · have nz := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ w
      exact ⟨code, 0, err₁ code w, err₂ code ((same.1 code).mpr w), Or.inr ⟨nz, by rw [rel, w]; rfl⟩⟩
    · obtain ⟨st₂, w₂, pos₂, next₂⟩ := same.2 st w
      have bv := u₁.ver
      rw [w] at bv
      unfold MVerdict at bv
      have size64 := bv.2.2.1
      by_cases k : (rootNode m₁ a.type).kind = kindByteList ∨ (rootNode m₁ a.type).kind = kindBitList
      · have z₂ := short₂ st₂ w₂ (by rwa [node])
        rw [next₂] at z₂
        exact ⟨0, st.next, short₁ st w k, z₂,
          Or.inl ⟨rfl, size64, st, by simp [rel, w, k, Except.bind]⟩⟩
      · have k₂ : ¬((rootNode m₂ a.type).kind = kindByteList ∨ (rootNode m₂ a.type).kind = kindBitList) := by rwa [node]
        by_cases p : st.pos = startOf m₁ a + countOf m₁ a
        · have z₂ := ok₂ st₂ w₂ k₂ (by rw [pos₂, A.start, A.count, p])
          rw [next₂] at z₂
          exact ⟨0, st.next, ok₁ st w k p, z₂,
            Or.inl ⟨rfl, size64, st, by simp [rel, w, k, p, Except.bind]⟩⟩
        · exact ⟨6, 0, trailing₁ st w k p, trailing₂ st₂ w₂ k₂ (by rwa [pos₂, A.start, A.count]),
            Or.inr ⟨by decide, by simp [rel, w, k, p, Except.bind, Status.TRAILING_BYTES]⟩⟩
  obtain ⟨st, sz, z₁, z₂, decision⟩ := views
  have instrs : t₁.map Prod.snd = t₂.map Prod.snd := by
    rw [i₁, i₂, A.start, A.count, node]
    rcases w : mwalk m₁ a with code | st
    · rw [(same.1 code).mpr w]
    · obtain ⟨st₂, w₂, pos₂, _⟩ := same.2 st w
      rw [w₂]
      simp [variableTailInstr, pos₂]
  have nEq : n₁ = n₂ := by
    rw [← p₁.len, ← p₂.len, ← List.length_map (f := Prod.snd) (as := t₁),
      ← List.length_map (f := Prod.snd) (as := t₂), instrs]
  exact ⟨_, _, _, _, n₁, st, sz, p₁, nEq.symm ▸ p₂, z₁, z₂, decision,
    same_instr_obs E p₁.run p₂.run instrs (by rw [i₁]; exact variable_plain _ _ _) (regs_after h₁ E A c₁ c₂ u₁ u₂)⟩

end

private theorem writeDonePlain (i : Instr) (hi : i ∈ writeDoneInstr) : TailInstr i := by
  simp only [writeDoneInstr, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact tail_zero
  · exact tail_jump _

private theorem writeTrailingPlain (i : Instr) (hi : i ∈ writeTrailingInstr) : TailInstr i := by
  simp only [writeTrailingInstr, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact tail_ld _ _ _ _ (Or.inr rfl) (by simp [tailRegs])
  · exact tail_mov _
  · exact tail_endCmp
  · exact tail_branch _ _

private theorem writeFixedPlain (i : Instr) (hi : i ∈ writeFixedTailInstr) : TailInstr i := by
  simp only [writeFixedTailInstr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((rfl | rfl | rfl | rfl | rfl) | h) | h
  · exact tail_test
  · exact tail_branch _ _
  · exact tail_ld _ _ _ _ (Or.inl rfl) (by simp [tailRegs])
  · exact tail_store _ _ _ _ (by simp [tailRegs])
  · exact tail_jump _
  · exact writeTrailingPlain i h
  · exact writeDonePlain i h

private theorem writeVarPlain (kind : Nat) (i : Instr) (hi : i ∈ writeVarTailInstr kind) : TailInstr i := by
  simp only [writeVarTailInstr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h) | h
  · exact tail_test
  · exact tail_branch _ _
  · exact tail_ld _ _ _ _ (Or.inl rfl) (by simp [tailRegs])
  · exact tail_sub
  · exact tail_store _ _ _ _ (by simp [tailRegs])
  · exact tail_ld _ _ _ _ (Or.inr rfl) (by simp [tailRegs])
  · exact tail_cmp _
  · exact tail_branch _ _
  · split at h
    · exact (List.not_mem_nil h).elim
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl) | h
      · exact tail_cmp _
      · exact tail_branch _ _
      · split at h
        · exact (List.not_mem_nil h).elim
        · exact writeTrailingPlain i h
  · exact writeDonePlain i h

private theorem writerRegs {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    {X₁ X₂ : Address → Prop} {j form size : Nat} {dc : Val} {w₁ w₂ f₁ f₂ : Cpu}
    (c₁ : AtCall r e₁ m₁ a 1 X₁ a.value j form w₁) (c₂ : AtCall r e₂ m₂ a 1 X₂ a.value j form w₂)
    {st₁ st₂ : Ssz.Reference.DState}
    (u₁ : WriteReturned r e₁ m₁ a X₁ j size dc w₁ f₁ st₁)
    (u₂ : WriteReturned r e₂ m₂ a X₂ j size dc w₂ f₂ st₂) :
    TailRegsEq f₁ f₂ := by
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  intro g hg
  simp only [tailRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rw [u₁.rsp, u₂.rsp, sp]
  · rw [u₁.regs _ (by simp [calleeSaved]), u₂.regs _ (by simp [calleeSaved]), c₁.rbx, c₂.rbx]
  · rw [u₁.regs _ (by simp [calleeSaved]), u₂.regs _ (by simp [calleeSaved]), c₁.r12, c₂.r12, A.rootAddr h₁.desc_valid]
  · rw [u₁.regs _ (by simp [calleeSaved]), u₂.regs _ (by simp [calleeSaved]), c₁.r14, c₂.r14]

section
open Ssz.Reference (DState)
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {X₁ X₂ : Address → Prop}
variable (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
variable (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {w₁ w₂ f₁ f₂ : Cpu} {st₁ st₂ : DState} {size : Nat}
include h₁ h₂ E A hb₁ hb₂

theorem writeFixedSame
    (hv₁ : (rootNode m₁ a.type).sszSize ≠ 0) (hv₂ : (rootNode m₂ a.type).sszSize ≠ 0)
    (c₁ : AtCall dsr e₁ m₁ a 1 X₁ a.value 0x254 0 w₁) (c₂ : AtCall dsr e₂ m₂ a 1 X₂ a.value 0x254 0 w₂)
    (u₁ : WriteReturned dsr e₁ m₁ a X₁ 0x254 size 0xfffffffffffff387 w₁ f₁ st₁)
    (u₂ : WriteReturned dsr e₂ m₂ a X₂ 0x254 size 0xfffffffffffff387 w₂ f₂ st₂)
    (end₁ : st₁.pos = startOf m₁ a + countOf m₁ a) (end₂ : st₂.pos = startOf m₂ a + countOf m₂ a) :
    ∃ t₁ g₁ t₂ g₂, PairPiece e₁ e₂ m₁ m₂ a f₁ f₂ g₁ g₂ t₁ t₂ ∧ Exit e₁ 0x2c1 g₁ ∧ Exit e₂ 0x2c1 g₂ := by
  obtain ⟨t₁, g₁, p₁, x₁, _, _, i₁⟩ := h₁.writeFixedTailObserved hb₁ hv₁ c₁ u₁ end₁
  obtain ⟨t₂, g₂, p₂, x₂, _, _, i₂⟩ := h₂.writeFixedTailObserved hb₂ hv₂ c₂ u₂ end₂
  have obs := same_instr_obs E p₁.run p₂.run (i₁.trans i₂.symm) (by rw [i₁]; exact writeFixedPlain)
    (writerRegs h₁ E A c₁ c₂ u₁ u₂)
  exact ⟨t₁, g₁, t₂, g₂, ⟨11, p₁, p₂, obs⟩, x₁, x₂⟩

theorem writeVariableSame
    (hv₁ : (rootNode m₁ a.type).sszSize = 0) (hv₂ : (rootNode m₂ a.type).sszSize = 0)
    (c₁ : AtCall dsr e₁ m₁ a 1 X₁ a.value 0x281 2 w₁) (c₂ : AtCall dsr e₂ m₂ a 1 X₂ a.value 0x281 2 w₂)
    (u₁ : WriteReturned dsr e₁ m₁ a X₁ 0x281 size 0xfffffffffffff35a w₁ f₁ st₁)
    (u₂ : WriteReturned dsr e₂ m₂ a X₂ 0x281 size 0xfffffffffffff35a w₂ f₂ st₂)
    (end₁ : ((rootNode m₁ a.type).kind ≠ kindByteList ∧ (rootNode m₁ a.type).kind ≠ kindBitList) →
      st₁.pos = startOf m₁ a + countOf m₁ a)
    (end₂ : ((rootNode m₂ a.type).kind ≠ kindByteList ∧ (rootNode m₂ a.type).kind ≠ kindBitList) →
      st₂.pos = startOf m₂ a + countOf m₂ a) :
    ∃ t₁ g₁ t₂ g₂, PairPiece e₁ e₂ m₁ m₂ a f₁ f₂ g₁ g₂ t₁ t₂ ∧ Exit e₁ 0x2c1 g₁ ∧ Exit e₂ 0x2c1 g₂ := by
  obtain ⟨t₁, g₁, n₁, _, p₁, x₁, _, _, i₁⟩ := h₁.writeVariableTailObserved hb₁ hv₁ c₁ u₁ end₁
  obtain ⟨t₂, g₂, n₂, _, p₂, x₂, _, _, i₂⟩ := h₂.writeVariableTailObserved hb₂ hv₂ c₂ u₂ end₂
  rw [A.rootNode h₁.desc_valid] at i₂
  have eq := i₁.trans i₂.symm
  have obs := same_instr_obs E p₁.run p₂.run eq (by rw [i₁]; exact writeVarPlain _)
    (writerRegs h₁ E A c₁ c₂ u₁ u₂)
  have len : t₁.length = t₂.length := by
    rw [← List.length_map (f := Prod.snd) (as := t₁), ← List.length_map (f := Prod.snd) (as := t₂), eq]
  exact ⟨t₁, g₁, t₂, g₂, PairPiece.of_same p₁ p₂ obs len, x₁, x₂⟩

end

end Ssz.X86_64.ssz_deserialize
