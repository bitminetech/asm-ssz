import SszProofs.X86_64.ssz_decode_value.PathA4
import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceEmptyWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceEmpty
import SszProofs.X86_64.ssz_decode_value.PathE14

/-! A fixed sequence checks public scope, divisibility, and the descriptor's element limit. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (zeroD_step testRR_step e_logic ne_logic)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

private theorem sequence_scope {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : SequenceHead e m a u r b s 1390) :
    ∃ t v, DPiece e m a u v t 2 ∧ SequenceHead e m a v r b s (if scope m a = 0 then 1587 else 1399) ∧
      t.map Prod.snd = [i1390, i1393] := by
  obtain ⟨t, v, P, C, M, regs, ip, I⟩ := compare_dispatch h L.core i1390_l L.pc rfl rfl
    (accessOf_binRegReg u 3 .test .q .rbp .rbp) (testRR_step u L.core.fr.live .rbp 3)
    i1393_l (T := 1587) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.e.eval (Flags.logic .q (u.regs.get .rbp) (u.oracle.bits u.oracle.cursor) u.flags) =
      decide (scope m a = 0) := by
    rw [e_logic, L.scope]
    exact decide_eq_decide.mpr (nvz (sc_lt m a))
  rw [flag] at ip
  exact ⟨_, _, P, ⟨C, by simpa using ip, CurAt.same L.cursor M, L.kind, L.element,
    by rw [regs, L.dest], by rw [regs, L.base], by rw [regs, L.scope], by rw [regs, L.nodeAddr],
    by rw [regs, L.elementSize], by rw [M, L.localElement]⟩, I⟩

structure SequenceCount (e : Env) (m : Bytes) (a : Args) (v : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  core : Core e m a v
  pc : v.rip = pcOf dv e.link j
  cursor : CurAt e m a v s
  dest : v.regs.get .r14 = nv r
  base : v.regs.get .r15 = nv b
  count : v.regs.get .rax = nv (cnt m a)
  elementSize : v.regs.get .rcx = nv (el m a).sszSize
  localElement : v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv ((D m a).nodeAddr (nd m a).element)

set_option maxHeartbeats 2500000 in
private theorem sequence_div {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : SequenceHead e m a u r b s 1399) (element : (el m a).sszSize ≠ 0) :
    ∃ t v, DPiece e m a u v t 5 ∧
      SequenceCount e m a v r b s (if scope m a % (el m a).sszSize = 0 then 1416 else 2084) ∧
      t.map Prod.snd = [i1399, i1402, i1404, i1407, i1410] ∧ accessList (observe u (t.map Prod.snd)) = [] := by
  have mv := movReg_step u L.core.fr.live .rax .rbp 3
  obtain ⟨t₁, v₁, P₁, C₁, M₁, pc₁, R₁, _⟩ := h.pa_regstep L.core i1399_l L.pc rfl rfl
    (accessOf_movReg u 3 .rax .rbp) (len := 3) (dst := .rax) (by decide)
    (by rw [mv]) (by rw [mv]; show u.rip + _ = _; rw [L.pc, pcOf_next])
    (by rw [mv]) (by rw [mv]; exact L.core.fr.live)
  have I₁ := mapped_one P₁ L.core L.pc i1399_l
  have z := zeroD_step v₁ C₁.fr.live .rdx 2
  have access₂ : accessOf i1402 v₁ = [] := by
    simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨t₂, v₂, P₂, C₂, M₂, pc₂, R₂, _⟩ := h.pa_regstep C₁ i1402_l pc₁ rfl rfl access₂
    (len := 2) (dst := .rdx) (by decide)
    (by rw [z]) (by rw [z]; show v₁.rip + _ = _; rw [pc₁, pcOf_next])
    (by rw [z]) (by rw [z]; exact C₁.fr.live)
  have I₂ := mapped_one P₂ C₁ pc₁ i1402_l
  have fit : (el m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have cx : v₂.regs.get .rcx = nv (el m a).sszSize := by
    rw [R₂, Regs.get_set_ne _ _ _ _ (by decide), R₁, Regs.get_set_ne _ _ _ _ (by decide), L.elementSize]
  have ax : v₂.regs.get .rax = nv (scope m a) := by
    rw [R₂, Regs.get_set_ne _ _ _ _ (by decide), R₁, Regs.get_set_same, L.scope]
  have dx : v₂.regs.get .rdx = 0 := by rw [R₂, Regs.get_set_same]
  have nz : v₂.regs.get .rcx ≠ 0 := by rw [cx]; exact fun z => element ((nvz fit).mp z)
  have step₃ := divQ_step v₂ C₂.fr.live .rcx 3 nz dx
  let v₃ := step i1404 v₂
  have R₃ : v₃.regs = (v₂.regs.set .rax (nv (cnt m a))).set .rdx (nv (scope m a % (el m a).sszSize)) := by
    rw [show v₃ = _ from step₃]
    show (v₂.regs.set .rax (v₂.regs.get .rax / v₂.regs.get .rcx)).set .rdx (v₂.regs.get .rax % v₂.regs.get .rcx) = _
    rw [ax, cx, nv_div (sc_lt m a) fit, nv_mod (sc_lt m a) fit]
  have M₃ : v₃.mem = v₂.mem := by rw [show v₃ = _ from step₃]
  obtain ⟨t₃, P₃, C₃⟩ := h.pa_gstep C₂ i1404_l pc₂ rfl rfl
    (by rw [Acc2.divQ v₂ 3 .rcx]; exact safeAcc_nil _ _) M₃
    (by change v₃.ms = none; rw [show v₃ = _ from step₃]; exact C₂.fr.live)
    (by
      intro g hg
      change v₃.regs.get g = _
      rw [R₃, pa_hg (dst := .rdx) (by decide) g hg, pa_hg (dst := .rax) (by decide) g hg])
  have pc₃ : v₃.rip = pcOf dv e.link 1407 := by
    rw [show v₃ = _ from step₃]
    show v₂.rip + _ = _
    rw [pc₂, pcOf_next]
  have I₃ := mapped_one P₃ C₂ pc₂ i1404_l
  obtain ⟨t₄, v₄, P₄, C₄, M₄, R₄, pc₄, I₄⟩ := compare_dispatch h C₃ i1407_l pc₃ rfl rfl
    (accessOf_binRegReg v₃ 3 .test .q .rdx .rdx) (testRR_step v₃ C₃.fr.live .rdx 3)
    i1410_l (T := 2084) (by decide) (by rw [offset_eq]; rfl)
  have modFit : scope m a % (el m a).sszSize < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) (sc_lt m a)
  have flag : Cc.ne.eval (Flags.logic .q (v₃.regs.get .rdx) (v₃.oracle.bits v₃.oracle.cursor) v₃.flags) =
      !decide (scope m a % (el m a).sszSize = 0) := by
    rw [ne_logic, R₃, Regs.get_set_same]
    exact congrArg Bool.not (decide_eq_decide.mpr (nvz modFit))
  rw [flag] at pc₄
  have ip : v₄.rip = pcOf dv e.link (if scope m a % (el m a).sszSize = 0 then 1416 else 2084) := by
    by_cases dv : scope m a % (el m a).sszSize = 0 <;> simpa [dv] using pc₄
  have memo := M₄.trans (M₃.trans (M₂.trans M₁))
  have G : ∀ g, g ≠ .rax → g ≠ .rdx → v₄.regs.get g = u.regs.get g := by
    intro g ha hd
    rw [R₄, R₃, Regs.get_set_ne _ _ _ _ hd.symm, Regs.get_set_ne _ _ _ _ ha.symm,
      R₂, Regs.get_set_ne _ _ _ _ hd.symm, R₁, Regs.get_set_ne _ _ _ _ ha.symm]
  have Z₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by simp [I₁, observe, accessList, accessOf_movReg]
  have Z₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [] := by simp [I₂, observe, accessList, access₂]
  have Z₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [] := by simp [I₃, observe, accessList, Acc2.divQ]
  have Z₄ : accessList (observe v₃ (t₄.map Prod.snd)) = [] := by simp [I₄, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have first := P₁.append P₂
  have front := first.append P₃
  have access := piece_access_append first P₃ (piece_access_append P₁ P₂ Z₁ Z₂) Z₃
  refine ⟨_, _, front.append P₄, ⟨C₄, ip, CurAt.same L.cursor memo, (G _ (by decide) (by decide)).trans L.dest,
    (G _ (by decide) (by decide)).trans L.base, ?_, (G _ (by decide) (by decide)).trans L.elementSize,
    by rw [memo, L.localElement]⟩, ?_, piece_access_append front P₄ access Z₄⟩
  · rw [R₄, R₃, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same]
  · change (((t₁ ++ t₂) ++ t₃) ++ t₄).map Prod.snd = _
    simp only [List.map_append, I₁, I₂, I₃, I₄, List.cons_append, List.nil_append]

private theorem sequence_limit {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : SequenceCount e m a u r b s 1416) :
    ∃ t v, DPiece e m a u v t 2 ∧ SequenceCount e m a v r b s (if (nd m a).length < cnt m a then 2056 else 1427) ∧
      t.map Prod.snd = [i1416, i1421] ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.node + 8#64, 8⟩] := by
  have fit : cnt m a < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)
  obtain ⟨t, v, P, C, ip, M, R, I, acc⟩ := list_limit_run h L.core L.cursor L.count fit i1416_l i1421_l
    (by rw [offset_eq]; rfl) L.pc
  exact ⟨_, _, P, ⟨C, ip, CurAt.same L.cursor M, by rw [R, L.dest], by rw [R, L.base], by rw [R, L.count],
    by rw [R, L.elementSize], by rw [M, L.localElement]⟩, I, acc⟩

def FixedSequenceLoopAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) →
    (el m₁ a).sszSize ≠ 0 → scope m₁ a ≠ 0 → scope m₁ a % (el m₁ a).sszSize = 0 → cnt m₁ a ≤ (nd m₁ a).length →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    SequenceCount e₁ m₁ a u₁ r b s₁ 1427 → SequenceCount e₂ m₂ a u₂ r b s₂ 1427 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 3500000 in
theorem fixed_sequence_of_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (size : (el m₁ a).sszSize ≠ 0)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂)
    (L₁ : SequenceHead e₁ m₁ a u₁ r b s₁ 1390) (L₂ : SequenceHead e₂ m₂ a u₂ r b s₂ 1390)
    (loop : FixedSequenceLoopAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have elem : el m₂ a = el m₁ a := by
    unfold el
    rw [node]
    exact Ssz.Proofs.Reference.Frame.nodeRec_same
      (Ssz.Proofs.Reference.Frame.descSame_of_agree h₁.entry.1.1 A.descriptor) L₁.element
  have size₂ : (el m₂ a).sszSize ≠ 0 := by rwa [elem]
  obtain ⟨t₁, v₁, P₁, C₁, I₁⟩ := sequence_scope h₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂⟩ := sequence_scope h₂ L₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  apply paired_prefix P₁ P₂ S
  rw [A.scope] at C₂
  by_cases zero : scope m₁ a = 0
  · exact sequence_empty_same h₁ h₂ E C₁.core C₂.core C₁.cursor C₂.cursor
      (by simpa [zero] using C₁.pc) (by simpa [zero] using C₂.pc) mode₁ mode₂
  · obtain ⟨x₁, w₁, Q₁, D₁, J₁, A₁⟩ := sequence_div h₁ (by simpa [zero] using C₁) size
    obtain ⟨x₂, w₂, Q₂, D₂, J₂, A₂⟩ := sequence_div h₂ (by simpa [zero] using C₂) size₂
    have K : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [J₁] at A₁
        rw [J₂] at A₂
        rw [A₁, A₂]
    apply paired_prefix Q₁ Q₂ K
    rw [A.scope, elem] at D₂
    by_cases divides : scope m₁ a % (el m₁ a).sszSize = 0
    swap
    · exact paired_refusal_stub h₁ h₂ E A D₁.core D₂.core D₁.cursor D₂.cursor mode₁ mode₂
        (by simpa [divides] using D₁.pc) (by simpa [divides] using D₂.pc)
        (walk_err_of_el walk₁ (el_209 size zero divides)) (by decide)
        i2084_l i2089_l (by decide) (by rw [offset_eq]; rfl)
    · obtain ⟨y₁, z₁, R₁, F₁, H₁, B₁⟩ := sequence_limit h₁ (by simpa [divides] using D₁)
      obtain ⟨y₂, z₂, R₂, F₂, H₂, B₂⟩ := sequence_limit h₂ (by simpa [divides] using D₂)
      have T : SameObs e₁ e₂ (observe w₁ (y₁.map Prod.snd)) (observe w₂ (y₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := w₁) (s₂ := w₂) E H₁ H₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl
        · rw [H₁] at B₁
          rw [H₂] at B₂
          rw [B₁, B₂]
      apply paired_prefix R₁ R₂ T
      have count : cnt m₂ a = cnt m₁ a := by unfold cnt; rw [A.scope, elem]
      rw [node, count] at F₂
      by_cases limit : (nd m₁ a).length < cnt m₁ a
      · exact paired_refusal_stub h₁ h₂ E A F₁.core F₂.core F₁.cursor F₂.cursor mode₁ mode₂
          (by simpa [limit] using F₁.pc) (by simpa [limit] using F₂.pc)
          (walk_err_of_el walk₁ (el_205 size zero divides limit)) (by decide)
          i2056_l i2061_l (by decide) (by rw [offset_eq]; rfl)
      · exact loop h₁ h₂ E A mode₁ mode₂ pos next L₁.kind size zero divides (Nat.le_of_not_lt limit)
          at₁ at₂ walk₁ walk₂ (by simpa [limit] using F₁) (by simpa [limit] using F₂)

def FixedSequenceWriteLoopAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true →
    s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) →
    (el m₁ a).sszSize ≠ 0 → scope m₁ a ≠ 0 → scope m₁ a % (el m₁ a).sszSize = 0 → cnt m₁ a ≤ (nd m₁ a).length →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    peWalk m₁ a r b s₁ → peWalk m₂ a r b s₂ →
    SequenceCount e₁ m₁ a u₁ r b s₁ 1427 → SequenceCount e₂ m₂ a u₂ r b s₂ 1427 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 2200000 in
theorem fixed_sequence_of_write_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (size : (el m₁ a).sszSize ≠ 0)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (walk₁ : peWalk m₁ a r b s₁) (walk₂ : peWalk m₂ a r b s₂)
    (L₁ : SequenceHead e₁ m₁ a u₁ r b s₁ 1390) (L₂ : SequenceHead e₂ m₂ a u₂ r b s₂ 1390)
    (loop : FixedSequenceWriteLoopAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have elem : el m₂ a = el m₁ a := by
    unfold el
    rw [node]
    exact Ssz.Proofs.Reference.Frame.nodeRec_same
      (Ssz.Proofs.Reference.Frame.descSame_of_agree h₁.entry.1.1 A.descriptor) L₁.element
  have size₂ : (el m₂ a).sszSize ≠ 0 := by rwa [elem]
  obtain ⟨t₁, v₁, P₁, C₁, I₁⟩ := sequence_scope h₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂⟩ := sequence_scope h₂ L₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  apply paired_prefix P₁ P₂ S
  rw [A.scope] at C₂
  by_cases zero : scope m₁ a = 0
  · exact sequenceEmptyWriteSame h₁ h₂ E C₁.core C₂.core C₁.cursor C₂.cursor
      (by simpa [zero] using C₁.pc) (by simpa [zero] using C₂.pc) wr₁ wr₂
      C₁.dest C₂.dest C₁.base C₂.base at₁ at₂ walk₁ walk₂
      (el_55 size zero) (el_55 size₂ (A.scope.trans zero))
  · obtain ⟨x₁, w₁, Q₁, D₁, J₁, A₁⟩ := sequence_div h₁ (by simpa [zero] using C₁) size
    obtain ⟨x₂, w₂, Q₂, D₂, J₂, A₂⟩ := sequence_div h₂ (by simpa [zero] using C₂) size₂
    have K : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [J₁] at A₁
        rw [J₂] at A₂
        rw [A₁, A₂]
    apply paired_prefix Q₁ Q₂ K
    rw [A.scope, elem] at D₂
    by_cases divides : scope m₁ a % (el m₁ a).sszSize = 0
    swap
    · have bad := pa_meas_of_err h₁.entry (walk_err_of_el walk₁ (el_209 size zero divides))
      exact Bool.noConfusion (wr₁.symm.trans bad)
    · obtain ⟨y₁, z₁, R₁, F₁, H₁, B₁⟩ := sequence_limit h₁ (by simpa [divides] using D₁)
      obtain ⟨y₂, z₂, R₂, F₂, H₂, B₂⟩ := sequence_limit h₂ (by simpa [divides] using D₂)
      have T : SameObs e₁ e₂ (observe w₁ (y₁.map Prod.snd)) (observe w₂ (y₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := w₁) (s₂ := w₂) E H₁ H₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl
        · rw [H₁] at B₁
          rw [H₂] at B₂
          rw [B₁, B₂]
      apply paired_prefix R₁ R₂ T
      have count : cnt m₂ a = cnt m₁ a := by unfold cnt; rw [A.scope, elem]
      rw [node, count] at F₂
      by_cases limit : (nd m₁ a).length < cnt m₁ a
      · have bad := pa_meas_of_err h₁.entry (walk_err_of_el walk₁ (el_205 size zero divides limit))
        exact Bool.noConfusion (wr₁.symm.trans bad)
      · exact loop h₁ h₂ E A wr₁ wr₂ pos next L₁.kind size zero divides (Nat.le_of_not_lt limit)
          at₁ at₂ walk₁ walk₂ (by simpa [limit] using F₁) (by simpa [limit] using F₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
