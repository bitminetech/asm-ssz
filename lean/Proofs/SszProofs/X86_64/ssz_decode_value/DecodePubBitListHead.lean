import SszProofs.X86_64.ssz_decode_value.DecodePubBitListOps

/-! Public dispatch of bit-lists by their span, empty scope, and delimiter byte. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (leaIdx_step e_logic testRR_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

structure BitListLabel (e : Env) (m : Bytes) (a : Args) (v : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  label : PartLabel e m a v r b s j
  start : v.regs.get .rsi = nv s.pos
  stop : v.regs.get .rdi = nv (s.pos + scope m a)

theorem scope_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : PartLabel e m a u r b s 629) (rsi : u.regs.get .rsi = nv s.pos) :
    ∃ t v, DPiece e m a u v t 3 ∧ v.mem = u.mem ∧
      BitListLabel e m a v r b s (if scope m a = 0 then 2063 else 642) ∧
      t.map Prod.snd = [i629, i633, i636] ∧ accessList (observe u (t.map Prod.snd)) = [] := by
  have step := leaIdx_step u L.core.fr.live .rdi .rsi .rbp 0#64 4
  obtain ⟨t₁, x, p₁, c₁, m₁, pc₁, r₁, _⟩ := h.pa_regstep L.core i629_l L.pc rfl rfl
    (accessOf_lea u 4 .rdi _) (len := 4) (dst := .rdi) (by decide) (v := nv (s.pos + scope m a))
    (by
      rw [step]
      show u.regs.set .rdi (u.regs.get .rsi + u.regs.get .rbp * 1 + 0#64) = _
      rw [rsi, L.scope]
      exact congrArg (u.regs.set .rdi) (by bv_omega))
    (by rw [step]; show u.rip + _ = _; rw [L.pc, pcOf_next])
    (by rw [step]) (by rw [step]; exact L.core.fr.live)
  have i₁ := mapped_one p₁ L.core L.pc i629_l
  obtain ⟨t₂, v, p₂, c₂, m₂, r₂, pc₂, i₂⟩ := compare_dispatch h c₁ i633_l pc₁ rfl rfl
    (accessOf_binRegReg x 3 .test .q .rbp .rbp) (testRR_step x c₁.fr.live .rbp 3)
    i636_l (T := 2063) (by decide) (by rw [offset_eq]; rfl)
  have rbp : x.regs.get .rbp = nv (scope m a) := by rw [r₁, Regs.get_set_ne _ _ _ _ (by decide), L.scope]
  have flag : Cc.e.eval (Flags.logic .q (x.regs.get .rbp) (x.oracle.bits x.oracle.cursor) x.flags) =
      decide (scope m a = 0) := by
    rw [e_logic, rbp]
    exact decide_eq_decide.mpr (nv_eq_lit (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _) (by decide))
  rw [flag] at pc₂
  have pc : v.rip = pcOf dv e.link (if scope m a = 0 then 2063 else 642) := by simpa using pc₂
  have regs : ∀ g, g ≠ .rdi → v.regs.get g = u.regs.get g := by
    intro g ne
    rw [r₂, r₁, Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
  have O₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by simp [i₁, observe, accessList, accessOf_lea]
  have O₂ : accessList (observe x (t₂.map Prod.snd)) = [] := by simp [i₂, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have mem := m₂.trans m₁
  refine ⟨_, _, p₁.append p₂, mem, ⟨⟨c₂, pc, ?_, ?_, ?_, ?_, CurAt.same L.cursor mem⟩, ?_, ?_⟩, ?_,
    piece_access_append p₁ p₂ O₁ O₂⟩
  · exact (regs _ (by decide)).trans L.dest
  · exact (regs _ (by decide)).trans L.base
  · exact (regs _ (by decide)).trans L.scope
  · exact (regs _ (by decide)).trans L.kind
  · exact (regs _ (by decide)).trans rsi
  · rw [r₂, r₁, Regs.get_set_same]
  · rw [List.map_append, i₁, i₂] <;> rfl

theorem last_byte_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : BitListLabel e m a u r b s 642)
    (posEq : s.pos = pos m a) (span : ¬endAddr m a < s.pos + scope m a) (nz : scope m a ≠ 0) :
    ∃ t v, DPiece e m a u v t 3 ∧ v.regs.get .rax = nv (lastB m a s) ∧
      BitListLabel e m a v r b s (if lastB m a s = 0 then 650 else 677) ∧
      t.map Prod.snd = [i642, i646, i648] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv (s.pos + scope m a - 1), 1⟩] := by
  have fit := e56_of_entry h.entry
  have address : u.regs.get .rdi + 0xffffffffffffffff#64 = nv (s.pos + scope m a - 1) := by
    rw [L.stop, nv_pred (by omega) (by omega)]
  have within : Within (pos m a) (endAddr m a - pos m a) (nv (s.pos + scope m a - 1)) := by
    unfold Within
    rw [toNat_ofNat_lt (by omega)]
    omega
  obtain ⟨t₁, x, p₁, c₁, m₁, pc₁, r₁, i₁, a₁⟩ :=
    enc_byte_load h L.label.core L.label.cursor i642_l L.label.pc (by decide) address within
  have rax : x.regs.get .rax = nv (lastB m a s) := by rw [r₁, Regs.get_set_same]; rfl
  have lt : lastB m a s < 2 ^ 32 := by
    have H := (byteAt m (s.pos + scope m a - 1)).toBitVec.isLt
    exact lt_trans (show lastB m a s < 256 from H) (by decide)
  obtain ⟨t₂, v, p₂, c₂, m₂, r₂, pc₂, i₂, a₂⟩ := test_eq32_jump h c₁ true pc₁ i646_l i648_l
    (T := 677) (by decide) (by rw [offset_eq]; rfl) rax lt
  have mem := m₂.trans m₁
  have regs : ∀ g, g ≠ .rax → v.regs.get g = u.regs.get g := by
    intro g ne
    rw [r₂, r₁, Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
  have rip : v.rip = pcOf dv e.link (if lastB m a s = 0 then 650 else 677) := by
    by_cases z : lastB m a s = 0 <;> simpa [z] using pc₂
  refine ⟨_, _, p₁.append p₂, by rw [r₂, rax],
    ⟨⟨c₂, rip, (regs _ (by decide)).trans L.label.dest, (regs _ (by decide)).trans L.label.base,
      (regs _ (by decide)).trans L.label.scope, (regs _ (by decide)).trans L.label.kind, CurAt.same L.label.cursor mem⟩,
      (regs _ (by decide)).trans L.start, (regs _ (by decide)).trans L.stop⟩, ?_, ?_⟩
  · rw [List.map_append, i₁, i₂] <;> rfl
  · simpa only [List.append_nil] using piece_access_append p₁ p₂ a₁ a₂

theorem last_byte_same {m₁ m₂ : Bytes} {a : Args} {s₁ s₂ : DState} (A : InputsAgree m₁ m₂ a)
    (pos₁ : s₁.pos = pos m₁ a) (pos₂ : s₂.pos = pos m₂ a)
    (span : ¬endAddr m₁ a < s₁.pos + scope m₁ a) (nz : scope m₁ a ≠ 0) :
    lastB m₂ a s₂ = lastB m₁ a s₁ := by
  unfold lastB
  rw [pos₁, pos₂, A.cursorPos, A.scope, Nat.add_sub_assoc (by omega : 1 ≤ scope m₁ a)]
  rw [Ssz.Proofs.Reference.Frame.byteAt_same A.payload _ (by omega)]

abbrev BitListCases (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 →
    (nd m₁ a).kind = kindBitList → ¬endAddr m₁ a < s₁.pos + scope m₁ a → scope m₁ a ≠ 0 →
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁ →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂ →
    BitListLabel e₁ m₁ a u₁ r b s₁ (if lastB m₁ a s₁ = 0 then 650 else 677) →
    BitListLabel e₂ m₂ a u₂ r b s₂ (if lastB m₁ a s₁ = 0 then 650 else 677) →
    u₁.regs.get .rax = nv (lastB m₁ a s₁) → u₂.regs.get .rax = nv (lastB m₁ a s₁) →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem paired_prefix {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ v₁ v₂ : Cpu}
    {t₁ t₂ : List (Val × Instr)} {n : Nat}
    (P₁ : DPiece e₁ m₁ a u₁ v₁ t₁ n) (P₂ : DPiece e₂ m₂ a u₂ v₂ t₂ n)
    (obs : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)))
    (tail : PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨k, x₁, w₁, x₂, w₂, Q₁, Q₂, C, rest⟩ := tail
  exact ⟨_, _, _, _, _, P₁.append Q₁, P₂.append Q₂, C, SameObs.run_app P₁.run P₂.run obs rest⟩

theorem paired_refusal_stub {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    {s₁ s₂ : DState} {j c : Nat} {v d : Val}
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂)
    (cur₁ : CurAt e₁ m₁ a u₁ s₁) (cur₂ : CurAt e₂ m₂ a u₂ s₂)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0)
    (pc₁ : u₁.rip = pcOf dv e₁.link j) (pc₂ : u₂.rip = pcOf dv e₂.link j)
    (bad₁ : walk m₁ a = .error c) (fit : c < 2 ^ 64)
    (mov : listed dv j [⟨.mov .d (.reg .rax) (.imm v), 5⟩] = true)
    (jump : listed dv (j + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (value : v &&& Size.d.mask &&& Size.d.mask = nv c)
    (target : nv (dv.offset + (j + 5)) + nv 2 + d = nv (dv.offset + 2131)) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨x₁, z₁, x₂, z₂, q₁, q₂, Fr₁, Fr₂, r₁, r₂, mem₁, mem₂, ax₁, ax₂, O⟩ :=
    refusal_code_same h₁ h₂ E C₁.fr C₂.fr mov jump value target pc₁ pc₂
  have K₁ : KeepM e₁ m₁ a z₁.mem := by rw [mem₁]; exact cur₁.keepM (by simp [writes, w₁])
  have K₂ : KeepM e₂ m₂ a z₂.mem := by rw [mem₂]; exact cur₂.keepM (by simp [writes, w₂])
  have bad₂ : walk m₂ a = .error c := by
    rw [walk_eq] at bad₁ ⊢
    exact ((walk_same A h₁.entry).1 _).mpr bad₁
  exact ⟨_, _, _, _, _, q₁, q₂, BodyEnd.refusal Fr₁ Fr₂ r₁ r₂ K₁ K₂ fit ax₁ ax₂ bad₁ bad₂, O⟩

set_option maxHeartbeats 2500000 in
theorem bit_list_of_cases {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) (pos : s₂.pos = s₁.pos)
    (kind : (nd m₁ a).kind = kindBitList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 609) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 609)
    (tail : BitListCases m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have code : SpanCode 609 .rdi 0x57e#64 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, i609_l, i613_l, i617_l,
      i620_l, i623_l, by rw [offset_eq]; rfl⟩
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, _, _, rsi₁, rsi₂, O⟩ :=
    part_span_same h₁ h₂ E A code pos at₁ at₂ L₁ L₂
  apply paired_prefix P₁ P₂ O
  by_cases trunc : endAddr m₁ a < s₁.pos + scope m₁ a
  · exact paired_refusal_stub h₁ h₂ E A C₁.core C₂.core C₁.cursor C₂.cursor mode₁ mode₂
      (by simpa [trunc] using C₁.pc) (by simpa [trunc] using C₂.pc) (step_bits_trunc at₁ kind trunc)
      (by decide) i2035_l i2040_l (by decide) (by rw [offset_eq]; rfl)
  · have U₁ : PartLabel e₁ m₁ a v₁ r b s₁ 629 := by simpa [trunc] using C₁
    have U₂ : PartLabel e₂ m₂ a v₂ r b s₂ 629 := by simpa [trunc] using C₂
    obtain ⟨x₁, z₁, Q₁, _, V₁, i₁, a₁⟩ := scope_run h₁ U₁ rsi₁
    obtain ⟨x₂, z₂, Q₂, _, V₂, i₂, a₂⟩ := scope_run h₂ U₂ rsi₂
    have S : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E i₁ i₂ ?_ ?_
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl
      · rw [i₁] at a₁
        rw [i₂] at a₂
        rw [a₁, a₂]
    apply paired_prefix Q₁ Q₂ S
    rw [A.scope] at V₂
    by_cases empty : scope m₁ a = 0
    · exact paired_refusal_stub h₁ h₂ E A V₁.label.core V₂.label.core V₁.label.cursor V₂.label.cursor mode₁ mode₂
        (by simpa [empty] using V₁.label.pc) (by simpa [empty] using V₂.label.pc) (step_bits_empty at₁ kind trunc empty)
        (by decide) i2063_l i2068_l (by decide) (by rw [offset_eq]; rfl)
    · have B₁ : BitListLabel e₁ m₁ a z₁ r b s₁ 642 := by simpa [empty] using V₁
      have B₂ : BitListLabel e₂ m₂ a z₂ r b s₂ 642 := by simpa [empty] using V₂
      have nz₂ : scope m₂ a ≠ 0 := by rwa [A.scope]
      have span₂ : ¬endAddr m₂ a < s₂.pos + scope m₂ a := by rwa [A.endAddr, pos, A.scope]
      have pos₁ := (partAt_facts h₁.entry at₁).2.1
      have pos₂ := (partAt_facts h₂.entry at₂).2.1
      obtain ⟨y₁, f₁, R₁, rax₁, F₁, j₁, d₁⟩ := last_byte_run h₁ B₁ pos₁ trunc empty
      obtain ⟨y₂, f₂, R₂, rax₂, F₂, j₂, d₂⟩ := last_byte_run h₂ B₂ pos₂ span₂ nz₂
      have lookup := last_byte_same A pos₁ pos₂ trunc empty
      rw [lookup] at F₂ rax₂
      have T : SameObs e₁ e₂ (observe z₁ (y₁.map Prod.snd)) (observe z₂ (y₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := z₁) (s₂ := z₂) E j₁ j₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> rfl
        · rw [j₁] at d₁
          rw [j₂] at d₂
          rw [d₁, d₂, pos, A.scope]
      exact paired_prefix R₁ R₂ T (tail h₁ h₂ E A mode₁ mode₂ kind trunc empty at₁ at₂ F₁ F₂ rax₁ rax₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
