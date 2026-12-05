import SszProofs.X86_64.ssz_decode_value.DecodePubRefusalMode
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableVecSpan

/-! Checking the first vector offset gives the common start of offset-table validation. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

theorem InputsAgree.offset32 {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a) {x : Nat}
    (range : pos m₁ a ≤ x ∧ x + 4 ≤ Ssz.Contract.DecodeValue.endAddr m₁ a) : u32At m₂ x = u32At m₁ x := by
  apply Ssz.Proofs.Reference.Frame.readLE_same 4 x
  intro i hi
  have word := A.payload (x - pos m₁ a + i) (by omega)
  rwa [show pos m₁ a + (x - pos m₁ a + i) = x + i by omega] at word

structure VariableTableReady (e : Env) (m : Bytes) (a : Args) (u : Cpu)
    (r b : Nat) (s : DState) (count : Nat) (j : Nat) : Prop where
  state : VariableSeqState e m a u r b s j
  tableReg : u.regs.get .rsi = nv s.pos
  countLocal : lw e u 0x50 = nv count

set_option maxHeartbeats 3000000 in
private theorem vector_offset_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableVectorSpan e m a u r b s 1680)
    (fit : pos m a ≤ s.pos ∧ s.pos + 4 ≤ endAddr m a) (bytesFit : 4 * (nd m a).length < 2 ^ 64) :
    ∃ t v, DPiece e m a u v t 3 ∧
      VariableTableReady e m a v r b s (nd m a).length (if u32At m s.pos = 4 * (nd m a).length then 1691 else 2098) ∧
      t.map Prod.snd = [i1680, i1682, i1685] ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, nv s.pos + 0#64, 4⟩] := by
  have G : TracePoint e m a u 1680 s := ⟨L.state.core, L.state.cursor, L.state.pc⟩
  have xadr : u.regs.get .rsi + 0#64 = nv s.pos := by rw [L.tableReg, BitVec.add_zero]
  have rd := h.ev_rd32 G.cur fit xadr
  obtain ⟨w, P, C, R, M, _⟩ := h.piece_adv G i1680_l rfl rfl
    (by rw [Acc2.ld32 u 2 .rdx .rsi 0x0#64]; exact rd.1)
    (ld32_step u G.core.fr.live .rdx .rsi 0x0#64 2) (keepR .rdx (by decide) _ _) rfl
  have rx : w.regs.get .rdx = nv (u32At m s.pos) := by rw [R, Regs.get_set_same]; exact rd.2
  have ra : w.regs.get .rax = nv (4 * (nd m a).length) := by rw [R, Regs.get_set_ne _ _ _ _ (by decide), L.bytesReg]
  obtain ⟨x, v, Q, D, Mm, Rr, rip, I⟩ := compare_dispatch h C.core i1682_l C.rip rfl rfl
    (accessOf_binRegReg w 3 .cmp .q .rdx .rax) (cmpRegReg_step w C.core.fr.live .rdx .rax 3)
    i1685_l (T := 2098) (by decide) (by rw [offset_eq]; rfl)
  have fits : u32At m s.pos < 2 ^ 64 := by have := ev_u32_lt m s.pos; omega
  have flag : Cc.ne.eval (Flags.sub .q (w.regs.get .rdx) (w.regs.get .rax) w.flags) =
      !decide (u32At m s.pos = 4 * (nd m a).length) := by
    rw [ne_sub, rx, ra]
    exact congrArg Bool.not (decide_eq_decide.mpr (ev_nv_eq fits bytesFit))
  rw [flag] at rip
  have ip : v.rip = pcOf dv e.link (if u32At m s.pos = 4 * (nd m a).length then 1691 else 2098) := by
    by_cases first : u32At m s.pos = 4 * (nd m a).length <;> simpa [first] using rip
  have mem := Mm.trans M
  have regs (g : GPR) (ne : g ≠ .rdx) : v.regs.get g = u.regs.get g := by
    rw [Rr, R, Regs.get_set_ne _ _ _ _ ne.symm]
  have B : accessList (observe w (x.map Prod.snd)) = [] := by simp [I, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have A : accessList (observe u [i1680]) = [⟨false, nv s.pos + 0#64, 4⟩] := by
    simp [observe, accessList, Acc2.ld32, L.tableReg]
  refine ⟨_, _, P.append Q, ⟨⟨D, ip, CurAt.same L.state.cursor mem, (regs _ (by decide)).trans L.state.dest,
    (regs _ (by decide)).trans L.state.base, (regs _ (by decide)).trans L.state.scope, by rw [mem, L.state.localElement]⟩,
    by rw [regs _ (by decide), L.tableReg], by unfold lw; rw [mem]; exact L.lengthLocal⟩, ?_, ?_⟩
  · change ([(u.rip, i1680)] ++ x).map Prod.snd = _
    simp [I]
  · simpa only [List.append_nil] using piece_access_append P Q A B

theorem variable_vector_jump {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b n : Nat} {s : DState}
    (h : Setup e m a) (L : VariableTableReady e m a u r b s n 1691) :
    ∃ t v, DPiece e m a u v t 1 ∧ VariableTableReady e m a v r b s n 1791 ∧ t.map Prod.snd = [i1691] := by
  have G : TracePoint e m a u 1691 s := ⟨L.state.core, L.state.cursor, L.state.pc⟩
  obtain ⟨P, C⟩ := h.piece_jm G i1691_l 1791 (by decide) (by rw [offset_eq]; rfl)
  exact ⟨_, _, P, ⟨⟨C.core, C.rip, C.cur, L.state.dest, L.state.base, L.state.scope, L.state.localElement⟩,
    L.tableReg, L.countLocal⟩, rfl⟩

set_option maxHeartbeats 3500000 in
theorem variable_vector_of_offsets_general {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (vec : (nd m₁ a).kind = kindVector) (size : (el m₁ a).sszSize = 0)
    (bound : (nd m₁ a).length ≤ scope m₁ a / 4) (bytes : 4 * (nd m₁ a).length ≤ endAddr m₁ a - s₁.pos)
    (pos₁ : s₁.pos = pos m₁ a) (pos₂ : s₂.pos = s₁.pos) (walk : peWalk m₁ a r b s₁)
    (L₁ : VariableVectorSpan e₁ m₁ a u₁ r b s₁ 1680) (L₂ : VariableVectorSpan e₂ m₂ a u₂ r b s₂ 1680)
    (tail : ∀ {v₁ v₂}, varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok (nd m₁ a).length →
      VariableTableReady e₁ m₁ a v₁ r b s₁ (nd m₁ a).length 1791 →
      VariableTableReady e₂ m₂ a v₂ r b s₂ (nd m₁ a).length 1791 → PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have positive : (nd m₁ a).length ≠ 0 :=
    (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m₁ a h₁.entry []).2.2 _ h₁.nodeIdx_lt _
      (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt h₁.nodeIdx_lt) vec
  have end₁ := (enc_fit h₁.entry).1
  have fit₁ : pos m₁ a ≤ s₁.pos ∧ s₁.pos + 4 ≤ endAddr m₁ a := by omega
  have fit₂ : pos m₂ a ≤ s₂.pos ∧ s₂.pos + 4 ≤ endAddr m₂ a := by rwa [A.cursorPos, pos₂, A.endAddr]
  have bytesFit : 4 * (nd m₁ a).length < 2 ^ 64 := by have := sc_lt m₁ a; omega
  have ndEq : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have bytesFit₂ : 4 * (nd m₂ a).length < 2 ^ 64 := by rwa [ndEq]
  have fstEq : u32At m₂ s₂.pos = u32At m₁ s₁.pos := by rw [pos₂]; exact A.offset32 fit₁
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := vector_offset_run h₁ L₁ fit₁ bytesFit
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := vector_offset_run h₂ L₂ fit₂ bytesFit₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂, pos₂]
  apply paired_prefix P₁ P₂ O
  by_cases first : u32At m₁ s₁.pos = 4 * (nd m₁ a).length
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok (nd m₁ a).length := by
      unfold varTable
      rw [if_pos vec, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have first₂ : u32At m₂ s₂.pos = 4 * (nd m₂ a).length := by rwa [fstEq, ndEq]
    have B₁ : VariableTableReady e₁ m₁ a v₁ r b s₁ (nd m₁ a).length 1691 := by simpa only [if_pos first] using C₁
    have B₂ : VariableTableReady e₂ m₂ a v₂ r b s₂ (nd m₂ a).length 1691 := by simpa only [if_pos first₂] using C₂
    obtain ⟨x₁, w₁, Q₁, G₁, J₁⟩ := variable_vector_jump h₁ B₁
    obtain ⟨x₂, w₂, Q₂, G₂, J₂⟩ := variable_vector_jump h₂ B₂
    have T : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      apply ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂
      · intro i hi
        have : i = i1691 := List.mem_singleton.mp hi
        subst i
        rfl
      · simp [observe, accessList, accessOf_jmp]
    exact paired_prefix Q₁ Q₂ T (tail table G₁ (congrArg TypeNode.length ndEq ▸ G₂))
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.FIRST_OFFSET := by
      unfold varTable
      rw [if_pos vec, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have first₂ : u32At m₂ s₂.pos ≠ 4 * (nd m₂ a).length := by rwa [fstEq, ndEq]
    exact paired_refusal_any h₁ h₂ E A C₁.state.core C₂.state.core C₁.state.cursor C₂.state.cursor
      (by simpa only [if_neg first] using C₁.state.pc) (by simpa only [if_neg first₂] using C₂.state.pc)
      (ev_walk_tab walk size (fun q => q.1 vec) table) (by decide) i2098_l i2103_l (by decide) (by rw [offset_eq]; rfl)

theorem variable_vector_of_offsets {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (_mode₁ : ctxWrite m₁ a.ctx = 0) (_mode₂ : ctxWrite m₂ a.ctx = 0)
    (vec : (nd m₁ a).kind = kindVector) (size : (el m₁ a).sszSize = 0)
    (bound : (nd m₁ a).length ≤ scope m₁ a / 4) (bytes : 4 * (nd m₁ a).length ≤ endAddr m₁ a - s₁.pos)
    (pos₁ : s₁.pos = pos m₁ a) (pos₂ : s₂.pos = s₁.pos) (walk : peWalk m₁ a r b s₁)
    (L₁ : VariableVectorSpan e₁ m₁ a u₁ r b s₁ 1680) (L₂ : VariableVectorSpan e₂ m₂ a u₂ r b s₂ 1680)
    (tail : ∀ {v₁ v₂}, varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok (nd m₁ a).length →
      VariableTableReady e₁ m₁ a v₁ r b s₁ (nd m₁ a).length 1791 →
      VariableTableReady e₂ m₂ a v₂ r b s₂ (nd m₁ a).length 1791 → PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ :=
  variable_vector_of_offsets_general h₁ h₂ E A vec size bound bytes pos₁ pos₂ walk L₁ L₂ tail

end Ssz.X86_64.ssz_decode_value.DecodePub
