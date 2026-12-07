import SszProofs.X86_64.ssz_decode_value.DecodePubRefusalMode
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableHead

/-! A vector of variable elements stores its public length and bounds the table by the scope. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (shrI_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

structure VariableVectorCheck (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  state : VariableSeqState e m a u r b s j
  lengthReg : u.regs.get .rax = nv (nd m a).length
  lengthLocal : lw e u 0x50 = nv (nd m a).length

set_option maxHeartbeats 2500000 in
private theorem variable_vec_len_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableSeqState e m a u r b s 1630) :
    ∃ t v, DPiece e m a u v t 6 ∧
      VariableVectorCheck e m a v r b s (if scope m a / 4 < (nd m a).length then 2091 else 1656) ∧
      t.map Prod.snd = [i1630, i1635, i1640, i1643, i1647, i1650] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.node + 8#64, 8⟩, ⟨true, SP e + 0x50#64, 8⟩] := by
  have G : TracePoint e m a u 1630 s := ⟨L.core, L.cursor, L.pc⟩
  obtain ⟨safe, value⟩ := h.piece_rdN G h.nodeIdx_lt (h.selfN L.core) 8 (by omega)
  obtain ⟨v₁, P₁, G₁, R₁, M₁, _⟩ := h.piece_adv G i1630_l rfl rfl
    (by rw [accessOf_load u 5 .rax .r12 8#64]; exact safe)
    (movLoad_step u L.core.fr.live .rax .r12 8#64 5) (keepR .rax (by decide) _ _) rfl
  have x₁ : v₁.regs.get .rax = nv (nd m a).length := by rw [R₁, Regs.get_set_same]; exact value
  obtain ⟨v₂, P₂, G₂, R₂, _, store, frame⟩ := h.piece_advS G₁ h.regionOffStack i1635_l rfl rfl 0x50
    (Or.inr ⟨by omega, by omega⟩) (h.rsp_add G₁.core 0x50)
    (by rw [accessOf_store v₁ 5 .rsp .rax 0x50#64]; simp)
    (movStore_step v₁ G₁.core.fr.live .rax .rsp 0x50#64 5) rfl
  obtain ⟨v₃, P₃, G₃, R₃, M₃, _⟩ := h.piece_adv G₂ i1640_l rfl rfl
    (by rw [accessOf_movReg v₂ 3 .rdx .rbp]; exact safeAcc_nil _ _)
    (movReg_step v₂ G₂.core.fr.live .rdx .rbp 3) (keepR .rdx (by decide) _ _) rfl
  have empty : accessOf i1643 v₃ = [] := by
    simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨v₄, P₄, G₄, R₄, M₄, _⟩ := h.piece_adv G₃ i1643_l rfl rfl
    (by rw [empty]; exact safeAcc_nil _ _)
    (shrI_step v₃ G₃.core.fr.live .rdx 0x02#8 4 (by decide)) (keepR .rdx (by decide) _ _)
    (df_shift _ _ _ _ _ _ _ _ _)
  have x₄ : v₄.regs.get .rdx = nv (scope m a / 4) := by
    rw [R₄, Regs.get_set_same, R₃, Regs.get_set_same, R₂, R₁, Regs.get_set_ne _ _ _ _ (by decide), L.scope]
    exact shr2 (sc_lt m a)
  have y₄ : v₄.regs.get .rax = nv (nd m a).length := by
    rw [R₄, Regs.get_set_ne _ _ _ _ (by decide), R₃, Regs.get_set_ne _ _ _ _ (by decide), R₂, x₁]
  obtain ⟨t₅, v, P₅, C, M₅, R₅, ipc, I₅⟩ := compare_dispatch h G₄.core i1647_l G₄.rip rfl rfl
    (accessOf_binRegReg v₄ 3 .cmp .q .rdx .rax) (cmpRegReg_step v₄ G₄.core.fr.live .rdx .rax 3)
    i1650_l (T := 2091) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.b.eval (Flags.sub .q (v₄.regs.get .rdx) (v₄.regs.get .rax) v₄.flags) =
      decide (scope m a / 4 < (nd m a).length) := by
    rw [Ssz.X86_64.ssz_decode_value.b_sub, x₄, y₄, toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)),
      toNat_ofNat_lt (nd_length_lt m a)]
  rw [flag] at ipc
  have ip : v.rip = pcOf dv e.link (if scope m a / 4 < (nd m a).length then 2091 else 1656) := by
    by_cases short : scope m a / 4 < (nd m a).length <;> simpa [short] using ipc
  have regs (g : GPR) (h₁ : g ≠ .rax) (h₂ : g ≠ .rdx) : v.regs.get g = u.regs.get g := by
    rw [R₅, R₄, Regs.get_set_ne _ _ _ _ h₂.symm, R₃, Regs.get_set_ne _ _ _ _ h₂.symm, R₂, R₁,
      Regs.get_set_ne _ _ _ _ h₁.symm]
  have mem : v.mem = v₂.mem := M₅.trans (M₄.trans M₃)
  have keepEl : v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv ((D m a).nodeAddr (nd m a).element) := by
    unfold lw at frame
    rw [mem, frame 0x48 (by omega) (by omega), M₁, L.localElement]
  have loc : lw e v 0x50 = nv (nd m a).length := by unfold lw at *; rw [mem, store, x₁]
  have A₁ : accessList (observe u [i1630]) = [⟨false, nv a.node + 8#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, L.core.r12]
  have A₂ : accessList (observe v₁ [i1635]) = [⟨true, SP e + 0x50#64, 8⟩] := by
    simp [observe, accessList, accessOf_store, G₁.core.fr.rsp]
  have A₃ : accessList (observe v₂ [i1640]) = [] := by simp [observe, accessList, accessOf_movReg]
  have A₄ : accessList (observe v₃ [i1643]) = [] := by simp [observe, accessList, empty]
  have A₅ : accessList (observe v₄ (t₅.map Prod.snd)) = [] := by
    simp [I₅, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have Q := P₁.append P₂
  have Q' := Q.append P₃
  have Q'' := Q'.append P₄
  refine ⟨_, _, Q''.append P₅, ⟨⟨C, ip, CurAt.same G₄.cur M₅, (regs _ (by decide) (by decide)).trans L.dest,
    (regs _ (by decide) (by decide)).trans L.base, (regs _ (by decide) (by decide)).trans L.scope,
    keepEl⟩, by rw [R₅, y₄], loc⟩, ?_, ?_⟩
  · change ([(u.rip, i1630), (v₁.rip, i1635), (v₂.rip, i1640), (v₃.rip, i1643)] ++ t₅).map Prod.snd = _
    simp [I₅]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append Q'' P₅ (piece_access_append Q' P₄
        (piece_access_append Q P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃) A₄) A₅


set_option maxHeartbeats 2500000 in
theorem variable_vector_of_bounded_table_general {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (vec : (nd m₁ a).kind = kindVector) (size : (el m₁ a).sszSize = 0)
    (walk : peWalk m₁ a r b s₁)
    (L₁ : VariableSeqState e₁ m₁ a u₁ r b s₁ 1630) (L₂ : VariableSeqState e₂ m₂ a u₂ r b s₂ 1630)
    (tail : ∀ {v₁ v₂}, (nd m₁ a).length ≤ scope m₁ a / 4 →
      VariableVectorCheck e₁ m₁ a v₁ r b s₁ 1656 → VariableVectorCheck e₂ m₂ a v₂ r b s₂ 1656 →
      PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, I₁, Q₁⟩ := variable_vec_len_run h₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, Q₂⟩ := variable_vec_len_run h₂ L₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at Q₁
      rw [I₂] at Q₂
      have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
      rw [Q₁, Q₂, sp]
  apply paired_prefix P₁ P₂ O
  have alt : scope m₂ a / 4 < (nd m₂ a).length ↔ scope m₁ a / 4 < (nd m₁ a).length := by
    have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
    rw [A.scope, node]
  by_cases short : scope m₁ a / 4 < (nd m₁ a).length
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.SCOPE_TOO_SMALL := by
      unfold varTable
      rw [if_pos vec, if_pos (by omega)]
    exact paired_refusal_any h₁ h₂ E A C₁.state.core C₂.state.core C₁.state.cursor C₂.state.cursor
      (by simpa [short] using C₁.state.pc) (by simpa [alt.mpr short] using C₂.state.pc)
      (ev_walk_tab walk size (fun q => q.1 vec) table) (by decide) i2091_l i2096_l (by decide) (by rw [offset_eq]; rfl)
  · have short₂ : ¬scope m₂ a / 4 < (nd m₂ a).length := fun q => short (alt.mp q)
    exact tail (Nat.le_of_not_lt short) (by simpa only [if_neg short] using C₁) (by simpa only [if_neg short₂] using C₂)

theorem variable_vector_of_bounded_table {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (_mode₁ : ctxWrite m₁ a.ctx = 0) (_mode₂ : ctxWrite m₂ a.ctx = 0)
    (vec : (nd m₁ a).kind = kindVector) (size : (el m₁ a).sszSize = 0)
    (walk : peWalk m₁ a r b s₁)
    (L₁ : VariableSeqState e₁ m₁ a u₁ r b s₁ 1630) (L₂ : VariableSeqState e₂ m₂ a u₂ r b s₂ 1630)
    (tail : ∀ {v₁ v₂}, (nd m₁ a).length ≤ scope m₁ a / 4 →
      VariableVectorCheck e₁ m₁ a v₁ r b s₁ 1656 → VariableVectorCheck e₂ m₂ a v₂ r b s₂ 1656 →
      PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ :=
  variable_vector_of_bounded_table_general h₁ h₂ E A vec size walk L₁ L₂ tail

end Ssz.X86_64.ssz_decode_value.DecodePub
