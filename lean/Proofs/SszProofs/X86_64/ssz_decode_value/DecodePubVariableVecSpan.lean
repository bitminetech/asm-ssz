import SszProofs.X86_64.ssz_decode_value.DecodePubRefusalMode
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableVector

/-! The variable vector checks that its complete offset table lies in the input. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (shlI_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

structure VariableVectorSpan (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  state : VariableSeqState e m a u r b s j
  bytesReg : u.regs.get .rax = nv (4 * (nd m a).length)
  tableReg : u.regs.get .rsi = nv s.pos
  lengthLocal : lw e u 0x50 = nv (nd m a).length

set_option maxHeartbeats 3500000 in
private theorem vector_span_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableVectorCheck e m a u r b s 1656)
    (bound : (nd m a).length ≤ scope m a / 4) (valid : s.pos ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 6 ∧
      VariableVectorSpan e m a v r b s (if endAddr m a - s.pos < 4 * (nd m a).length then 2035 else 1680) ∧
      t.map Prod.snd = [i1656, i1660, i1664, i1668, i1671, i1674] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.cursor + 0#64, 8⟩, ⟨false, nv a.ctx + 0x18#64, 8⟩] := by
  have byteFit : 4 * (nd m a).length < 2 ^ 64 := by have := sc_lt m a; omega
  have endFit : endAddr m a < 2 ^ 64 := by have := (enc_fit h.entry).2; omega
  have G : TracePoint e m a u 1656 s := ⟨L.state.core, L.state.cursor, L.state.pc⟩
  have empty : accessOf i1656 u = [] := by
    simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨v₁, P₁, G₁, R₁, M₁, _⟩ := h.piece_adv G i1656_l rfl rfl
    (by rw [empty]; exact safeAcc_nil _ _)
    (shlI_step u G.core.fr.live .rax 0x02#8 4 (by decide)) (keepR .rax (by decide) _ _)
    (df_shift _ _ _ _ _ _ _ _ _)
  have x₁ : v₁.regs.get .rax = nv (4 * (nd m a).length) := by
    rw [R₁, Regs.get_set_same, L.lengthReg]; exact shl2 byteFit
  have ku₁ : v₁.mem.readSize .q (nv (a.cursor + 0)) = nv s.pos := by
    rw [Nat.add_zero, u64_read v₁.mem.read v₁.mem (fun _ => rfl), G₁.cur.pos]
  have rd₁ : ∀ i < 8, Allowed m a false (nv (a.cursor + 0) + BitVec.ofNat 64 i) :=
    fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (by
      simpa only [Nat.add_zero, BitVec.add_zero] using h.cursor_byte 0 i (Or.inl rfl) hi)))
  obtain ⟨t₂, v₂, P₂, C₂, M₂, ip₂, R₂⟩ := h.pa_load (X := a.cursor) (k := 0) (V := s.pos)
    G₁.core i1660_l G₁.rip (by decide) G₁.core.fr.r13 rd₁ ku₁
  have y₂ : v₂.regs.get .rsi = nv s.pos := by rw [R₂, Regs.get_set_same]
  have x₂ : v₂.regs.get .rax = nv (4 * (nd m a).length) := by rw [R₂, Regs.get_set_ne _ _ _ _ (by decide), x₁]
  have G₂ : TracePoint e m a v₂ 1664 s := ⟨C₂, CurAt.same G₁.cur M₂, ip₂⟩
  obtain ⟨t₃, v₃, P₃, C₃, M₃, ip₃, R₃⟩ := h.pa_load (X := a.ctx) (k := 0x18) (V := endAddr m a)
    C₂ i1664_l ip₂ (by decide) C₂.rbx (h.pa_ctx_allowed 0x18 (by decide)) (h.pa_ctx_read G₂.cur 0x18 (by decide))
  have G₃ : TracePoint e m a v₃ 1668 s := ⟨C₃, CurAt.same G₂.cur M₃, ip₃⟩
  have z₃ : v₃.regs.get .rdx = nv (endAddr m a) := by rw [R₃, Regs.get_set_same]
  have y₃ : v₃.regs.get .rsi = nv s.pos := by rw [R₃, Regs.get_set_ne _ _ _ _ (by decide), y₂]
  obtain ⟨v₄, P₄, G₄, R₄, M₄, _⟩ := h.piece_adv G₃ i1668_l rfl rfl
    (by rw [accessOf_binRegReg v₃ 3 .sub .q .rdx .rsi]; exact safeAcc_nil _ _)
    (subRR_step v₃ C₃.fr.live .rdx .rsi 3) (keepR .rdx (by decide) _ _) (df_sub _ _ _ _)
  have z₄ : v₄.regs.get .rdx = nv (endAddr m a - s.pos) := by
    rw [R₄, Regs.get_set_same, z₃, y₃]; exact nv_sub valid endFit
  have x₄ : v₄.regs.get .rax = nv (4 * (nd m a).length) := by
    rw [R₄, Regs.get_set_ne _ _ _ _ (by decide), R₃, Regs.get_set_ne _ _ _ _ (by decide), x₂]
  have y₄ : v₄.regs.get .rsi = nv s.pos := by rw [R₄, Regs.get_set_ne _ _ _ _ (by decide), y₃]
  obtain ⟨t₅, v, P₅, C, M₅, R₅, ip, I₅⟩ := compare_dispatch h G₄.core i1671_l G₄.rip rfl rfl
    (accessOf_binRegReg v₄ 3 .cmp .q .rdx .rax) (cmpRegReg_step v₄ G₄.core.fr.live .rdx .rax 3)
    i1674_l (T := 2035) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.b.eval (Flags.sub .q (v₄.regs.get .rdx) (v₄.regs.get .rax) v₄.flags) =
      decide (endAddr m a - s.pos < 4 * (nd m a).length) := by
    rw [Ssz.X86_64.ssz_decode_value.b_sub, z₄, x₄, toNat_ofNat_lt (by omega), toNat_ofNat_lt byteFit]
  rw [flag] at ip
  have pc : v.rip = pcOf dv e.link (if endAddr m a - s.pos < 4 * (nd m a).length then 2035 else 1680) := by
    by_cases short : endAddr m a - s.pos < 4 * (nd m a).length <;> simpa [short] using ip
  have regs (g : GPR) (ha : g ≠ .rax) (hs : g ≠ .rsi) (hd : g ≠ .rdx) : v.regs.get g = u.regs.get g := by
    rw [R₅, R₄, Regs.get_set_ne _ _ _ _ hd.symm, R₃, Regs.get_set_ne _ _ _ _ hd.symm,
      R₂, Regs.get_set_ne _ _ _ _ hs.symm, R₁, Regs.get_set_ne _ _ _ _ ha.symm]
  have M := M₅.trans (M₄.trans (M₃.trans (M₂.trans M₁)))
  have I₂ := mapped_one P₂ G₁.core G₁.rip i1660_l
  have I₃ := mapped_one P₃ C₂ ip₂ i1664_l
  have A₁ : accessList (observe u [i1656]) = [] := by simp [observe, accessList, empty]
  have A₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [⟨false, nv a.cursor + 0#64, 8⟩] := by
    simp [I₂, observe, accessList, accessOf_load, G₁.core.fr.r13]
  have A₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [⟨false, nv a.ctx + 0x18#64, 8⟩] := by
    simp [I₃, observe, accessList, accessOf_load, C₂.rbx]
  have A₄ : accessList (observe v₃ [i1668]) = [] := by simp [observe, accessList, accessOf_binRegReg]
  have A₅ : accessList (observe v₄ (t₅.map Prod.snd)) = [] := by
    simp [I₅, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have Q := P₁.append P₂
  have Q' := Q.append P₃
  have Q'' := Q'.append P₄
  refine ⟨_, _, Q''.append P₅, ⟨⟨C, pc, CurAt.same L.state.cursor M, (regs _ (by decide) (by decide) (by decide)).trans L.state.dest,
    (regs _ (by decide) (by decide) (by decide)).trans L.state.base, (regs _ (by decide) (by decide) (by decide)).trans L.state.scope,
    by rw [M, L.state.localElement]⟩, by rw [R₅, x₄], by rw [R₅, y₄], by unfold lw; rw [M]; exact L.lengthLocal⟩,
    ?_, ?_⟩
  · simp only [List.map_append, I₂, I₃, I₅, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append Q'' P₅ (piece_access_append Q' P₄
        (piece_access_append Q P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃) A₄) A₅


set_option maxHeartbeats 3000000 in
theorem variable_vector_of_first_offset_general {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (vec : (nd m₁ a).kind = kindVector) (size : (el m₁ a).sszSize = 0)
    (bound : (nd m₁ a).length ≤ scope m₁ a / 4) (pos : s₂.pos = s₁.pos)
    (valid : s₁.pos ≤ endAddr m₁ a) (walk : peWalk m₁ a r b s₁)
    (L₁ : VariableVectorCheck e₁ m₁ a u₁ r b s₁ 1656) (L₂ : VariableVectorCheck e₂ m₂ a u₂ r b s₂ 1656)
    (tail : ∀ {v₁ v₂}, 4 * (nd m₁ a).length ≤ endAddr m₁ a - s₁.pos →
      VariableVectorSpan e₁ m₁ a v₁ r b s₁ 1680 → VariableVectorSpan e₂ m₂ a v₂ r b s₂ 1680 →
      PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have bound₂ : (nd m₂ a).length ≤ scope m₂ a / 4 := by rwa [node, A.scope]
  have valid₂ : s₂.pos ≤ endAddr m₂ a := by rwa [pos, A.endAddr]
  obtain ⟨t₁, v₁, P₁, C₁, I₁, Q₁⟩ := vector_span_run h₁ L₁ bound valid
  obtain ⟨t₂, v₂, P₂, C₂, I₂, Q₂⟩ := vector_span_run h₂ L₂ bound₂ valid₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at Q₁
      rw [I₂] at Q₂
      rw [Q₁, Q₂]
  apply paired_prefix P₁ P₂ O
  have alt : endAddr m₂ a - s₂.pos < 4 * (nd m₂ a).length ↔ endAddr m₁ a - s₁.pos < 4 * (nd m₁ a).length := by
    rw [A.endAddr, pos, node]
  by_cases short : endAddr m₁ a - s₁.pos < 4 * (nd m₁ a).length
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.TRUNCATED := by
      unfold varTable
      rw [if_pos vec, if_neg (by omega), if_pos (by omega)]
    exact paired_refusal_any h₁ h₂ E A C₁.state.core C₂.state.core C₁.state.cursor C₂.state.cursor
      (by simpa only [if_pos short] using C₁.state.pc) (by simpa only [if_pos (alt.mpr short)] using C₂.state.pc)
      (ev_walk_tab walk size (fun q => q.1 vec) table) (by decide) i2035_l i2040_l (by decide) (by rw [offset_eq]; rfl)
  · have short₂ : ¬endAddr m₂ a - s₂.pos < 4 * (nd m₂ a).length := fun q => short (alt.mp q)
    exact tail (Nat.le_of_not_lt short) (by simpa only [if_neg short] using C₁) (by simpa only [if_neg short₂] using C₂)

theorem variable_vector_of_first_offset {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (_mode₁ : ctxWrite m₁ a.ctx = 0) (_mode₂ : ctxWrite m₂ a.ctx = 0)
    (vec : (nd m₁ a).kind = kindVector) (size : (el m₁ a).sszSize = 0)
    (bound : (nd m₁ a).length ≤ scope m₁ a / 4) (pos : s₂.pos = s₁.pos)
    (valid : s₁.pos ≤ endAddr m₁ a) (walk : peWalk m₁ a r b s₁)
    (L₁ : VariableVectorCheck e₁ m₁ a u₁ r b s₁ 1656) (L₂ : VariableVectorCheck e₂ m₂ a u₂ r b s₂ 1656)
    (tail : ∀ {v₁ v₂}, 4 * (nd m₁ a).length ≤ endAddr m₁ a - s₁.pos →
      VariableVectorSpan e₁ m₁ a v₁ r b s₁ 1680 → VariableVectorSpan e₂ m₂ a v₂ r b s₂ 1680 →
      PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ :=
  variable_vector_of_first_offset_general h₁ h₂ E A vec size bound pos valid walk L₁ L₂ tail

end Ssz.X86_64.ssz_decode_value.DecodePub
