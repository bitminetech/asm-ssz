import SszProofs.X86_64.ssz_decode_value.DecodePubVariableTable

/-! At the common offset-table loop, the count is loaded and the index starts at zero. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (ae_sub)

structure VariableScanAt (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState)
    (count k j : Nat) : Prop where
  table : VariableTableReady e m a u r b s count j
  countReg : u.regs.get .r8 = nv count
  indexReg : u.regs.get .rcx = nv k

private theorem table_init_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b count : Nat} {s : DState}
    (h : Setup e m a) (L : VariableTableReady e m a u r b s count 1791) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableScanAt e m a v r b s count 0 1798 ∧ t.map Prod.snd = [i1791, i1796] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x50#64, 8⟩] := by
  have G : TracePoint e m a u 1791 s := ⟨L.state.core, L.state.cursor, L.state.pc⟩
  obtain ⟨safe, word⟩ := h.rdS G.core 0x50 (by decide)
  obtain ⟨w, P, C, R, M, _⟩ := h.piece_adv G i1791_l rfl rfl
    (by rw [accessOf_load u 5 .r8 .rsp 0x50#64]; exact safe)
    (movLoad_step u G.core.fr.live .r8 .rsp 0x50#64 5) (keepR .r8 (by decide) _ _) rfl
  have empty : accessOf i1796 w = [] := by simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨v, Q, F, R', M', _⟩ := h.piece_adv C i1796_l rfl rfl
    (by rw [empty]; exact safeAcc_nil _ _)
    (zeroD_step w C.core.fr.live .rcx 2) (keepR .rcx (by decide) _ _) (df_logic _ _ _ _)
  have reg (g : GPR) (h₁ : g ≠ .r8) (h₂ : g ≠ .rcx) : v.regs.get g = u.regs.get g := by
    rw [R', Regs.get_set_ne _ _ _ _ h₂.symm, R, Regs.get_set_ne _ _ _ _ h₁.symm]
  have cnt : v.regs.get .r8 = nv count := by
    rw [R', Regs.get_set_ne _ _ _ _ (by decide), R, Regs.get_set_same, word]; exact L.countLocal
  have idx : v.regs.get .rcx = nv 0 := by rw [R', Regs.get_set_same]; rfl
  have mem := M'.trans M
  have A : accessList (observe u [i1791]) = [⟨false, SP e + 0x50#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, G.core.fr.rsp]
  have B : accessList (observe w [i1796]) = [] := by simp [observe, accessList, empty]
  exact ⟨_, _, P.append Q, ⟨⟨⟨F.core, F.rip, F.cur, (reg _ (by decide) (by decide)).trans L.state.dest,
    (reg _ (by decide) (by decide)).trans L.state.base, (reg _ (by decide) (by decide)).trans L.state.scope,
    by rw [mem, L.state.localElement]⟩, (reg _ (by decide) (by decide)).trans L.tableReg,
    by unfold lw; rw [mem]; exact L.countLocal⟩, cnt, idx⟩, rfl,
    by simpa only [List.append_nil] using piece_access_append P Q A B⟩

theorem variable_table_init_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b count : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : VariableTableReady e₁ m₁ a u₁ r b s₁ count 1791) (L₂ : VariableTableReady e₂ m₂ a u₂ r b s₂ count 1791) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 2 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 2 ∧
      VariableScanAt e₁ m₁ a v₁ r b s₁ count 0 1798 ∧ VariableScanAt e₂ m₂ a v₂ r b s₂ count 0 1798 ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := table_init_run h₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := table_init_run h₂ L₂
  refine ⟨_, _, _, _, P₁, P₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
    rw [A₁, A₂, sp]

private theorem scan_guard_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b count k : Nat} {s : DState}
    (h : Setup e m a) (L : VariableScanAt e m a u r b s count k 1798) (kFit : k < 2 ^ 64) (countFit : count < 2 ^ 64) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableScanAt e m a v r b s count k (if count ≤ k then 1842 else 1803) ∧
      t.map Prod.snd = [i1798, i1801] := by
  have C := L.table.state.core
  obtain ⟨t, v, P, F, M, R, ip, I⟩ := compare_dispatch h C i1798_l L.table.state.pc rfl rfl
    (accessOf_binRegReg u 3 .cmp .q .rcx .r8) (cmpRegReg_step u C.fr.live .rcx .r8 3)
    i1801_l (T := 1842) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.ae.eval (Flags.sub .q (u.regs.get .rcx) (u.regs.get .r8) u.flags) =
      decide (count ≤ k) := by rw [ae_sub, L.indexReg, L.countReg, toNat_ofNat_lt kFit, toNat_ofNat_lt countFit]
  rw [flag] at ip
  have pc : v.rip = pcOf dv e.link (if count ≤ k then 1842 else 1803) := by
    by_cases le : count ≤ k <;> simpa [le] using ip
  exact ⟨_, _, P, ⟨⟨⟨F, pc, CurAt.same L.table.state.cursor M, by rw [R, L.table.state.dest],
    by rw [R, L.table.state.base], by rw [R, L.table.state.scope], by rw [M, L.table.state.localElement]⟩,
    by rw [R, L.table.tableReg], by unfold lw; rw [M]; exact L.table.countLocal⟩,
    by rw [R, L.countReg], by rw [R, L.indexReg]⟩, I⟩

theorem variable_scan_guard_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b count k : Nat} {s₁ s₂ : DState} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : VariableScanAt e₁ m₁ a u₁ r b s₁ count k 1798) (L₂ : VariableScanAt e₂ m₂ a u₂ r b s₂ count k 1798)
    (kFit : k < 2 ^ 64) (countFit : count < 2 ^ 64) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 2 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 2 ∧
      VariableScanAt e₁ m₁ a v₁ r b s₁ count k (if count ≤ k then 1842 else 1803) ∧
      VariableScanAt e₂ m₂ a v₂ r b s₂ count k (if count ≤ k then 1842 else 1803) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, P₁, C₁, I₁⟩ := scan_guard_run h₁ L₁ kFit countFit
  obtain ⟨t₂, v₂, P₂, C₂, I₂⟩ := scan_guard_run h₂ L₂ kFit countFit
  refine ⟨_, _, _, _, P₁, P₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]

end Ssz.X86_64.ssz_decode_value.DecodePub
