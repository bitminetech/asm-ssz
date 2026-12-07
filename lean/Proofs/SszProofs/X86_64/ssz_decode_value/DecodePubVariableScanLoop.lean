import SszProofs.X86_64.ssz_decode_value.DecodePubRefusalMode
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableScanStep

/-! The offset-validation loop uses only the public table bytes and bounds. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

private theorem unordered_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {s : DState}
    (h : Setup e m a) (G : TracePoint e m a u 2126 s) :
    ∃ t v, DPiece e m a u v t 1 ∧ TracePoint e m a v 2131 s ∧
      v.regs.get .rax = nv Ssz.Status.OFFSET_UNORDERED ∧ t.map Prod.snd = [i2126] := by
  obtain ⟨v, P, C, R, M, _⟩ := h.piece_adv G i2126_l rfl rfl
    (by
      have ac : accessOf i2126 u = [] := by simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      rw [ac]; exact safeAcc_nil _ _)
    (ssz_get_generalized_index.movImmD_step u G.core.fr.live .rax (nv Ssz.Status.OFFSET_UNORDERED) 5)
    (keepR .rax (by decide) _ _) rfl
  exact ⟨_, v, P, C, by rw [R, Regs.get_set_same]; decide, rfl⟩

theorem unordered_same_general {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (G₁ : TracePoint e₁ m₁ a u₁ 2126 s₁) (G₂ : TracePoint e₂ m₂ a u₂ 2126 s₂)
    (bad : walk m₁ a = .error Ssz.Status.OFFSET_UNORDERED) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, R₁, I₁⟩ := unordered_run h₁ G₁
  obtain ⟨t₂, v₂, P₂, C₂, R₂, I₂⟩ := unordered_run h₂ G₂
  have bad₂ : walk m₂ a = .error Ssz.Status.OFFSET_UNORDERED := by
    rw [walk_eq] at bad ⊢
    exact ((walk_same A h₁.entry).1 _).mpr bad
  refine ⟨_, _, _, _, _, P₁, P₂, BodyEnd.refusal C₁.core.fr C₂.core.fr C₁.rip C₂.rip
    (C₁.cur.keepM (pa_meas_of_err h₁.entry bad)) (C₂.cur.keepM (pa_meas_of_err h₂.entry bad₂)) (by decide) R₁ R₂ bad bad₂, ?_⟩
  apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
  · intro i hi
    have : i = i2126 := List.mem_singleton.mp hi
    subst i
    rfl
  · simp [observe, accessList, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem unordered_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (_w₁ : ctxWrite m₁ a.ctx = 0) (_w₂ : ctxWrite m₂ a.ctx = 0)
    (G₁ : TracePoint e₁ m₁ a u₁ 2126 s₁) (G₂ : TracePoint e₂ m₂ a u₂ 2126 s₂)
    (bad : walk m₁ a = .error Ssz.Status.OFFSET_UNORDERED) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ :=
  unordered_same_general h₁ h₂ E A G₁ G₂ bad

private theorem paired_bin_branch {e₁ e₂ : Env} {u₁ u₂ : Cpu} {t₁ t₂ : List (Val × Instr)}
    (E : SameEnv e₁ e₂) {k : BinKind} {g r : GPR} {cc : Cc} {disp : Val} {len : Nat}
    (I₁ : t₁.map Prod.snd = [⟨.bin k .q (.reg g) (.reg r), 3⟩, ⟨.jcc cc disp, len⟩])
    (I₂ : t₂.map Prod.snd = [⟨.bin k .q (.reg g) (.reg r), 3⟩, ⟨.jcc cc disp, len⟩]) :
    SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]

set_option maxHeartbeats 5000000 in
private theorem variable_scan_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b count : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (pos : s₂.pos = s₁.pos) (fit : count < 2 ^ 62) (enc : Ssz.Contract.DecodeValue.pos m₁ a ≤ s₁.pos ∧ s₁.pos + 4 * count ≤ endAddr m₁ a)
    (walk : peWalk m₁ a r b s₁) (size : (el m₁ a).sszSize = 0)
    (nonempty : ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0))
    (table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok count)
    (tail : ∀ {u₁ u₂ k}, checkOffsets m₁ s₁.pos (scope m₁ a) count = .ok () →
      VariableScanAt e₁ m₁ a u₁ r b s₁ count k 1842 → VariableScanAt e₂ m₂ a u₂ r b s₂ count k 1842 →
      PairedRest e₁ e₂ m₁ m₂ a u₁ u₂) (d : Nat) :
    ∀ {u₁ u₂ k}, k + d = count →
      (List.range k).foldlM (ev_F65 m₁ s₁.pos (scope m₁ a) count) () = .ok () →
      VariableScanAt e₁ m₁ a u₁ r b s₁ count k 1798 → VariableScanAt e₂ m₂ a u₂ r b s₂ count k 1798 →
      PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have countFit : count < 2 ^ 64 := by omega
  have enc₂ : Ssz.Contract.DecodeValue.pos m₂ a ≤ s₂.pos ∧ s₂.pos + 4 * count ≤ endAddr m₂ a := by
    rwa [A.cursorPos, pos, A.endAddr]
  induction d with
  | zero =>
    intro u₁ u₂ k done pre L₁ L₂
    obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ :=
      variable_scan_guard_same h₁ h₂ E L₁ L₂ (by omega) countFit
    have le : count ≤ k := by omega
    have check : checkOffsets m₁ s₁.pos (scope m₁ a) count = .ok () := by
      have eqRange : List.range count = List.range k := congrArg List.range (by omega)
      rw [ev_chk_eq, eqRange]
      exact pre
    exact paired_prefix P₁ P₂ O (tail check (by simpa only [if_pos le] using C₁) (by simpa only [if_pos le] using C₂))
  | succ d ih =>
    intro u₁ u₂ k remaining pre L₁ L₂
    have lt : k < count := by omega
    obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ :=
      variable_scan_guard_same h₁ h₂ E L₁ L₂ (by omega) countFit
    apply paired_prefix P₁ P₂ O
    have K₁ : VariableScanAt e₁ m₁ a v₁ r b s₁ count k 1803 := by simpa only [if_neg (Nat.not_le_of_gt lt)] using C₁
    have K₂ : VariableScanAt e₂ m₂ a v₂ r b s₂ count k 1803 := by simpa only [if_neg (Nat.not_le_of_gt lt)] using C₂
    obtain ⟨x₁, y₁, Q₁, B₁, I₁, A₁⟩ := variable_scan_entry_run h₁ K₁ lt countFit enc
    obtain ⟨x₂, y₂, Q₂, B₂, I₂, A₂⟩ := variable_scan_entry_run h₂ K₂ lt countFit enc₂
    have S : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
      apply ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E I₁ I₂
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> rfl
      · rw [I₁] at A₁
        rw [I₂] at A₂
        rw [A₁, A₂, pos]
    apply paired_prefix Q₁ Q₂ S
    have eq₁ : u32At m₂ (s₂.pos + 4 * k) = u32At m₁ (s₁.pos + 4 * k) := by
      rw [pos]
      exact A.offset32 (by omega)
    by_cases last : count ≤ k + 1
    · have L₁' : VariableScanEntry e₁ m₁ a y₁ r b s₁ count k 1833 := by simpa only [if_pos last] using B₁
      have L₂' : VariableScanEntry e₂ m₂ a y₂ r b s₂ count k 1833 := by simpa only [if_pos last] using B₂
      obtain ⟨p₁, z₁, R₁, D₁, J₁⟩ := variable_scan_last_run h₁ L₁'
      obtain ⟨p₂, z₂, R₂, D₂, J₂⟩ := variable_scan_last_run h₂ L₂'
      apply paired_prefix R₁ R₂ (paired_bin_branch E J₁ J₂)
      have step : ev_F65 m₁ s₁.pos (scope m₁ a) count () k =
          if scope m₁ a < u32At m₁ (s₁.pos + 4 * k) then .error Ssz.Status.OFFSET_PAST_SCOPE else .ok () := by
        unfold ev_F65; rw [if_neg (by omega)]
      have alt : scope m₂ a < u32At m₂ (s₂.pos + 4 * k) ↔ scope m₁ a < u32At m₁ (s₁.pos + 4 * k) := by rw [A.scope, eq₁]
      by_cases past : scope m₁ a < u32At m₁ (s₁.pos + 4 * k)
      · have check : checkOffsets m₁ s₁.pos (scope m₁ a) count = .error Ssz.Status.OFFSET_PAST_SCOPE := by
          rw [ev_chk_eq]; exact ev_fold_err _ lt pre (by rw [step, if_pos past])
        exact paired_refusal_any h₁ h₂ E A D₁.table.state.core D₂.table.state.core
          D₁.table.state.cursor D₂.table.state.cursor
          (by simpa only [if_pos past] using D₁.table.state.pc) (by simpa only [if_pos (alt.mpr past)] using D₂.table.state.pc)
          (ev_walk_chk walk size nonempty table check) (by decide) i2119_l i2124_l (by decide) (by rw [offset_eq]; rfl)
      · have noPast₂ : ¬scope m₂ a < u32At m₂ (s₂.pos + 4 * k) := fun q => past (alt.mp q)
        have check : checkOffsets m₁ s₁.pos (scope m₁ a) count = .ok () := by
          have eqRange : List.range count = List.range (k + 1) := congrArg List.range (by omega)
          rw [ev_chk_eq, eqRange]
          exact ev_fold_succ _ k pre (by rw [step, if_neg past])
        exact tail check (by simpa only [if_neg past] using D₁) (by simpa only [if_neg noPast₂] using D₂)
    · have nlt := Nat.lt_of_not_ge last
      have L₁' : VariableScanEntry e₁ m₁ a y₁ r b s₁ count k 1815 := by simpa only [if_neg last] using B₁
      have L₂' : VariableScanEntry e₂ m₂ a y₂ r b s₂ count k 1815 := by simpa only [if_neg last] using B₂
      obtain ⟨p₁, z₁, R₁, D₁, J₁, B₁'⟩ := variable_scan_next_run h₁ L₁' nlt enc
      obtain ⟨p₂, z₂, R₂, D₂, J₂, B₂'⟩ := variable_scan_next_run h₂ L₂' nlt enc₂
      have T : SameObs e₁ e₂ (observe y₁ (p₁.map Prod.snd)) (observe y₂ (p₂.map Prod.snd)) := by
        apply ssz_subtree_root.sameObs_block (s₁ := y₁) (s₂ := y₂) E J₁ J₂
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> rfl
        · rw [J₁] at B₁'
          rw [J₂] at B₂'
          rw [B₁', B₂', pos]
      apply paired_prefix R₁ R₂ T
      have eq₂ : u32At m₂ (s₂.pos + 4 * (k + 1)) = u32At m₁ (s₁.pos + 4 * (k + 1)) := by
        rw [pos]
        exact A.offset32 (by omega)
      have alt : u32At m₂ (s₂.pos + 4 * (k + 1)) < u32At m₂ (s₂.pos + 4 * k) ↔
          u32At m₁ (s₁.pos + 4 * (k + 1)) < u32At m₁ (s₁.pos + 4 * k) := by rw [eq₁, eq₂]
      have step : ev_F65 m₁ s₁.pos (scope m₁ a) count () k =
          if u32At m₁ (s₁.pos + 4 * (k + 1)) < u32At m₁ (s₁.pos + 4 * k) then .error Ssz.Status.OFFSET_UNORDERED
          else .ok () := by unfold ev_F65; rw [if_pos nlt]
      by_cases bad : u32At m₁ (s₁.pos + 4 * (k + 1)) < u32At m₁ (s₁.pos + 4 * k)
      · have bad₁ : checkOffsets m₁ s₁.pos (scope m₁ a) count = .error Ssz.Status.OFFSET_UNORDERED := by
          rw [ev_chk_eq]; exact ev_fold_err _ lt pre (by rw [step, if_pos bad])
        exact unordered_same_general h₁ h₂ E A
          ⟨D₁.scan.table.state.core, D₁.scan.table.state.cursor, by simpa only [if_pos bad] using D₁.scan.table.state.pc⟩
          ⟨D₂.scan.table.state.core, D₂.scan.table.state.cursor, by simpa only [if_pos (alt.mpr bad)] using D₂.scan.table.state.pc⟩
          (ev_walk_chk walk size nonempty table bad₁)
      · have noBad₂ : ¬u32At m₂ (s₂.pos + 4 * (k + 1)) < u32At m₂ (s₂.pos + 4 * k) := fun q => bad (alt.mp q)
        have D₁' : VariableScanPair e₁ m₁ a z₁ r b s₁ count k 1828 := by simpa only [if_neg bad] using D₁
        have D₂' : VariableScanPair e₂ m₂ a z₂ r b s₂ count k 1828 := by simpa only [if_neg noBad₂] using D₂
        obtain ⟨q₁, c₁, Z₁, N₁, U₁⟩ := variable_scan_advance_run h₁ D₁'
        obtain ⟨q₂, c₂, Z₂, N₂, U₂⟩ := variable_scan_advance_run h₂ D₂'
        have U : SameObs e₁ e₂ (observe z₁ (q₁.map Prod.snd)) (observe z₂ (q₂.map Prod.snd)) := by
          apply ssz_subtree_root.sameObs_block (s₁ := z₁) (s₂ := z₂) E U₁ U₂
          · intro i hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl <;> rfl
          · simp [observe, accessList, accessOf_movReg, accessOf_jmp]
        exact paired_prefix Z₁ Z₂ U (ih (by omega) (ev_fold_succ _ k pre (by rw [step, if_neg bad])) N₁ N₂)

theorem variable_scan_of_children_general {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b count : Nat} {s₁ s₂ : DState} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (eqPos : s₂.pos = s₁.pos) (p₁ : pos m₁ a ≤ s₁.pos) (fit : count < 2 ^ 62)
    (walk : peWalk m₁ a r b s₁) (size : (el m₁ a).sszSize = 0)
    (nonempty : ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0))
    (table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok count)
    (L₁ : VariableTableReady e₁ m₁ a u₁ r b s₁ count 1791) (L₂ : VariableTableReady e₂ m₂ a u₂ r b s₂ count 1791)
    (tail : ∀ {v₁ v₂ k}, checkOffsets m₁ s₁.pos (scope m₁ a) count = .ok () →
      VariableScanAt e₁ m₁ a v₁ r b s₁ count k 1842 → VariableScanAt e₂ m₂ a v₂ r b s₂ count k 1842 →
      PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ := variable_table_init_same h₁ h₂ E L₁ L₂
  exact paired_prefix P₁ P₂ O (variable_scan_loop h₁ h₂ E A eqPos fit ⟨p₁, ev_tab_fit table⟩ walk size nonempty table
    tail count (by simp) (by rfl) C₁ C₂)

theorem variable_scan_of_children {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b count : Nat} {s₁ s₂ : DState} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (_w₁ : ctxWrite m₁ a.ctx = 0) (_w₂ : ctxWrite m₂ a.ctx = 0)
    (eqPos : s₂.pos = s₁.pos) (p₁ : pos m₁ a ≤ s₁.pos) (fit : count < 2 ^ 62)
    (walk : peWalk m₁ a r b s₁) (size : (el m₁ a).sszSize = 0)
    (nonempty : ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0))
    (table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok count)
    (L₁ : VariableTableReady e₁ m₁ a u₁ r b s₁ count 1791) (L₂ : VariableTableReady e₂ m₂ a u₂ r b s₂ count 1791)
    (tail : ∀ {v₁ v₂ k}, checkOffsets m₁ s₁.pos (scope m₁ a) count = .ok () →
      VariableScanAt e₁ m₁ a v₁ r b s₁ count k 1842 → VariableScanAt e₂ m₂ a v₂ r b s₂ count k 1842 →
      PairedRest e₁ e₂ m₁ m₂ a v₁ v₂) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ :=
  variable_scan_of_children_general h₁ h₂ E A eqPos p₁ fit walk size nonempty table L₁ L₂ tail

end Ssz.X86_64.ssz_decode_value.DecodePub
