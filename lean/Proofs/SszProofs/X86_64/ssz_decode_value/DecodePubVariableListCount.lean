import SszProofs.X86_64.ssz_decode_value.DecodePubVariableListOffset

/-! The accepted first offset yields a public count. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (a_sub shrI_step)

structure VariableListCount (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  start : VariableListOffset e m a u r b s j
  countReg : u.regs.get .rdx = nv (u32At m s.pos / 4)

set_option maxHeartbeats 3000000 in
theorem list_count_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableListOffset e m a u r b s 1755) :
    ∃ t v, DPiece e m a u v t 4 ∧
      VariableListCount e m a v r b s (if (nd m a).length < u32At m s.pos / 4 then 2056 else 1773) ∧
      t.map Prod.snd = [i1755, i1758, i1762, i1767] ∧ accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv a.node + 8#64, 8⟩] := by
  have G : TracePoint e m a u 1755 s := ⟨L.span.state.core, L.span.state.cursor, L.span.state.pc⟩
  have fit : u32At m s.pos < 2 ^ 64 := by have := ev_u32_lt m s.pos; omega
  obtain ⟨w₁, P₁, F₁, R₁, M₁, _⟩ := h.piece_adv G i1755_l rfl rfl
    (by rw [accessOf_movReg u 3 .rdx .rax]; exact safeAcc_nil _ _)
    (movReg_step u G.core.fr.live .rdx .rax 3) (keepR .rdx (by decide) _ _) rfl
  have empty : accessOf i1758 w₁ = [] := by simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨w₂, P₂, F₂, R₂, M₂, _⟩ := h.piece_adv F₁ i1758_l rfl rfl
    (by rw [empty]; exact safeAcc_nil _ _)
    (shrI_step w₁ F₁.core.fr.live .rdx 0x02#8 4 (by decide)) (keepR .rdx (by decide) _ _)
    (df_shift _ _ _ _ _ _ _ _ _)
  have x₂ : w₂.regs.get .rdx = nv (u32At m s.pos / 4) := by
    rw [R₂, Regs.get_set_same, R₁, Regs.get_set_same, L.offsetReg]
    exact shr2 fit
  obtain ⟨safe, word⟩ := h.piece_rdN F₂ h.nodeIdx_lt (h.selfN F₂.core) 8 (by omega)
  obtain ⟨w₃, P₃, F₃, R₃, M₃, fl₃⟩ := h.piece_adv F₂ i1762_l rfl rfl
    (by rw [Acc2.cmpRM w₂ 5 .rdx .r12 0x8#64]; exact safe)
    (cmpRMq_step w₂ F₂.core.fr.live .rdx .r12 0x8#64 5) (keepR0 _) (df_sub _ _ _ _)
  have flag : Cc.a.eval w₃.flags = decide ((nd m a).length < u32At m s.pos / 4) := by
    have lenWord : w₂.mem.readSize .q (w₂.regs.get .r12 + 0x8#64) = nv (nd m a).length := word
    rw [fl₃, a_sub, x₂, lenWord, toNat_ofNat_lt (nd_length_lt m a), toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) fit)]
  let target := if (nd m a).length < u32At m s.pos / 4 then 2056 else 1773
  have jump : ∃ t v, DPiece e m a w₃ v t 1 ∧ TracePoint e m a v target s ∧
      v.regs = w₃.regs ∧ v.mem = w₃.mem ∧ t.map Prod.snd = [i1767] := by
    by_cases tooMany : (nd m a).length < u32At m s.pos / 4
    · obtain ⟨Q, C⟩ := h.piece_jt F₃ i1767_l 2056 (by decide) (by rw [offset_eq]; rfl) (by rw [flag]; simp [tooMany])
      exact ⟨_, _, Q, by simpa only [target, if_pos tooMany] using C, rfl, rfl, rfl⟩
    · obtain ⟨Q, C⟩ := h.piece_jf F₃ i1767_l (by rw [flag]; simp [tooMany])
      exact ⟨_, _, Q, by simpa only [target, if_neg tooMany] using C, rfl, rfl, rfl⟩
  obtain ⟨x, v, Q, C, R, M, I⟩ := jump
  have regs (g : GPR) (ne : g ≠ .rdx) : v.regs.get g = u.regs.get g := by
    rw [R, R₃, R₂, Regs.get_set_ne _ _ _ _ ne.symm, R₁, Regs.get_set_ne _ _ _ _ ne.symm]
  have mem := M.trans (M₃.trans (M₂.trans M₁))
  have A₁ : accessList (observe u [i1755]) = [] := by simp [observe, accessList, accessOf_movReg]
  have A₂ : accessList (observe w₁ [i1758]) = [] := by simp [observe, accessList, empty]
  have A₃ : accessList (observe w₂ [i1762]) = [⟨false, nv a.node + 8#64, 8⟩] := by
    simp [observe, accessList, Acc2.cmpRM, F₂.core.r12]
  have A₄ : accessList (observe w₃ (x.map Prod.snd)) = [] := by simp [I, observe, accessList, accessOf_jcc]
  have B := P₁.append P₂
  have B' := B.append P₃
  refine ⟨_, _, B'.append Q, ⟨⟨⟨⟨C.core, C.rip, C.cur, (regs _ (by decide)).trans L.span.state.dest,
    (regs _ (by decide)).trans L.span.state.base, (regs _ (by decide)).trans L.span.state.scope,
    by rw [mem, L.span.state.localElement]⟩, (regs _ (by decide)).trans L.span.tableReg⟩,
    (regs _ (by decide)).trans L.offsetReg⟩, by rw [R, R₃, x₂]⟩, ?_, ?_⟩
  · change ([(u.rip, i1755), (w₁.rip, i1758), (w₂.rip, i1762)] ++ x).map Prod.snd = _
    simp [I]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append B' Q (piece_access_append B P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃) A₄

end Ssz.X86_64.ssz_decode_value.DecodePub
