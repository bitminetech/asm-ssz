import SszProofs.X86_64.ssz_decode_value.DecodePubVariableListCount

/-! The accepted list count is saved and its entire offset table is bounded by the input. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (a_sub)

set_option maxHeartbeats 3000000 in
theorem list_table_span_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableListCount e m a u r b s 1773) (valid : s.pos ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 4 ∧ VariableTableReady e m a v r b s (u32At m s.pos / 4)
        (if endAddr m a < s.pos + u32At m s.pos then 2035 else 1791) ∧
      t.map Prod.snd = [i1773, i1778, i1781, i1785] ∧ accessList (observe u (t.map Prod.snd)) =
        [⟨true, SP e + 0x50#64, 8⟩, ⟨false, nv a.ctx + 0x18#64, 8⟩] := by
  have C := L.start.span.state
  have G : TracePoint e m a u 1773 s := ⟨C.core, C.cursor, C.pc⟩
  have encEnd := (enc_fit h.entry).2
  have offFit := ev_u32_lt m s.pos
  obtain ⟨w₁, P₁, F₁, R₁, _, store, frame⟩ := h.piece_advS G h.regionOffStack i1773_l rfl rfl 0x50
    (Or.inr ⟨by omega, by omega⟩) (h.rsp_add G.core 0x50)
    (by rw [accessOf_store u 5 .rsp .rdx 0x50#64]; simp)
    (movStore_step u G.core.fr.live .rdx .rsp 0x50#64 5) rfl
  obtain ⟨w₂, P₂, F₂, R₂, M₂, _⟩ := h.piece_adv F₁ i1778_l rfl rfl
    (by rw [accessOf_binRegReg w₁ 3 .add .q .rax .rsi]; exact safeAcc_nil _ _)
    (ssz_get_generalized_index.addRR_step w₁ F₁.core.fr.live .rax .rsi 3)
    (keepR .rax (by decide) _ _) (df_add _ _ _ _)
  have x₂ : w₂.regs.get .rax = nv (s.pos + u32At m s.pos) := by
    rw [R₂, Regs.get_set_same, R₁, L.start.span.tableReg, L.start.offsetReg, ← BitVec.ofNat_add, Nat.add_comm]
  have rd : w₂.mem.readSize .q (nv (a.ctx + 0x18)) = nv (endAddr m a) := h.pa_ctx_read F₂.cur 0x18 (by decide)
  have addr : w₂.regs.get .rbx + 0x18#64 = nv (a.ctx + 0x18) := by rw [F₂.core.rbx, ← BitVec.ofNat_add]
  have safe : SafeAcc e (Allowed m a) (accessOf i1781 w₂) := by
    rw [Acc2.cmpRM w₂ 4 .rax .rbx 0x18#64, addr]
    exact h.sf1 (fun i hi => Or.inr (Or.inr (h.pa_ctx_allowed 0x18 (by decide) i hi)))
  obtain ⟨w₃, P₃, F₃, R₃, M₃, fl₃⟩ := h.piece_adv F₂ i1781_l rfl rfl safe
    (cmpRMq_step w₂ F₂.core.fr.live .rax .rbx 0x18#64 4) (keepR0 _) (df_sub _ _ _ _)
  have flag : Cc.a.eval w₃.flags = decide (endAddr m a < s.pos + u32At m s.pos) := by
    rw [fl₃, a_sub, x₂, addr, rd, toNat_ofNat_lt (show endAddr m a < 2 ^ 64 by omega),
      toNat_ofNat_lt (show s.pos + u32At m s.pos < 2 ^ 64 by omega)]
  let target := if endAddr m a < s.pos + u32At m s.pos then 2035 else 1791
  have jump : ∃ t v, DPiece e m a w₃ v t 1 ∧ TracePoint e m a v target s ∧ v.regs = w₃.regs ∧ v.mem = w₃.mem ∧
      t.map Prod.snd = [i1785] := by
    by_cases short : endAddr m a < s.pos + u32At m s.pos
    · obtain ⟨Q, D⟩ := h.piece_jt F₃ i1785_l 2035 (by decide) (by rw [offset_eq]; rfl) (by rw [flag]; simp [short])
      exact ⟨_, _, Q, by simpa only [target, if_pos short] using D, rfl, rfl, rfl⟩
    · obtain ⟨Q, D⟩ := h.piece_jf F₃ i1785_l (by rw [flag]; simp [short])
      exact ⟨_, _, Q, by simpa only [target, if_neg short] using D, rfl, rfl, rfl⟩
  obtain ⟨x, v, Q, F, R, M, I⟩ := jump
  have reg (g : GPR) (ne : g ≠ .rax) : v.regs.get g = u.regs.get g := by
    rw [R, R₃, R₂, Regs.get_set_ne _ _ _ _ ne.symm, R₁]
  have mem := M.trans (M₃.trans M₂)
  have element : v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv ((D m a).nodeAddr (nd m a).element) := by
    unfold lw at frame
    rw [mem, frame 0x48 (by omega) (by omega), C.localElement]
  have localCount : lw e v 0x50 = nv (u32At m s.pos / 4) := by unfold lw at *; rw [mem, store, L.countReg]
  have A₁ : accessList (observe u [i1773]) = [⟨true, SP e + 0x50#64, 8⟩] := by
    simp [observe, accessList, accessOf_store, G.core.fr.rsp]
  have A₂ : accessList (observe w₁ [i1778]) = [] := by simp [observe, accessList, accessOf_binRegReg]
  have A₃ : accessList (observe w₂ [i1781]) = [⟨false, nv a.ctx + 0x18#64, 8⟩] := by
    simp [observe, accessList, Acc2.cmpRM, F₂.core.rbx]
  have A₄ : accessList (observe w₃ (x.map Prod.snd)) = [] := by simp [I, observe, accessList, accessOf_jcc]
  have B := P₁.append P₂
  have B' := B.append P₃
  refine ⟨_, _, B'.append Q, ⟨⟨F.core, F.rip, F.cur, (reg _ (by decide)).trans C.dest,
    (reg _ (by decide)).trans C.base, (reg _ (by decide)).trans C.scope, element⟩,
    (reg _ (by decide)).trans L.start.span.tableReg, localCount⟩, ?_, ?_⟩
  · change ([(u.rip, i1773), (w₁.rip, i1778), (w₂.rip, i1781)] ++ x).map Prod.snd = _
    simp [I]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append B' Q (piece_access_append B P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃) A₄

end Ssz.X86_64.ssz_decode_value.DecodePub
