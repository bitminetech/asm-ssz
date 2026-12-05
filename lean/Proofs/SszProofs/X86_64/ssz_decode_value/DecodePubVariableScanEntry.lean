import SszProofs.X86_64.ssz_decode_value.DecodePubVariableScan

/-! A table iteration reads its current offset and distinguishes the last entry. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (ae_sub)

structure VariableScanEntry (e : Env) (m : Bytes) (a : Args) (u : Cpu)
    (r b : Nat) (s : DState) (count k j : Nat) : Prop where
  scan : VariableScanAt e m a u r b s count k j
  current : u.regs.get .rax = nv (u32At m (s.pos + 4 * k))
  successor : u.regs.get .rdx = nv (k + 1)

set_option maxHeartbeats 2500000 in
theorem variable_scan_entry_run {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    {r b count k : Nat} {s : DState} (h : Setup e m a) (L : VariableScanAt e m a u r b s count k 1803)
    (lt : k < count) (countFit : count < 2 ^ 64) (enc : pos m a ≤ s.pos ∧ s.pos + 4 * count ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 4 ∧ VariableScanEntry e m a v r b s count k (if count ≤ k + 1 then 1833 else 1815) ∧
      t.map Prod.snd = [i1803, i1806, i1810, i1813] ∧ accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv (s.pos + 4 * k), 4⟩] := by
  have endFit := (enc_fit h.entry).2
  have xFit : s.pos + 4 * k < 2 ^ 64 := by omega
  have rdFit : pos m a ≤ s.pos + 4 * k ∧ s.pos + 4 * k + 4 ≤ endAddr m a := by omega
  have addr : u.regs.get .rsi + u.regs.get .rcx * 4 = nv (s.pos + 4 * k) := by
    rw [L.table.tableReg, L.indexReg, ev_idx4 xFit]
  have rd := h.ev_rd32 L.table.state.cursor rdFit addr
  have point : TracePoint e m a u 1803 s := ⟨L.table.state.core, L.table.state.cursor, L.table.state.pc⟩
  have access : accessOf i1803 u = [⟨false, u.regs.get .rsi + u.regs.get .rcx * 4, 4⟩] := Acc2.ld32x u 3 .rax .rsi .rcx
  obtain ⟨w₁, P₁, F₁, R₁, M₁, _⟩ := h.piece_adv point i1803_l rfl rfl
    (by rw [access]; exact rd.1)
    (ld32x_step u point.core.fr.live .rax .rsi .rcx 3) (keepR .rax (by decide) _ _) rfl
  have lea : accessOf i1806 w₁ = [] := accessOf_lea w₁ 4 .rdx _
  obtain ⟨w₂, P₂, F₂, R₂, M₂, _⟩ := h.piece_adv F₁ i1806_l rfl rfl
    (by rw [lea]; exact safeAcc_nil _ _)
    (lea_step w₁ F₁.core.fr.live .rdx .rcx 0x1#64 4) (keepR .rdx (by decide) _ _) rfl
  have regs (g : GPR) (h₁ : g ≠ .rax) (h₂ : g ≠ .rdx) : w₂.regs.get g = u.regs.get g := by
    rw [R₂, Regs.get_set_ne _ _ _ _ h₂.symm, R₁, Regs.get_set_ne _ _ _ _ h₁.symm]
  have off : w₂.regs.get .rax = nv (u32At m (s.pos + 4 * k)) := by
    rw [R₂, Regs.get_set_ne _ _ _ _ (by decide), R₁, Regs.get_set_same]
    exact rd.2
  have idx : w₂.regs.get .rdx = nv (k + 1) := by
    rw [R₂, Regs.get_set_same, R₁, Regs.get_set_ne _ _ _ _ (by decide), L.indexReg, ← BitVec.ofNat_add]
  obtain ⟨x, v, Q, C, M, R, ip, I⟩ := compare_dispatch h F₂.core i1810_l F₂.rip rfl rfl
    (accessOf_binRegReg w₂ 3 .cmp .q .rdx .r8) (cmpRegReg_step w₂ F₂.core.fr.live .rdx .r8 3)
    i1813_l (T := 1833) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.ae.eval (Flags.sub .q (w₂.regs.get .rdx) (w₂.regs.get .r8) w₂.flags) = decide (count ≤ k + 1) := by
    rw [ae_sub, idx, regs _ (by decide) (by decide), L.countReg, toNat_ofNat_lt countFit, toNat_ofNat_lt (show k + 1 < 2 ^ 64 by omega)]
  rw [flag] at ip
  have pc : v.rip = pcOf dv e.link (if count ≤ k + 1 then 1833 else 1815) := by
    by_cases last : count ≤ k + 1 <;> simpa [last] using ip
  have mem := M.trans (M₂.trans M₁)
  have reg (g : GPR) (h₁ : g ≠ .rax) (h₂ : g ≠ .rdx) : v.regs.get g = u.regs.get g := by
    rw [R, regs g h₁ h₂]
  have A₁ : accessList (observe u [i1803]) = [⟨false, nv (s.pos + 4 * k), 4⟩] := by
    change accessOf i1803 u ++ [] = _
    rw [List.append_nil, access]
    exact congrArg (fun x => ([⟨false, x, 4⟩] : List Crypto.ARM64.Imported.DataAccess)) addr
  have A₂ : accessList (observe w₁ [i1806]) = [] := by simp [observe, accessList, lea]
  have B : accessList (observe w₂ (x.map Prod.snd)) = [] := by simp [I, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  refine ⟨_, _, (P₁.append P₂).append Q,
    ⟨⟨⟨⟨C, pc, CurAt.same L.table.state.cursor mem, by rw [reg _ (by decide) (by decide), L.table.state.dest],
      by rw [reg _ (by decide) (by decide), L.table.state.base], by rw [reg _ (by decide) (by decide), L.table.state.scope],
      by rw [mem, L.table.state.localElement]⟩, by rw [reg _ (by decide) (by decide), L.table.tableReg],
      by unfold lw; rw [mem]; exact L.table.countLocal⟩,
      by rw [reg _ (by decide) (by decide), L.countReg], by rw [reg _ (by decide) (by decide), L.indexReg]⟩,
      by rw [R, off], by rw [R, idx]⟩, ?_, ?_⟩
  · change ([(u.rip, i1803), (w₁.rip, i1806)] ++ x).map Prod.snd = _
    simp [I]
  · simpa only [List.append_nil] using piece_access_append (P₁.append P₂) Q (piece_access_append P₁ P₂ A₁ A₂) B

end Ssz.X86_64.ssz_decode_value.DecodePub
