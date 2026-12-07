import SszProofs.X86_64.ssz_decode_value.DecodePubBitListWriteCopy
import SszProofs.X86_64.ssz_decode_value.DecodePubBitListFinish

/-! The writer clears the public delimiter bit at its public output address. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 7000000

private theorem mask_reg_piece {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) {i : Instr} {j : Nat} {word : Val} (ok : listed dv j [i] = true)
    (ip : u.rip = pcOf dv e.link j) (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (empty : accessOf i u = []) (R : (X86.step i u).regs = u.regs.set .rax word)
    (J : (X86.step i u).rip = u.rip + nv i.len) (M : (X86.step i u).mem = u.mem) (L : (X86.step i u).ms = none) :
    ∃ t v, DPiece e m a u v t 1 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (j + i.len) ∧ v.mem = u.mem ∧
      v.regs = u.regs.set .rax word ∧ t.map Prod.snd = [i] ∧ accessList (observe u (t.map Prod.snd)) = [] := by
  obtain ⟨t, v, P, C', M', IP, R', _⟩ := h.pa_regstep C ok ip nr nc empty (len := i.len) (by decide) R
    (by rw [J, ip, pcOf_next]) M L
  have I := mapped_one P C ip ok
  exact ⟨_, _, P, C', IP, M', R', I, by simp [I, observe, accessList, empty]⟩

private theorem clear_mask_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    {s : DState} {d : Nat} (L : BitStoreEnd e m a u s d 786) (mode : ctxWrite m a.ctx ≠ 0) :
    ∃ t v, DPiece e m a u v t 7 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 812 ∧ v.mem = u.mem ∧
      v.regs.get .r8 = u.regs.get .r8 ∧ v.regs.get .rax = raxClr d ∧ v.regs.get .rdx = lw e u 0x50 ∧
      t.map Prod.snd = [i786, i791, i793, i798, i803, i805, i807] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv a.ctx + 0x10#64, 8⟩, ⟨false, SP e + 0x60#64, 8⟩, ⟨false, SP e + 0x50#64, 8⟩] := by
  obtain ⟨t₁, v₁, P₁, C₁, ip₁, M₁, R₁, I₁, A₁⟩ := mode_write_fall h L.core L.cursor L.pc mode (d := 24) i786_l i791_l
  obtain ⟨t₂, v₂, P₂, C₂, ip₂, M₂, R₂, I₂, A₂⟩ := write_stack_load h C₁ (d := 0x60) (by decide) (by decide) i793_l ip₁
  have step₃ := ssz_get_generalized_index.movImmD_step v₂ C₂.fr.live .rax 0x1#64 5
  obtain ⟨t₃, v₃, P₃, C₃, ip₃, M₃, R₃, I₃, A₃⟩ := mask_reg_piece h C₂ i798_l ip₂ rfl rfl
    (by simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess])
    (word := 1#64) (by rw [step₃]; rfl) (by rw [step₃]) (by rw [step₃]) (by rw [step₃]; exact C₂.fr.live)
  obtain ⟨sr, sp, sm, sl⟩ := shlCl_facts v₃ C₃.fr.live
  obtain ⟨t₄, v₄, P₄, C₄, ip₄, M₄, R₄, I₄, A₄⟩ := mask_reg_piece h C₃ i803_l ip₃ rfl rfl
    (by simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]) sr sp sm sl
  obtain ⟨nr, np, nm, nl⟩ := notD_facts v₄ C₄.fr.live
  obtain ⟨t₅, v₅, P₅, C₅, ip₅, M₅, R₅, I₅, A₅⟩ := mask_reg_piece h C₄ i805_l ip₄ rfl rfl
    (by simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]) nr np nm nl
  obtain ⟨t₆, v₆, P₆, C₆, ip₆, M₆, R₆, I₆, A₆⟩ := write_stack_load h C₅ (d := 0x50) (by decide) (by decide) i807_l ip₅
  have keepMem := M₆.trans (M₅.trans (M₄.trans (M₃.trans (M₂.trans M₁))))
  have r8 : v₆.regs.get .r8 = u.regs.get .r8 := by
    rw [R₆, Regs.get_set_ne _ _ _ _ (by decide), R₅, Regs.get_set_ne _ _ _ _ (by decide), R₄,
      Regs.get_set_ne _ _ _ _ (by decide), R₃, Regs.get_set_ne _ _ _ _ (by decide), R₂, Regs.get_set_ne _ _ _ _ (by decide), R₁]
  have cx : v₃.regs.get .rcx = nv d := by
    rw [R₃, Regs.get_set_ne _ _ _ _ (by decide), R₂, Regs.get_set_same, lw, M₁, L.delimiter]
  have ax : v₆.regs.get .rax = raxClr d := by
    rw [R₆, Regs.get_set_ne _ _ _ _ (by decide), R₅, Regs.get_set_same, R₄, Regs.get_set_same, cx, R₃, Regs.get_set_same]
    rfl
  have dx : v₆.regs.get .rdx = lw e u 0x50 := by
    rw [R₆, Regs.get_set_same, lw, M₅, M₄, M₃, M₂, M₁]
  have pf₂ := P₁.append P₂
  have pf₃ := pf₂.append P₃
  have pf₄ := pf₃.append P₄
  have pf₅ := pf₄.append P₅
  have o₂ := piece_access_append P₁ P₂ A₁ A₂
  have o₃ := piece_access_append pf₂ P₃ o₂ A₃
  have o₄ := piece_access_append pf₃ P₄ o₃ A₄
  have o₅ := piece_access_append pf₄ P₅ o₄ A₅
  refine ⟨_, _, pf₅.append P₆, C₆, ip₆, keepMem, r8, ax, dx, ?_, ?_⟩
  · simp [I₁, I₂, I₃, I₄, I₅, I₆]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append pf₅ P₆ o₅ A₆

theorem bit_clear_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {r b : Nat} {s : DState}
    (L : BitStoreEnd e m a u (bitWriteState m a r b s) (Nat.log2 (lastB m a s)) 786)
    (d0 : Nat.log2 (lastB m a s) ≠ 0) (d8 : Nat.log2 (lastB m a s) < 8)
    (r8 : u.regs.get .r8 = nv s.next) (w50 : lw e u 0x50 = nv (bitData m a s)) (wr : writes m a = true)
    (step : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bsSt m a r b s (Nat.log2 (lastB m a s))))) :
    ∃ t v, DPiece e m a u v t 8 ∧
      BitStoreEnd e m a v ((bitWriteState m a r b s).store (bitClearedByte m a s)) (Nat.log2 (lastB m a s)) 817 ∧
      t.map Prod.snd = [i786, i791, i793, i798, i803, i805, i807, i812] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv a.ctx + 0x10#64, 8⟩, ⟨false, SP e + 0x60#64, 8⟩, ⟨false, SP e + 0x50#64, 8⟩,
          ⟨false, nv (s.next + bitData m a s - 1), 1⟩, ⟨true, nv (s.next + bitData m a s - 1), 1⟩] := by
  have mode : ctxWrite m a.ctx ≠ 0 := by rw [(writes_iff _ _).mp wr]; decide
  obtain ⟨t, v, P, C, ip, M, R₈, AX, DX, I, A⟩ := clear_mask_run h L mode
  have cu := CurAt.same L.cursor M
  have nFit : s.next + roundUp8 (bitData m a s) < 2 ^ 64 := h.next_lt step
  have less := le_rnd8 (bitData m a s)
  have dataNZ : 1 ≤ bitData m a s := by unfold bitData bitLength; omega
  have hlast : Ssz.Proofs.Reference.DecodeWalk.lastStore (bitWriteState m a r b s).writes
      (s.next + bitData m a s - 1) = some (byteAt m (s.pos + bitData m a s - 1)) := by
    rw [show s.next + bitData m a s - 1 = s.next + (bitData m a s - 1) by omega]
    unfold bitWriteState
    rw [DState.store, lastStore_cp _ _ _ _ (by rw [bytesAt_size]; omega),
      Ssz.Proofs.Reference.DecodeStores.bytesAt_get! (m := m) s.pos (bitData m a s) (bitData m a s - 1) (by omega),
      show s.pos + (bitData m a s - 1) = s.pos + bitData m a s - 1 by omega]
  have read := cu.stores wr _ _ hlast
  obtain ⟨fin, hfin, suffix, stores⟩ := h.fin_of_step step
  have finalStores : fin.writes = ((bitWriteState m a r b s).store (bitClearedByte m a s)).writes ++ suffix := by
    rw [stores, bit_written_stores, if_neg d0]; rfl
  have clearStored : bitClearedByte m a s ∈ fin.writes := by
    rw [finalStores]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨x, w, Q, C', cu', ip', _, kept, J, B⟩ := h.andB_piece C cu ip ⟨by omega, d8⟩
    (R₈.trans r8) (DX.trans w50) AX dataNZ (by omega) (by omega) (by omega) read wr hfin clearStored ⟨suffix, finalStores⟩
  refine ⟨_, _, P.append Q, ⟨C', ip', cu', ?_⟩, by simp [I, J], ?_⟩
  · rw [h.loc_keep kept 0x60 (by decide), M, L.delimiter]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append P Q A B

end Ssz.X86_64.ssz_decode_value.DecodePub
