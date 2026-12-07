import SszProofs.X86_64.ssz_decode_value.DecodePubVariableScanEntry

/-! The last offset is bounded by scope, and every earlier one is compared with its successor. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)

private theorem scan_same {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {r b n k j j' : Nat} {s : DState}
    (L : VariableScanAt e m a u r b s n k j) (C : Core e m a v) (pc : v.rip = pcOf dv e.link j')
    (M : v.mem = u.mem) (R : v.regs = u.regs) : VariableScanAt e m a v r b s n k j' :=
  ⟨⟨⟨C, pc, CurAt.same L.table.state.cursor M, by rw [R, L.table.state.dest], by rw [R, L.table.state.base],
    by rw [R, L.table.state.scope], by rw [M, L.table.state.localElement]⟩, by rw [R, L.table.tableReg],
    by unfold lw; rw [M]; exact L.table.countLocal⟩, by rw [R, L.countReg], by rw [R, L.indexReg]⟩

theorem variable_scan_last_run {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    {r b count k : Nat} {s : DState} (h : Setup e m a) (L : VariableScanEntry e m a u r b s count k 1833) :
    ∃ t v, DPiece e m a u v t 2 ∧
      VariableScanAt e m a v r b s count k (if scope m a < u32At m (s.pos + 4 * k) then 2119 else 1842) ∧
      t.map Prod.snd = [i1833, i1836] := by
  have C := L.scan.table.state.core
  obtain ⟨t, v, P, F, M, R, ip, I⟩ := compare_dispatch h C i1833_l L.scan.table.state.pc rfl rfl
    (accessOf_binRegReg u 3 .cmp .q .rbp .rax) (cmpRegReg_step u C.fr.live .rbp .rax 3)
    i1836_l (T := 2119) (by decide) (by rw [offset_eq]; rfl)
  have fit : u32At m (s.pos + 4 * k) < 2 ^ 64 := by have := ev_u32_lt m (s.pos + 4 * k); omega
  have flag : Cc.b.eval (Flags.sub .q (u.regs.get .rbp) (u.regs.get .rax) u.flags) =
      decide (scope m a < u32At m (s.pos + 4 * k)) := by
    rw [Ssz.X86_64.ssz_decode_value.b_sub, L.scan.table.state.scope, L.current, toNat_ofNat_lt (sc_lt m a), toNat_ofNat_lt fit]
  rw [flag] at ip
  exact ⟨_, _, P, scan_same L.scan F (by simpa using ip) M R, I⟩

structure VariableScanPair (e : Env) (m : Bytes) (a : Args) (u : Cpu)
    (r b : Nat) (s : DState) (count k j : Nat) : Prop where
  scan : VariableScanAt e m a u r b s count k j
  successor : u.regs.get .rdx = nv (k + 1)

set_option maxHeartbeats 3000000 in
theorem variable_scan_next_run {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    {r b count k : Nat} {s : DState} (h : Setup e m a) (L : VariableScanEntry e m a u r b s count k 1815)
    (lt : k + 1 < count) (enc : pos m a ≤ s.pos ∧ s.pos + 4 * count ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 3 ∧
      VariableScanPair e m a v r b s count k
        (if u32At m (s.pos + 4 * (k + 1)) < u32At m (s.pos + 4 * k) then 2126 else 1828) ∧
      t.map Prod.snd = [i1815, i1819, i1822] ∧ accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv (s.pos + 4 * (k + 1)), 4⟩] := by
  have encEnd := (enc_fit h.entry).2
  have xFit : s.pos + 4 * (k + 1) < 2 ^ 64 := by omega
  have rdFit : pos m a ≤ s.pos + 4 * (k + 1) ∧ s.pos + 4 * (k + 1) + 4 ≤ endAddr m a := by omega
  have addr : u.regs.get .rsi + u.regs.get .rdx * 4 = nv (s.pos + 4 * (k + 1)) := by
    rw [L.scan.table.tableReg, L.successor, ev_idx4 xFit]
  have rd := h.ev_rd32 L.scan.table.state.cursor rdFit addr
  have access : accessOf i1815 u = [⟨false, u.regs.get .rsi + u.regs.get .rdx * 4, 4⟩] := Acc2.ld32x u 4 .r9 .rsi .rdx
  have point : TracePoint e m a u 1815 s := ⟨L.scan.table.state.core, L.scan.table.state.cursor, L.scan.table.state.pc⟩
  obtain ⟨w, P, F, R, M, _⟩ := h.piece_adv point i1815_l rfl rfl
    (by rw [access]; exact rd.1) (ld32x_step u point.core.fr.live .r9 .rsi .rdx 4) (keepR .r9 (by decide) _ _) rfl
  have now : w.regs.get .rax = nv (u32At m (s.pos + 4 * k)) := by rw [R, Regs.get_set_ne _ _ _ _ (by decide), L.current]
  have successor : w.regs.get .r9 = nv (u32At m (s.pos + 4 * (k + 1))) := by
    rw [R, Regs.get_set_same]
    exact rd.2
  obtain ⟨x, v, Q, C, Mm, Rr, rip, I⟩ := compare_dispatch h F.core i1819_l F.rip rfl rfl
    (accessOf_binRegReg w 3 .cmp .q .r9 .rax) (cmpRegReg_step w F.core.fr.live .r9 .rax 3)
    i1822_l (T := 2126) (by decide) (by rw [offset_eq]; rfl)
  have f₁ : u32At m (s.pos + 4 * k) < 2 ^ 64 := by have := ev_u32_lt m (s.pos + 4 * k); omega
  have f₂ : u32At m (s.pos + 4 * (k + 1)) < 2 ^ 64 := by have := ev_u32_lt m (s.pos + 4 * (k + 1)); omega
  have flag : Cc.b.eval (Flags.sub .q (w.regs.get .r9) (w.regs.get .rax) w.flags) =
      decide (u32At m (s.pos + 4 * (k + 1)) < u32At m (s.pos + 4 * k)) := by
    rw [Ssz.X86_64.ssz_decode_value.b_sub, successor, now, toNat_ofNat_lt f₂, toNat_ofNat_lt f₁]
  rw [flag] at rip
  have pc : v.rip = pcOf dv e.link (if u32At m (s.pos + 4 * (k + 1)) < u32At m (s.pos + 4 * k) then 2126 else 1828) := by
    by_cases unordered : u32At m (s.pos + 4 * (k + 1)) < u32At m (s.pos + 4 * k) <;> simpa [unordered] using rip
  have reg (g : GPR) (ne : g ≠ .r9) : v.regs.get g = u.regs.get g := by rw [Rr, R, Regs.get_set_ne _ _ _ _ ne.symm]
  have mem := Mm.trans M
  have A : accessList (observe u [i1815]) = [⟨false, nv (s.pos + 4 * (k + 1)), 4⟩] := by
    change accessOf i1815 u ++ [] = _
    rw [List.append_nil, access]
    exact congrArg (fun x => ([⟨false, x, 4⟩] : List Crypto.ARM64.Imported.DataAccess)) addr
  have B : accessList (observe w (x.map Prod.snd)) = [] := by simp [I, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  refine ⟨_, _, P.append Q,
    ⟨⟨⟨⟨C, pc, CurAt.same L.scan.table.state.cursor mem, by rw [reg _ (by decide), L.scan.table.state.dest],
      by rw [reg _ (by decide), L.scan.table.state.base], by rw [reg _ (by decide), L.scan.table.state.scope],
      by rw [mem, L.scan.table.state.localElement]⟩, by rw [reg _ (by decide), L.scan.table.tableReg],
      by unfold lw; rw [mem]; exact L.scan.table.countLocal⟩,
      by rw [reg _ (by decide), L.scan.countReg], by rw [reg _ (by decide), L.scan.indexReg]⟩,
      by rw [reg _ (by decide), L.successor]⟩, ?_, ?_⟩
  · change ([(u.rip, i1815)] ++ x).map Prod.snd = _
    simp [I]
  · simpa only [List.append_nil] using piece_access_append P Q A B

theorem variable_scan_advance_run {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    {r b count k : Nat} {s : DState} (h : Setup e m a) (L : VariableScanPair e m a u r b s count k 1828) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableScanAt e m a v r b s count (k + 1) 1798 ∧ t.map Prod.snd = [i1828, i1831] := by
  have S := L.scan.table.state
  have point : TracePoint e m a u 1828 s := ⟨S.core, S.cursor, S.pc⟩
  obtain ⟨w, P, F, R, M, _⟩ := h.piece_adv point i1828_l rfl rfl
    (by rw [accessOf_movReg u 3 .rcx .rdx]; exact safeAcc_nil _ _)
    (movReg_step u S.core.fr.live .rcx .rdx 3) (keepR .rcx (by decide) _ _) rfl
  obtain ⟨Q, C⟩ := h.piece_jm F i1831_l 1798 (by decide) (by rw [offset_eq]; rfl)
  have reg (g : GPR) (ne : g ≠ .rcx) : w.regs.get g = u.regs.get g := by
    rw [R, Regs.get_set_ne _ _ _ _ ne.symm]
  exact ⟨_, _, P.append Q, ⟨⟨⟨C.core, C.rip, C.cur, by exact (reg _ (by decide)).trans S.dest,
    by exact (reg _ (by decide)).trans S.base, by exact (reg _ (by decide)).trans S.scope, by rw [M, S.localElement]⟩,
    (reg _ (by decide)).trans L.scan.table.tableReg, by unfold lw; rw [M]; exact L.scan.table.countLocal⟩,
    (reg _ (by decide)).trans L.scan.countReg, by rw [R, Regs.get_set_same, L.successor]⟩, rfl⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
