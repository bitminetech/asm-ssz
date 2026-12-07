import SszProofs.X86_64.ssz_decode_value.DecodePubVariableListSpan
import SszProofs.X86_64.ssz_decode_value.PathEV3

/-! The first list offset determines the alignment and scope refusals. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (a_sub)

structure VariableListOffset (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  span : VariableListSpan e m a u r b s j
  offsetReg : u.regs.get .rax = nv (u32At m s.pos)

private theorem offset_same {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {r b j k : Nat} {s : DState}
    (L : VariableListOffset e m a u r b s j) (C : Core e m a v) (pc : v.rip = pcOf dv e.link k)
    (mem : v.mem = u.mem) (regs : v.regs = u.regs) : VariableListOffset e m a v r b s k :=
  ⟨⟨⟨C, pc, CurAt.same L.span.state.cursor mem, by rw [regs, L.span.state.dest], by rw [regs, L.span.state.base],
      by rw [regs, L.span.state.scope], by rw [mem, L.span.state.localElement]⟩, by rw [regs, L.span.tableReg]⟩,
    by rw [regs, L.offsetReg]⟩

theorem list_offset_load {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableListSpan e m a u r b s 1726) (fits : pos m a ≤ s.pos ∧ s.pos + 4 ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 1 ∧ VariableListOffset e m a v r b s 1728 ∧
      t.map Prod.snd = [i1726] ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, nv s.pos + 0#64, 4⟩] := by
  have G : TracePoint e m a u 1726 s := ⟨L.state.core, L.state.cursor, L.state.pc⟩
  have addr : u.regs.get .rsi + 0#64 = nv s.pos := by rw [L.tableReg, BitVec.add_zero]
  have rd := h.ev_rd32 G.cur fits addr
  obtain ⟨w, P, C, R, M, _⟩ := h.piece_adv G i1726_l rfl rfl
    (by rw [Acc2.ld32 u 2 .rax .rsi 0x0#64]; exact rd.1)
    (ld32_step u G.core.fr.live .rax .rsi 0x0#64 2) (keepR .rax (by decide) _ _) rfl
  have reg (g : GPR) (ne : g ≠ .rax) : w.regs.get g = u.regs.get g := by
    rw [R, Regs.get_set_ne _ _ _ _ ne.symm]
  exact ⟨_, _, P, ⟨⟨⟨C.core, C.rip, C.cur, (reg _ (by decide)).trans L.state.dest,
    (reg _ (by decide)).trans L.state.base, (reg _ (by decide)).trans L.state.scope, by rw [M, L.state.localElement]⟩,
    (reg _ (by decide)).trans L.tableReg⟩, by rw [R, Regs.get_set_same]; exact rd.2⟩,
    rfl, by simp [observe, accessList, Acc2.ld32, L.tableReg]⟩

theorem list_offset_min {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableListOffset e m a u r b s 1728) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableListOffset e m a v r b s (if u32At m s.pos < 4 then 2105 else 1738) ∧
      t.map Prod.snd = [i1728, i1732] := by
  have C := L.span.state.core
  obtain ⟨t, v, P, F, M, R, ip, I⟩ := compare_dispatch h C i1728_l L.span.state.pc rfl rfl
    (accessOf_binRegImm u 4 .cmp .q .rax 0x4#64) (cmpRegImm_step u C.fr.live .rax 0x4#64 4)
    i1732_l (T := 2105) (by decide) (by rw [offset_eq]; rfl)
  have fit : u32At m s.pos < 2 ^ 64 := by have := ev_u32_lt m s.pos; omega
  have flag : Cc.b.eval (Flags.sub .q (u.regs.get .rax) 0x4#64 u.flags) = decide (u32At m s.pos < 4) := by
    rw [Ssz.X86_64.ssz_decode_value.b_sub, L.offsetReg, toNat_ofNat_lt fit]; rfl
  rw [flag] at ip
  exact ⟨_, _, P, offset_same L F (by simpa using ip) M R, I⟩

theorem list_offset_align {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableListOffset e m a u r b s 1738) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableListOffset e m a v r b s (if u32At m s.pos % 4 = 0 then 1746 else 2112) ∧
      t.map Prod.snd = [i1738, i1740] := by
  have C := L.span.state.core
  obtain ⟨t, v, P, F, M, R, ip, I⟩ := compare_dispatch h C i1738_l L.span.state.pc rfl rfl
    (Acc2.testBI u 2 0x3#64) (testBI_step u C.fr.live 2 0x3#64)
    i1740_l (T := 2112) (by decide) (by rw [offset_eq]; rfl)
  have fit : u32At m s.pos < 2 ^ 64 := by have := ev_u32_lt m s.pos; omega
  have flag : Cc.ne.eval
      (Flags.logic .b (u.regs.get .rax &&& Size.b.mask &&& (3#64 &&& Size.b.mask) &&& Size.b.mask)
        (u.oracle.bits u.oracle.cursor) u.flags) = !decide (u32At m s.pos % 4 = 0) := by
    rw [ev_ne_b, L.offsetReg]
    exact congrArg Bool.not (decide_eq_decide.mpr (ev_test3 _ fit))
  rw [flag] at ip
  have pc : v.rip = pcOf dv e.link (if u32At m s.pos % 4 = 0 then 1746 else 2112) := by
    by_cases ok : u32At m s.pos % 4 = 0 <;> simpa [ok] using ip
  exact ⟨_, _, P, offset_same L F pc M R, I⟩

theorem list_offset_scope {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableListOffset e m a u r b s 1746) :
    ∃ t v, DPiece e m a u v t 2 ∧ VariableListOffset e m a v r b s (if scope m a < u32At m s.pos then 2119 else 1755) ∧
      t.map Prod.snd = [i1746, i1749] := by
  have C := L.span.state.core
  obtain ⟨t, v, P, F, M, R, ip, I⟩ := compare_dispatch h C i1746_l L.span.state.pc rfl rfl
    (accessOf_binRegReg u 3 .cmp .q .rax .rbp) (cmpRegReg_step u C.fr.live .rax .rbp 3)
    i1749_l (T := 2119) (by decide) (by rw [offset_eq]; rfl)
  have fit : u32At m s.pos < 2 ^ 64 := by have := ev_u32_lt m s.pos; omega
  have flag : Cc.a.eval (Flags.sub .q (u.regs.get .rax) (u.regs.get .rbp) u.flags) =
      decide (scope m a < u32At m s.pos) := by
    rw [a_sub, L.offsetReg, L.span.state.scope, toNat_ofNat_lt fit, toNat_ofNat_lt (sc_lt m a)]
  rw [flag] at ip
  exact ⟨_, _, P, offset_same L F (by simpa using ip) M R, I⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
