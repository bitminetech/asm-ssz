import SszProofs.X86_64.ssz_decode_value.Final
import SszProofs.X86_64.ssz_child_level.Head

/-! ENTER 112 of `ssz_decode_value` (offsets 0 to 13): 7 instructions to offset 14, the
state `AtE` (registers as at entry, RSP = SP, memory `M1`: the saved registers pushed). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The state after ENTER. -/
structure AtE (e : Env) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf dv e.link 14
  rsp : u.regs.get .rsp = SP e
  regs : ∀ g, g ≠ .rsp → u.regs.get g = e.cpu.regs.get g
  mem : u.mem = M1 e

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 168 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega) (by omega)

theorem stack_sub (d : Val) (hd : 8 ≤ d.toNat ∧ d.toNat ≤ 168) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - d + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  rw [show e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) by
    rw [← h.rsp_sub d.toNat (by omega)]; simp, nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem pc0 : e.cpu.rip = pcOf dv e.link 0 := by
  rw [h.adm.pc]; unfold pcOf; rw [Nat.add_zero]

theorem enter_piece : ∃ tr, DPiece e m a e.cpu (runBlock (enterCode 0x78 4) e.cpu) tr 7 := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x78 4
  have safe : SafeAcc e (Allowed m a) (accessList (observe e.cpu (enterCode 0x78 4))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.stack_sub _ (by decide) j hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x78 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · exact h.depth_le _ 0 (by omega) (by simp)
    · exact h.depth_le _ 8 (by omega) rfl
    · exact h.depth_le _ 16 (by omega) rfl
    · exact h.depth_le _ 24 (by omega) rfl
    · exact h.depth_le _ 32 (by omega) rfl
    · exact h.depth_le _ 40 (by omega) rfl
    · exact h.depth_le _ 48 (by omega) rfl
  exact block_piece dv member 0 (enterCode 0x78 4) enter_listed e.cpu h.pc0
    (enter_straight e.cpu live 0x78 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

/-- ENTER: 7 instructions to `AtE` at offset 14. -/
theorem enter : ∃ tr u, DPiece e m a e.cpu u tr 7 ∧ AtE e u := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  obtain ⟨tr1, p1⟩ := h.enter_piece
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x78 4
  refine ⟨tr1, _, p1, l1, ?_, ?_, ?_, g1, mem1⟩
  · rw [ssz_child_level.enter_df e.cpu live, h.adm.direction]
  · rw [rip1, h.pc0, pcOf_next]
  · rw [rsp1, show e.cpu.regs.get .rsp - 48 - 0x78 = e.cpu.regs.get .rsp - BitVec.ofNat 64 168 by bv_omega,
      h.rsp_sub 168 (by omega)]
    rfl

end Setup

end Ssz.X86_64.ssz_decode_value
