import SszProofs.X86_64.ssz_level_root.Dispatch

/-! The spine start of `ssz_level_root` (offset 0x4a): `movq $0, 8(%rsp)`, the range depth word. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem spine_start {u : Cpu} (c : AtS e m a u 0x4a (L m a).depth) :
    ∃ tr v, RPiece e m a N u v tr 1 ∧ AtS e m a v 0x53 0 := by
  have r := h.room; have := h.big
  have text0 : TextLoaded e.link u.mem := h.keep0_text c.keep
  have dep : (e.cpu.regs.get .rsp + 8 - u.regs.get .rsp).toNat ≤ N := by rw [c.rsp, h.depth_sp]; omega
  have p := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x4a (stI .rsp 8 0 9) l_spine u c.rip
    c.live text0 rfl rfl (by
      rw [stI, accessOf_stImm]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [c.rsp]; exact h.stack_sp 8 (by decide) j hj) dep
  rw [stI, stImm_step u c.live .rsp 8 0 9] at p
  have sp8 : SP e + 8 = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [h.sp_add 8 (by decide)]
    show nv ((e.cpu.regs.get .rsp).toNat - 104 + 8) = _
    congr 1; omega
  refine ⟨_, _, p, ?_⟩
  refine ⟨c.live, c.df, ?_, c.rsp, c.rbx, c.r12, c.r13, c.r14, c.rdi, c.rsi, c.rdx, c.rcx, c.r8, ?_, ?_, ?_, ?_⟩
  · show u.rip + _ = _; rw [c.rip, pcOf_next]
  · show Keep0 e (u.mem.writeSize .q (u.regs.get .rsp + 8) 0)
    rw [c.rsp, sp8]; exact h.keep0_store c.keep _ (by omega) (by omega) 0
  · show Saved e (u.mem.writeSize .q (u.regs.get .rsp + 8) 0)
    rw [c.rsp, sp8]; exact saved_store c.saved _ (by omega) (by omega) 0
  · show (u.mem.writeSize .q (u.regs.get .rsp + 8) 0).readSize .q (SP e) = 0
    rw [c.rsp, sp8, show SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) from rfl,
      ssz_hash_pair.load_through _ _ _ (by omega) (by omega) (by omega)]
    exact c.lo
  · show (u.mem.writeSize .q (u.regs.get .rsp + 8) 0).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) = nv 0
    rw [c.rsp, sp8]; exact load_store _ _ _

end Setup

end Ssz.X86_64.ssz_level_root
