import SszProofs.X86_64.ssz_level_root.PubHead
import SszProofs.X86_64.ssz_level_root.Mid

/-! The `cmp`/`je` on the mix-in flag of `ssz_level_root` (2 instructions after the
`ssz_subtree_root` call) with its exact access list: one read of the 8 bytes `level + 0x30`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem mid_acc {f : Cpu} (hf : AfterS e m a f) :
    ∃ tr, RPiece e m a N f {f with rip := if (L m a).mixin = 0 then pcAt e.link 0x80 else pcAt e.link 0x48, flags := Flags.sub .q (nv (L m a).mixin) 0 f.flags} tr 2 ∧
      accessList (observe f (tr.map Prod.snd)) = [⟨false, nv a.level + 0x30, 8⟩] ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  obtain ⟨tr, P⟩ := h.mid hf
  have R1 := one_run lr member e.link 0x40 (cmpMI .r12 0x30 0 6) l_cmp f hf.rip hf.live hf.text
  generalize hg : X86.step (cmpMI .r12 0x30 0 6) f = g at R1
  have st := cmpMId_step f hf.live .r12 0x30 0 6
  rw [hg] at st
  have gl : g.ms = none := by rw [st]; exact hf.live
  have gp : g.rip = pcAt e.link 0x46 := by rw [st]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have gt : TextLoaded e.link g.mem := by rw [st]; exact hf.text
  have R2 := one_run lr member e.link 0x46 jeI l_je g gp gl gt
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) (by rw [P.len]; rfl)
  refine ⟨_, P, ?_, ?_⟩
  · simp only [List.singleton_append, List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons,
      List.flatMap_nil, accessOf_cmpMId, hg, jeI, accessOf_jcc, hf.r12, List.append_nil]
  · apply MerkleRec.calls_none
    intro x hx
    simp only [List.singleton_append, List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> rfl

end Setup

end Ssz.X86_64.ssz_level_root
