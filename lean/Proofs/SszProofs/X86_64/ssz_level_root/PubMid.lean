import SszProofs.X86_64.ssz_level_root.PubHead
import SszProofs.X86_64.ssz_level_root.Mid
import SszProofs.X86_64.ssz_level_root.Spine

/-! The small local parts of `ssz_level_root` with their exact access lists (functions of the level
and the entry RSP only): the depth dispatch (`cmp`, `je`: one read of `level + 0x28`), the spine start
(one write of the range depth word), the `jmp` after the subtree call (none), the mixin dispatch from 0x58
(one read of `level + 0x30`). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem dispatch_acc {u : Cpu} (c : AtS e m a u 0x3b (L m a).depth) :
    ∃ tr v, RPiece e m a N u v tr 2 ∧ ((L m a).depth ≠ 64 → AtS e m a v 0x43 (L m a).depth) ∧
      ((L m a).depth = 64 → AtS e m a v 0x4a (L m a).depth) ∧
      accessList (observe u (tr.map Prod.snd)) = [⟨false, nv a.level + 0x28, 8⟩] ∧
      Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := by
  obtain ⟨tr, v, P, h1, h2⟩ := h.dispatch c
  have text0 : TextLoaded e.link u.mem := h.keep0_text c.keep
  have R1 := one_run lr member e.link 0x3b (cmpMI .r12 0x28 0x40 6) l_cmp u c.rip c.live text0
  generalize hg : X86.step (cmpMI .r12 0x28 0x40 6) u = g at R1
  have st := cmpMId_step u c.live .r12 0x28 0x40 6
  rw [hg] at st
  have gl : g.ms = none := by rw [st]; exact c.live
  have gp : g.rip = pcAt e.link 0x41 := by rw [st]; show u.rip + _ = _; rw [c.rip, pcOf_next]
  have gt : TextLoaded e.link g.mem := by rw [st]; exact text0
  have R2 := one_run lr member e.link 0x41 (jccI .e 7) l_je1 g gp gl gt
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) (by rw [P.len]; rfl)
  refine ⟨_, v, P, h1, h2, ?_, ?_⟩
  · simp only [List.singleton_append, List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons,
      List.flatMap_nil, accessOf_cmpMId, hg, jccI, accessOf_jcc, c.r12, List.append_nil]
  · apply MerkleRec.calls_none
    intro x hx
    simp only [List.singleton_append, List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> rfl

theorem spine_acc {u : Cpu} (c : AtS e m a u 0x4a (L m a).depth) :
    ∃ tr v, RPiece e m a N u v tr 1 ∧ AtS e m a v 0x53 0 ∧
      accessList (observe u (tr.map Prod.snd)) = [⟨true, SP e + 8, 8⟩] ∧
      Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := by
  obtain ⟨tr, v, P, A⟩ := h.spine_start c
  have text0 : TextLoaded e.link u.mem := h.keep0_text c.keep
  have R1 := one_run lr member e.link 0x4a (stI .rsp 8 0 9) l_spine u c.rip c.live text0
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run R1 (by rw [P.len]; rfl)
  refine ⟨_, v, P, A, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil, stI,
      accessOf_stImm, c.rsp, List.append_nil]
  · apply MerkleRec.calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl; rfl

theorem jmp_acc {f : Cpu} (hf : AfterS e m a f) :
    ∃ tr, RPiece e m a N f {f with rip := pcAt e.link 0x58} tr 1 ∧
      accessList (observe f (tr.map Prod.snd)) = [] ∧ Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  obtain ⟨tr, P⟩ := h.jmp_to_d hf
  have R1 := one_run lr member e.link 0x48 (jmpI 0xe) l_jmp1 f hf.rip hf.live hf.text
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run R1 (by rw [P.len]; rfl)
  refine ⟨_, P, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil, jmpI,
      accessOf_jmp, List.append_nil]
  · apply MerkleRec.calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl; rfl

end Setup

end Ssz.X86_64.ssz_level_root
