import SszProofs.X86_64.ssz_level_root.PubMid
import SszProofs.X86_64.ssz_level_root.CallH
import SszProofs.X86_64.ssz_level_root.Final

/-! The mix block (9 instructions) and the post part (`xor eax`, LEAVE: 8 instructions) of
`ssz_level_root` with their exact access lists, functions of the entry RSP and `level`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of the mix block. -/
def mixAcc (S L : Val) : List DataAccess :=
  [⟨false, L + 0x38, 8⟩, ⟨true, S + 0x10, 8⟩, ⟨true, S + 0x18, 8⟩, ⟨true, S + 0x20, 8⟩, ⟨true, S + 0x28, 8⟩]

/-- The accesses of the post part: the six pops of LEAVE. -/
def postAcc (S : Val) : List DataAccess :=
  [⟨false, S + 0x38, 8⟩, ⟨false, S + 0x38 + 8, 8⟩, ⟨false, S + 0x38 + 16, 8⟩, ⟨false, S + 0x38 + 24, 8⟩,
    ⟨false, S + 0x38 + 32, 8⟩, ⟨false, S + 0x38 + 40, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem mix_acc {f : Cpu} (hf : AfterS e m a f) (F : Flags) (hF : F.df = false) :
    ∃ tr v, RPiece e m a N {f with rip := pcAt e.link 0x48, flags := F} v tr 9 ∧ AtH e m a f v ∧
      accessList (observe {f with rip := pcAt e.link 0x48, flags := F} (tr.map Prod.snd)) = mixAcc (SP e) (nv a.level) ∧
      Machine.calls e.link (observe {f with rip := pcAt e.link 0x48, flags := F} (tr.map Prod.snd)) = [] := by
  have small := routines_end lr member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, v, P, A⟩ := h.mix_piece hf F hF
  generalize hg : ({f with rip := pcAt e.link 0x48, flags := F} : Cpu) = g at P ⊢
  have gl : g.ms = none := by rw [← hg]; exact hf.live
  have gp : g.rip = pcAt e.link 0x48 := by rw [← hg]
  have gt : TextLoaded e.link g.mem := by rw [← hg]; exact hf.text
  have gs : g.regs.get .rsp = SP e := by rw [← hg]; exact hf.rsp
  have gr12 : g.regs.get .r12 = nv a.level := by rw [← hg]; exact hf.r12
  obtain ⟨T, R, E⟩ := run_block_instrs e.link lr member mixB 0x48 g
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0x48 g l_mix gp
      (mix_straight g gl e.link gt (fun d hd => by
        rw [gs]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> exact h.text_sp _ (by decide))))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run R (by
    rw [P.len, ← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  refine ⟨_, v, P, A, ?_, ?_⟩
  · rw [E, mix_access g gl, gs, gr12]; rfl
  · apply MerkleRec.calls_none
    intro x hx
    rw [E] at hx
    have hi : x.2 ∈ mixB := by
      rw [← MerkleRec.observe_instr mixB g]; exact List.mem_map_of_mem hx
    exact (mix_plain x.2 hi).2

theorem post_acc {f : Cpu} (hf : Exit e f) :
    ∃ tr W, RPiece e m a N f W tr 8 ∧ W.ms = none ∧ W.rip = pcAt e.link 0x90 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = 0 ∧ W.mem = f.mem ∧
      accessList (observe f (tr.map Prod.snd)) = postAcc (SP e) ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  have small := routines_end lr member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, W, P, rest⟩ := h.post hf
  have R1 := one_run lr member e.link 0x80 zeroD l_zero f hf.rip hf.live hf.text
  have st := zeroEax_step f hf.live 2
  generalize hZ : X86.step zeroD f = Z at R1
  have eZ : Z = X86.step zeroD f := hZ.symm
  have lZ : Z.ms = none := by rw [eZ, zeroD, st]; exact hf.live
  have pZ : Z.rip = pcAt e.link 0x82 := by rw [eZ, zeroD, st]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have rZ : Z.regs.get .rsp = SP e := by rw [eZ, zeroD, st]; show (f.regs.set .rax 0).get .rsp = _; simp [hf.rsp]
  have mZ : Z.mem = f.mem := by rw [eZ, zeroD, st]
  obtain ⟨T, R2, E⟩ := run_block_instrs e.link lr member (leaveCode 0x38 4) 0x82 Z
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0x82 Z l_leave pZ
      (leave_straight Z lZ _ _ _ (by rw [mZ]; exact hf.text)))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) (by
    rw [P.len, List.length_append, ← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  refine ⟨_, W, P, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
    rest.2.2.2.2.2.2, ?_, ?_⟩
  · rw [List.map_append, E, List.map_cons, List.map_nil, List.singleton_append]
    show accessOf zeroD f ++ accessList (observe (X86.step zeroD f) (leaveCode 0x38 4)) = _
    rw [hZ, leave_access Z lZ, rZ]
    simp [zeroD, accessOf_binRegReg, postAcc]
  · apply MerkleRec.calls_none
    intro x hx
    rw [List.map_append, E, List.map_cons, List.map_nil, List.singleton_append] at hx
    simp only [observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · rw [hZ] at hx
      have hi : x.2 ∈ leaveCode 0x38 4 := by
        rw [← MerkleRec.observe_instr (leaveCode 0x38 4) Z]; exact List.mem_map_of_mem hx
      exact (leave_plain _ _ x.2 hi).2

end Setup

end Ssz.X86_64.ssz_level_root
