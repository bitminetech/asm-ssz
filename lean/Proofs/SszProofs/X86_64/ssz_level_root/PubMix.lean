import SszProofs.X86_64.ssz_level_root.PubMid
import SszProofs.X86_64.ssz_level_root.CallH
import SszProofs.X86_64.ssz_level_root.CallA
import SszProofs.X86_64.ssz_level_root.Final

/-! The local parts after the join of `ssz_level_root` with their exact access lists (functions of the
entry RSP and `level`): the length block (5), `jmp` and hash argument block (4) of the mixin 1 route,
the active fields argument block (3), the hash argument block after it (4), and the post part
(`xor eax`, LEAVE: 8 instructions). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of the length block. -/
def lenAcc (S L : Val) : List DataAccess :=
  [⟨false, L + 0x38, 8⟩, ⟨true, S + 0x10, 8⟩, ⟨true, S + 0x18, 8⟩, ⟨true, S + 0x20, 8⟩, ⟨true, S + 0x28, 8⟩]

/-- The accesses of the post part: the six pops of LEAVE. -/
def postAcc (S : Val) : List DataAccess :=
  [⟨false, S + 0x38, 8⟩, ⟨false, S + 0x38 + 8, 8⟩, ⟨false, S + 0x38 + 16, 8⟩, ⟨false, S + 0x38 + 24, 8⟩,
    ⟨false, S + 0x38 + 32, 8⟩, ⟨false, S + 0x38 + 40, 8⟩]

theorem obs_app {link : Link} {s t : Cpu} {x y : List (Val × Instr)}
    (r : Ssz.X86_64.Run link s x t) :
    observe s ((x ++ y).map Prod.snd) = observe s (x.map Prod.snd) ++ observe t (y.map Prod.snd) := by
  rw [List.map_append, observe_append, Run.final r]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The hash argument block with its access list (none), for any live state with the word stored. -/
theorem hash_acc {f g : Cpu} {j : Nat} (hf : AfterD e m a f j) (gl : g.ms = none) (gp : g.rip = pcAt e.link 0xa1)
    (gt : TextLoaded e.link g.mem) (gd : g.flags.df = false) (gs : g.regs.get .rsp = SP e)
    (g3 : g.regs.get .rbx = nv a.ctx) (g12 : g.regs.get .r12 = nv a.level) (g13 : g.regs.get .r13 = nv a.work)
    (g14 : g.regs.get .r14 = nv a.out)
    (gfr : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨
      ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) ∨
      (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) → g.mem.read p = f.mem.read p)
    (gx : rootAt g.mem.read (xH e) = mixWordOf (D m a) (L m a)) :
    ∃ tr v, RPiece e m a N g v tr 4 ∧ AtH e m a f j v ∧ accessList (observe g (tr.map Prod.snd)) = [] ∧
      (∀ x ∈ observe g (tr.map Prod.snd), isCall x.2 = false) := by
  have small := routines_end lr member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, v, P, A⟩ := h.hash_piece hf gl gp gt gd gs g3 g12 g13 g14 gfr gx
  obtain ⟨T, R, E⟩ := run_block_instrs e.link lr member hashB 0xa1 g
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0xa1 g l_hash gp
      (hash_straight g gl e.link gt))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run R (by
    rw [P.len, ← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  refine ⟨_, v, P, A, ?_, ?_⟩
  · rw [E, hash_access g gl]
  · intro x hx
    rw [E] at hx
    have hi : x.2 ∈ hashB := by
      rw [← MerkleRec.observe_instr hashB g]; exact List.mem_map_of_mem hx
    exact (hash_plain x.2 hi).2

theorem len_acc {f : Cpu} (hf : AfterD e m a f 0x68) (hm1 : (L m a).mixin = 1) :
    ∃ tr v, RPiece e m a N f v tr 10 ∧ AtH e m a f 0x68 v ∧
      accessList (observe f (tr.map Prod.snd)) = lenAcc (SP e) (nv a.level) ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  have hxH : xH e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have safe : SafeAcc e (Allowed m a) (accessList (observe f lenB)) := by
    rw [len_access f hf.live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl
    · simp only at hj
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [hf.r12, show (0x38 : Val) = nv 56 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
        toNat_ofNat_lt (by omega)]
      have w := h.within_level (56 + j) (by omega)
      rw [← Nat.add_assoc] at w; exact w
    all_goals (left; rw [hf.rsp]; exact h.stack_sp _ (by decide) j hj)
  obtain ⟨tr, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x68 lenB l_len f hf.rip
    (len_straight f hf.live e.link hf.text (fun d hd => by
      rw [hf.rsp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    len_plain safe (fun x hx => by rw [len_rsp f hf.live x hx, hf.rsp]; exact dsp)
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := len_facts f hf.live
  generalize hs1 : runBlock lenB f = s1 at p1 l2 rip2 regs2 mem2 fl2
  have rg1 : ∀ q, q ≠ .rax → s1.regs.get q = f.regs.get q := by
    intro q hq; rw [regs2]; unfold lenR; exact Regs.get_set_ne _ _ _ _ (Ne.symm hq)
  have xs : ∀ d (k : Nat), d.toNat = 16 + k → k ≤ 24 → f.regs.get .rsp + d = nv ((e.cpu.regs.get .rsp).toNat - 88 + k) := by
    intro d k hd hk; rw [hf.rsp, h.sp_add _ (by omega)]; exact congrArg nv (by omega)
  have len : mixL f = nv (L m a).length := by
    unfold mixL; rw [hf.r12, show (0x38 : Val) = nv 56 from rfl, h.level_low_u64 hf 56 (by decide)]; rfl
  have m1 : s1.mem = mixMem f.mem (xH e) (L m a).length := by
    rw [mem2]; unfold mixM mixMem xH; rw [len, xs 0x10 0 rfl (by omega), xs 0x18 8 rfl (by omega),
      xs 0x20 16 rfl (by omega), xs 0x28 24 rfl (by omega), Nat.add_zero]
  have l1 : s1.ms = none := l2
  have sp1 : s1.regs.get .rsp = SP e := by rw [rg1 _ (by decide), hf.rsp]
  have pc1 : s1.rip = pcAt e.link 0x8d := by rw [rip2, hf.rip, pcOf_next]
  have outside : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨
      ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) ∨
      (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) → s1.mem.read p = f.mem.read p := by
    intro p hp
    rw [m1]; unfold mixMem
    rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have t1 : TextLoaded e.link s1.mem := hf.text.frame (fun p hp => by
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 (Or.inl hp)
    have := (h.stack_iff p).not.mp ns
    exact outside p (by omega))
  have p2 := jmpP (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0x8d 2 0xa1 0x12 l_jmp2 (jmp2_target e.link)
    (by rw [size_eq]; decide) h.adm.valid s1 pc1 l1 t1 (by rw [sp1]; exact dsp)
  obtain ⟨tr3, v, p3, A, acc3, nc3⟩ := h.hash_acc hf (g := {s1 with rip := pcAt e.link 0xa1}) l1 rfl t1 (by
      show s1.flags.df = false; rw [fl2]; exact hf.df) (by show s1.regs.get .rsp = _; exact sp1)
    (by show s1.regs.get .rbx = _; rw [rg1 _ (by decide), hf.rbx]) (by show s1.regs.get .r12 = _; rw [rg1 _ (by decide), hf.r12])
    (by show s1.regs.get .r13 = _; rw [rg1 _ (by decide), hf.r13]) (by show s1.regs.get .r14 = _; rw [rg1 _ (by decide), hf.r14])
    outside (by
      show rootAt s1.mem.read (xH e) = _
      rw [m1]
      refine (mixMem_root f.mem (xH e) (L m a).length (by omega) (ssz_child_level.u64_lt _ _)).trans ?_
      unfold mixWordOf; rw [if_pos hm1])
  -- the rebuilt first block
  have small := routines_end lr member
  have ts : textSize < 2 ^ 64 := by decide
  have st1 : Straight e.link lenB f := len_straight f hf.live e.link hf.text (fun d hd => by
      rw [hf.rsp]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact h.text_sp _ (by decide))
  obtain ⟨T1, R1, E1⟩ := run_block_instrs e.link lr member lenB 0x68 f
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0x68 f l_len hf.rip st1)
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique p1.run R1 (by
    rw [p1.len, ← List.length_map (f := Prod.snd) (as := T1), E1])
  refine ⟨_, v, ((p1.append p2).append p3).congr rfl rfl, A, ?_, ?_⟩
  · rw [obs_app (p1.run.append p2.run), obs_app p1.run, accessList_append, accessList_append, acc3, E1,
      len_access f hf.live]
    simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil, jmpI,
      accessOf_jmp, List.append_nil, hf.rsp, hf.r12, lenAcc]
  · apply MerkleRec.calls_none
    intro x hx
    rw [obs_app (p1.run.append p2.run), obs_app p1.run] at hx
    simp only [List.mem_append, List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx
    · rw [E1] at hx
      have hi : x.2 ∈ lenB := by
        rw [← MerkleRec.observe_instr lenB f]; exact List.mem_map_of_mem hx
      exact (len_plain x.2 hi).2
    · rcases hx with rfl; rfl
    · exact nc3 x hx

/-- The active fields argument block with its access list. -/
theorem af_acc {f : Cpu} (hf : AfterD e m a f 0x8f) :
    ∃ tr v, RPiece e m a N f v tr 3 ∧ AtA e m a f v ∧
      accessList (observe f (tr.map Prod.snd)) = [⟨false, nv a.level + 0x10, 8⟩] ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  have small := routines_end lr member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, v, P, A⟩ := h.af_piece hf
  obtain ⟨T, R, E⟩ := run_block_instrs e.link lr member afB 0x8f f
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0x8f f l_af hf.rip
      (af_straight f hf.live e.link hf.text))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run R (by
    rw [P.len, ← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  refine ⟨_, v, P, A, ?_, ?_⟩
  · rw [E, af_access f hf.live, hf.r12]
  · apply MerkleRec.calls_none
    intro x hx
    rw [E] at hx
    have hi : x.2 ∈ afB := by
      rw [← MerkleRec.observe_instr afB f]; exact List.mem_map_of_mem hx
    exact (af_plain x.2 hi).2

theorem post_acc {f : Cpu} (hf : Exit e f) :
    ∃ tr W, RPiece e m a N f W tr 8 ∧ W.ms = none ∧ W.rip = pcAt e.link 0xc4 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = 0 ∧ W.mem = f.mem ∧
      accessList (observe f (tr.map Prod.snd)) = postAcc (SP e) ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  have small := routines_end lr member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, W, P, rest⟩ := h.post hf
  have R1 := one_run lr member e.link 0xb4 zeroD l_zero f hf.rip hf.live hf.text
  have st := zeroEax_step f hf.live 2
  generalize hZ : X86.step zeroD f = Z at R1
  have eZ : Z = X86.step zeroD f := hZ.symm
  have lZ : Z.ms = none := by rw [eZ, zeroD, st]; exact hf.live
  have pZ : Z.rip = pcAt e.link 0xb6 := by rw [eZ, zeroD, st]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have rZ : Z.regs.get .rsp = SP e := by rw [eZ, zeroD, st]; show (f.regs.set .rax 0).get .rsp = _; simp [hf.rsp]
  have mZ : Z.mem = f.mem := by rw [eZ, zeroD, st]
  obtain ⟨T, R2, E⟩ := run_block_instrs e.link lr member (leaveCode 0x38 4) 0xb6 Z
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0xb6 Z l_leave pZ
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
