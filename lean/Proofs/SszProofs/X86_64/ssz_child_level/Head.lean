import SszProofs.X86_64.ssz_child_level.Mem

/-! ENTER, the argument moves and the mode dispatch of `ssz_child_level`, and pieces for
jumps. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0
open Crypto.ARM64.Imported (DataAccess)

/-! ## Jumps -/

theorem jcc_piece_taken (e : Env) (m : Bytes) (a : Args) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed cl j [jc c d len] = true) (T : Nat) (hT : T < 245)
    (target : BitVec.ofNat 64 (cl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (cl.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = true) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104)
    (valid : e.link.Valid) :
    Piece e m a s {s with rip := pcAt e.link T} [(s.rip, jc c d len)] 1 := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step (jc c d len) s = {s with rip := pcAt e.link T} := by
    rw [jc, jcc_taken s live c d len holds (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_piece e m a j (jc c d len) ok s pc live text rfl rfl (by simp [jc, accessOf_jcc, safeAcc_nil]) dep
  rw [st] at p; exact p

theorem jcc_piece_fall (e : Env) (m : Bytes) (a : Args) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed cl j [jc c d len] = true)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = false) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104) :
    Piece e m a s {s with rip := pcAt e.link (j + len)} [(s.rip, jc c d len)] 1 := by
  have st : X86.step (jc c d len) s = {s with rip := pcAt e.link (j + len)} := by
    rw [jc, jcc_not s live c d len holds, pc, pc_next]
  have p := one_piece e m a j (jc c d len) ok s pc live text rfl rfl (by simp [jc, accessOf_jcc, safeAcc_nil]) dep
  rw [st] at p; exact p

theorem jmp_piece (e : Env) (m : Bytes) (a : Args) (j : Nat) (d : Val) (len : Nat)
    (ok : listed cl j [jm d len] = true) (T : Nat) (hT : T < 245)
    (target : BitVec.ofNat 64 (cl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (cl.offset + T))
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 104) (valid : e.link.Valid) :
    Piece e m a s {s with rip := pcAt e.link T} [(s.rip, jm d len)] 1 := by
  have tgt := pc_jump e.link j len T d target
  have st : X86.step (jm d len) s = {s with rip := pcAt e.link T} := by
    rw [jm, jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_piece e m a j (jm d len) ok s pc live text rfl rfl (by simp [jm, accessOf_jmp, safeAcc_nil]) dep
  rw [st] at p; exact p

theorem enter_df (s : Cpu) (live : s.ms = none) (frame : Val) (len : Nat) :
    (runBlock (enterCode frame len) s).flags.df = s.flags.df := by
  simp only [runBlock, enterCode, List.foldl]
  simp only [push_step, subRsp_step, live]
  exact df_sub _ _ _ _

/-! ## The state at the mode dispatch -/

/-- The registers and flags every mode path starts from. -/
structure Head (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv (idx m a)
  r14 : u.regs.get .r14 = nv a.child
  rbp : u.regs.get .rbp = e.cpu.regs.get .rbp
  r15 : u.regs.get .r15 = e.cpu.regs.get .r15

theorem Head.jump {e : Env} {m : Bytes} {a : Args} {u : Cpu} (hd : Head e m a u) (T : Val) :
    Head e m a {u with rip := T} := ⟨hd.live, hd.df, hd.rsp, hd.rbx, hd.r12, hd.r13, hd.r14, hd.rbp, hd.r15⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem index_readable (k : Nat) (hk : k < 8) : readable m a (nv (a.index + k)) := by
  have := h.indexFits
  refine Or.inr (Or.inr (Or.inl ?_))
  show a.index ≤ (nv (a.index + k)).toNat ∧ (nv (a.index + k)).toNat < a.index + 8
  rw [toNat_ofNat_lt (by omega)]; omega

theorem enter_piece : ∃ tr, Piece e m a e.cpu (runBlock (enterCode 0x28 4) e.cpu) tr 7 := by
  have r := h.room
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x28 4
  have safe : SafeAcc e m a (accessList (observe e.cpu (enterCode 0x28 4))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.stack_sub _ (by decide) j hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x28 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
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
  exact block_piece e m a 0 (enterCode 0x28 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x28 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

theorem head :
    ∃ tr u, Piece e m a e.cpu u tr 13 ∧ Head e m a u ∧ u.mem = M1 e ∧ u.rip = pcAt e.link 0x22 ∧
      u.regs.get .rax = nv (L m a).mode ∧ Cc.ne.eval u.flags = !decide (nv (L m a).mode = 1) := by
  have r := h.room
  have live := h.adm.live
  obtain ⟨tr1, p1⟩ := h.enter_piece
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x28 4
  generalize hs1 : runBlock (enterCode 0x28 4) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, enter_df e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 88 (by omega)]; bv_omega
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep_text (keep_of0 k1)
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pc_next e.link 0 14
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have lf := h.levelFits
  have xf := h.indexFits
  have rdx : s1.regs.get .rdx = nv a.index := by rw [g1 _ (by decide)]; exact h.rdx
  have rsi : s1.regs.get .rsi = nv a.level := by rw [g1 _ (by decide)]; exact h.rsi
  have safe : SafeAcc e m a (accessList (observe s1 pre)) := by
    rw [pre_access s1 l1]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    right; right
    rcases hacc with rfl | rfl <;> simp only [Allowed, Bool.false_eq_true, if_false] at hj ⊢ <;> left
    · rw [rdx, nv_add, ← BitVec.ofNat_add]; simpa using h.index_readable j hj
    · rw [rsi, nv_add, ← BitVec.ofNat_add]
      exact Or.inr (Or.inl (by simpa using h.within_level j (by omega)))
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := pre_facts s1 l1
  obtain ⟨tr2, p2⟩ := block_piece e m a 0x0e pre l_pre s1 pc1 (pre_straight s1 l1 e.link t1)
    (plain_of pre (by decide)) safe (fun x hx => by rw [pre_rsp s1 l1 x hx, sp1]; exact dsp)
  have r13 : s1.mem.readSize .q (s1.regs.get .rdx + 0) = nv (idx m a) := by
    rw [rdx, h.keep0_u64 k1 a.index 0 (by simp; omega) (fun j hj => by simpa using h.index_readable j hj)]
    simp [idx]
  have rax : s1.mem.readSize .q (s1.regs.get .rsi + 0) = nv (L m a).mode := by
    rw [rsi, h.level_u64 k1 0 (by simp)]; simp [L, levelAt]
  have G (g : GPR) (v : Val) (hg : s1.regs.get g = v) (n1 : g ≠ .rbx) (n2 : g ≠ .r12) (n3 : g ≠ .r13)
      (n4 : g ≠ .r14) (n5 : g ≠ .rax) : (runBlock pre s1).regs.get g = v := by
    rw [regs2, Regs.get_set_ne _ _ _ _ (Ne.symm n5), Regs.get_set_ne _ _ _ _ (Ne.symm n4),
      Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n1), hg]
  refine ⟨tr1 ++ tr2, runBlock pre s1, p1.append p2, ⟨l2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [fl2, df_sub, df1]
  · exact G _ _ sp1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [regs2]; simp (config := {decide := true}) [Regs.get_set_ne, g1, h.rdi]
  · rw [regs2]; simp (config := {decide := true}) [Regs.get_set_ne, g1, h.rsi]
  · rw [regs2, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same]
    exact r13
  · rw [regs2]; simp (config := {decide := true}) [Regs.get_set_ne, g1, h.rcx]
  · exact G _ _ (g1 _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact G _ _ (g1 _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [mem2, mem1]; rfl
  · rw [rip2, pc1, pc_next]
  · rw [regs2, Regs.get_set_same]; exact rax
  · rw [fl2, rax]; exact ne_sub _ _ _

end Setup

end Ssz.X86_64.ssz_child_level
