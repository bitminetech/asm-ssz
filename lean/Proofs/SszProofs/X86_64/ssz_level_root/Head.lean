import SszProofs.X86_64.ssz_level_root.Entry

/-! ENTER and the pre block of `ssz_level_root`: from the entry to the depth compare
at offset 0x3b, with the `Range` (0, depth) at `SP`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

/-- The state at offset `j` (0x3b, 0x43, 0x4a, 0x53): the callee arguments in registers, the `Range` (0, `d`) at `SP`. -/
structure AtS (e : Env) (m : Bytes) (a : Args) (u : Cpu) (j d : Nat) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link j
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.work
  r14 : u.regs.get .r14 = nv a.out
  rdi : u.regs.get .rdi = nv a.ctx
  rsi : u.regs.get .rsi = nv a.level
  rdx : u.regs.get .rdx = SP e
  rcx : u.regs.get .rcx = nv a.work
  r8 : u.regs.get .r8 = nv a.out
  keep : Keep0 e u.mem
  saved : Saved e u.mem
  lo : u.mem.readSize .q (SP e) = 0
  depth : u.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) = nv d

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem sp_add (d : Val) (hd : d.toNat ≤ 104) : SP e + d = nv ((e.cpu.regs.get .rsp).toNat - 104 + d.toNat) := by
  unfold SP; exact nv_add _ _

/-- The bytes of an 8-byte word at `SP + d` are stack bytes. -/
theorem stack_sp (d : Val) (hd : d.toNat ≤ 96) (j : Nat) (hj : j < 8) : stack e (SP e + d + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  rw [h.sp_add d (by omega), nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem text_sp (d : Val) (hd : d.toNat ≤ 96) : TextApart e.link (SP e + d) := by
  have := h.room; have := h.big
  rw [h.sp_add d (by omega)]
  exact h.textApart_stack _ (by omega) (by omega)

theorem stack_sub (d : Val) (hd : 8 ≤ d.toNat ∧ d.toNat ≤ 112) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - d + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  rw [show e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) by
    rw [← h.rsp_sub d.toNat (by omega)]; simp, nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem enter_piece : ∃ tr, RPiece e m a N e.cpu (runBlock (enterCode 0x38 4) e.cpu) tr 7 := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x38 4
  have safe : SafeAcc e (Allowed m a) (accessList (observe e.cpu (enterCode 0x38 4))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.stack_sub _ (by decide) j hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x38 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N := by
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
  exact block_piece lr member 0 (enterCode 0x38 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x38 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat = 112 := by
  have := h.room; have := h.big
  unfold SP
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
  have := (e.cpu.regs.get .rsp).isLt
  omega

theorem head : ∃ tr u, RPiece e m a N e.cpu u tr 19 ∧ AtS e m a u 0x3b (L m a).depth := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  obtain ⟨tr1, p1⟩ := h.enter_piece
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x38 4
  generalize hs1 : runBlock (enterCode 0x38 4) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, ssz_child_level.enter_df e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 104 (by omega)]; bv_omega
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next lr e.link 0 14
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have lf := h.levelFits
  have rsi : s1.regs.get .rsi = nv a.level := by rw [g1 _ (by decide)]; exact h.rsi
  have safe : SafeAcc e (Allowed m a) (accessList (observe s1 preB)) := by
    rw [pre_access s1 l1]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl
    · left; rw [sp1]; exact h.stack_sp 0 (by decide) j hj
    · right; right
      simp only [Allowed, Bool.false_eq_true, if_false] at hj ⊢
      left
      rw [rsi, nv_add, ← BitVec.ofNat_add]
      have w := h.within_level (40 + j) (by omega)
      rw [← Nat.add_assoc] at w
      simpa using w
    · left; rw [sp1]; exact h.stack_sp 8 (by decide) j hj
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := pre_facts s1 l1
  obtain ⟨tr2, p2⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x0e preB l_pre s1 pc1
    (pre_straight s1 l1 e.link t1 (by rw [sp1]; simpa using h.text_sp 0 (by decide))
      (by rw [sp1]; exact h.text_sp 8 (by decide)))
    pre_plain safe (fun x hx => by rw [pre_rsp s1 l1 x hx, sp1]; exact dsp)
  have spn : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  have sp0 : SP e + 0 = nv ((e.cpu.regs.get .rsp).toNat - 104) := by simp [spn]
  have sp8 : SP e + 8 = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [h.sp_add 8 (by decide)]
    show nv ((e.cpu.regs.get .rsp).toNat - 104 + 8) = _
    congr 1; omega
  have kA : Keep0 e (s1.mem.writeSize .q (SP e + 0) 0) := by
    rw [sp0]; exact h.keep0_store k1 _ (by omega) (by omega) 0
  have dpt : preD s1 = nv (L m a).depth := by
    unfold preD; rw [sp1, rsi, show (40 : Val) = nv 40 from rfl, h.level_u64 kA 40 (by decide)]; rfl
  have G (g : GPR) (n1 : g ≠ .rbx) (n2 : g ≠ .r12) (n3 : g ≠ .r13) (n4 : g ≠ .r14) (n5 : g ≠ .rax)
      (n6 : g ≠ .rdi) (n7 : g ≠ .rsi) (n8 : g ≠ .rdx) (n9 : g ≠ .rcx) (n10 : g ≠ .r8) :
      (runBlock preB s1).regs.get g = s1.regs.get g := by
    rw [regs2]; unfold preR
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n5),
      Regs.get_set_ne _ _ _ _ (Ne.symm n6), Regs.get_set_ne _ _ _ _ (Ne.symm n7), Regs.get_set_ne _ _ _ _ (Ne.symm n8),
      Regs.get_set_ne _ _ _ _ (Ne.symm n9), Regs.get_set_ne _ _ _ _ (Ne.symm n10)]
  have memE : (runBlock preB s1).mem =
      (s1.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104)) 0).writeSize .q
        (nv ((e.cpu.regs.get .rsp).toNat - 96)) (nv (L m a).depth) := by
    rw [mem2]; unfold preM; rw [dpt, sp1, sp0, sp8]
  refine ⟨tr1 ++ tr2, runBlock preB s1, p1.append p2, ⟨l2, by rw [fl2, df1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [rip2, pc1, pcOf_next]
  · rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), sp1]
  all_goals first
    | (rw [regs2]; unfold preR; simp (config := {decide := true}) [Regs.get_set_ne, g1, h.rdi, h.rsi, h.rdx, h.rcx, sp1])
    | skip
  · rw [memE]
    exact h.keep0_store (h.keep0_store k1 _ (by omega) (by omega) 0) _ (by omega) (by omega) _
  · rw [memE, mem1]
    exact saved_store (saved_store saved_M1 _ (by omega) (by omega) 0) _ (by omega) (by omega) _
  · rw [memE, spn, ssz_hash_pair.load_through _ _ _ (by omega) (by omega) (by omega)]
    exact load_store _ _ _
  · rw [memE]; exact load_store _ _ _

end Setup

end Ssz.X86_64.ssz_level_root
