import SszProofs.X86_64.ssz_level_leaf.Blocks
import SszProofs.Reference.MerkleWalkBounds

/-! ENTER, the pre block, `cmpq $0, (%r12)` and `jne` of `ssz_level_leaf`: from the entry
to offset 0x24 (packed level, mode 0) or 0x6e (a level of values). -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved cmpMI cmpMId_step accessOf_cmpMId)
open Crypto.ARM64.Imported (DataAccess)

/-- The state after the head, at offset `j`. -/
structure AtJ (e : Env) (m : Bytes) (a : Args) (j : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link j
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.index
  r14 : u.regs.get .r14 = nv a.work
  r15 : u.regs.get .r15 = nv a.out
  rbp : u.regs.get .rbp = e.cpu.regs.get .rbp
  mem : u.mem = M1 e

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem stack_sub (d : Val) (hd : 8 ≤ d.toNat ∧ d.toNat ≤ 64) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - d + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  rw [show e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) by
    rw [← h.rsp_sub d.toNat (by omega)]; simp, nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 160 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega) (by omega)

theorem enter_piece : ∃ tr, LPiece e m a N e.cpu (runBlock (enterCode 0x8 4) e.cpu) tr 7 := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x8 4
  have safe : SafeAcc e (Allowed m a) (accessList (observe e.cpu (enterCode 0x8 4))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.stack_sub _ (by decide) j hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x8 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N := by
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
  exact block_piece ll member 0 (enterCode 0x8 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x8 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _) safe dep

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat = 64 := by
  have := h.room; have := h.big
  unfold SP
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
  have := (e.cpu.regs.get .rsp).isLt
  omega

/-- ENTER and the pre block: at offset 0x1d with the arguments in RBX, R12 to R15. -/
theorem pre : ∃ tr u, LPiece e m a N e.cpu u tr 12 ∧ AtJ e m a 0x1d u := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  obtain ⟨tr1, p1⟩ := h.enter_piece
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x8 4
  generalize hs1 : runBlock (enterCode 0x8 4) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, ssz_child_level.enter_df e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 56 (by omega)]; bv_omega
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next ll e.link 0 14
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := pre_facts s1 l1
  obtain ⟨tr2, p2⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x0e preB l_pre s1 pc1
    (pre_straight s1 l1 e.link t1) pre_plain (by rw [pre_access]; exact safeAcc_nil _ _)
    (fun x hx => by rw [pre_rsp s1 l1 x hx, sp1]; exact dsp)
  refine ⟨tr1 ++ tr2, runBlock preB s1, p1.append p2, ⟨l2, by rw [fl2, df1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [rip2, pc1, pcOf_next]
  all_goals first
    | (rw [regs2]; unfold preR; simp (config := {decide := true}) [Regs.get_set_ne, g1, h.rdi, h.rsi, h.rdx, h.rcx,
        h.r8, sp1])
    | skip
  · rw [mem2, mem1]; rfl

/-- `cmpq $0, (%r12)` and `jne`: to 0x24 for a packed level (mode 0), else to 0x6e. -/
theorem dispatch {u : Cpu} (hu : AtJ e m a 0x1d u) :
    ∃ tr v, LPiece e m a N u v tr 2 ∧ AtJ e m a (if (L m a).mode = modePacked then 0x24 else 0x6e) v := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  have k : Keep0 e u.mem := by rw [hu.mem]; exact h.keep0_M1
  have text : TextLoaded e.link u.mem := h.keep0_text k
  have dep : (e.cpu.regs.get .rsp + 8 - u.regs.get .rsp).toNat ≤ N := by rw [hu.rsp, h.depth_sp]; omega
  have rd : u.mem.readSize .q (u.regs.get .r12 + 0) = nv (L m a).mode := by
    rw [hu.r12, show (0 : Val) = nv 0 from rfl, h.level_u64 k 0 (by decide)]; rfl
  have p1 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x1d (cmpMI .r12 0 0 5) l_cmp u
    hu.rip hu.live text rfl rfl (by
      rw [accessOf_cmpMId]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [hu.r12, show (0 : Val) = nv 0 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
        toNat_ofNat_lt (by omega)]
      have w := h.within_level (0 + j) (by omega)
      rw [← Nat.add_assoc] at w; exact w) dep
  rw [cmpMId_step u hu.live, rd] at p1
  generalize hg : ({u with rip := u.rip + BitVec.ofNat 64 5, flags := Flags.sub .q (nv (L m a).mode) 0 u.flags} : Cpu) = g at p1
  have gl : g.ms = none := by rw [← hg]; exact hu.live
  have gp : g.rip = pcAt e.link 0x22 := by rw [← hg]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
  have gt : TextLoaded e.link g.mem := by rw [← hg]; exact text
  have gd : (e.cpu.regs.get .rsp + 8 - g.regs.get .rsp).toNat ≤ N := by rw [← hg]; exact dep
  have gdf : g.flags.df = false := by rw [← hg]; show (Flags.sub _ _ _ _).df = _; rw [df_sub]; exact hu.df
  have ge : Cc.ne.eval g.flags = !decide ((L m a).mode = modePacked) := by
    rw [← hg]
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 0 u.flags) = _
    rw [ssz_value_level.ne_sub]
    have hl : (L m a).mode < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m a.level
    have e1 : (nv (L m a).mode = (0 : Val)) ↔ (L m a).mode = modePacked :=
      ⟨fun q => by
        have := congrArg BitVec.toNat q
        rwa [toNat_ofNat_lt hl] at this, fun q => by rw [q]; rfl⟩
    simp only [e1]
  have p2 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x22 jneI l_jne g gp gl gt rfl rfl
    (by simp [jneI, accessOf_jcc, safeAcc_nil]) gd
  have keep (j : Nat) (pc : (X86.step jneI g).rip = pcAt e.link j) : AtJ e m a j (X86.step jneI g) := by
    have st : X86.step jneI g = {g with rip := (X86.step jneI g).rip} := by
      unfold jneI
      cases hc : Cc.ne.eval g.flags
      · rw [jcc_not g gl .ne 0x4a 2 hc]
      · have cn : canonical (g.rip + BitVec.ofNat 64 2 + 0x4a) = true := by
          rw [gp, jne_target]; exact pcOf_canonical ll member e.link h.adm.valid 0x6e (by rw [size_eq]; decide)
        rw [jcc_taken g gl .ne 0x4a 2 hc cn]
    rw [st]
    refine ⟨gl, gdf, pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rw [← hg]; first | exact hu.rsp | exact hu.rbx | exact hu.r12 | exact hu.r13 | exact hu.r14 | exact hu.r15 | exact hu.rbp | exact hu.mem)
  by_cases hm : (L m a).mode = modePacked
  · have pc : (X86.step jneI g).rip = pcAt e.link 0x24 := by
      rw [jneI, jcc_not g gl .ne 0x4a 2 (by rw [ge]; simp [hm])]; show g.rip + _ = _; rw [gp, pcOf_next]
    refine ⟨_, _, p1.append p2, ?_⟩
    rw [if_pos hm]; exact keep _ pc
  · have pc : (X86.step jneI g).rip = pcAt e.link 0x6e := by
      have cn : canonical (g.rip + BitVec.ofNat 64 2 + 0x4a) = true := by
        rw [gp, jne_target]; exact pcOf_canonical ll member e.link h.adm.valid 0x6e (by rw [size_eq]; decide)
      rw [jneI, jcc_taken g gl .ne 0x4a 2 (by rw [ge]; simp [hm]) cn]
      show g.rip + _ + _ = _; rw [gp, jne_target]
    refine ⟨_, _, p1.append p2, ?_⟩
    rw [if_neg hm]; exact keep _ pc

end Setup

end Ssz.X86_64.ssz_level_leaf
