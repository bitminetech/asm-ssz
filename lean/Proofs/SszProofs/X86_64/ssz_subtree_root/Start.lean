import SszProofs.X86_64.ssz_subtree_root.Core

/-! From offset 0x6f (`lo < count`) to label 20 (0xc7): the leaf count `mm` (capped at
2^depth when depth < 64), the work split (frontier at `work + 8`, `h`, leaf work `lw`), the
leaf work's size field for a level that is not packed, RBP := 0. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

theorem shl1 (d : Nat) (hd : d < 64) : (1#64 <<< (d % 64)).toNat = 2 ^ d := by
  rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hd, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hd)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem cap_access : accessList (observe s capB) = [] := by
  simp only [observe, capB, movD, shlCl, bin, cmova, accessList, List.flatMap_cons, List.flatMap_nil]
  simp [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, ssz_level_leaf.cmpRR_step,
    cmova_step, live, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses]

theorem cap_rsp : ∀ x ∈ observe s capB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, capB, movD, shlCl, bin, cmova]
  simp (config := {decide := true}) [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step,
    ssz_level_leaf.cmpRR_step, cmova_step, live, Regs.get_set_ne]

theorem cap_straight (link : Link) (text : TextLoaded link s.mem) : Straight link capB s := by
  simp only [Straight, capB, movD, shlCl, bin, cmova]
  simp only [ssz_get_generalized_index.movImmD_step, ssz_get_generalized_index.shlCl_step, ssz_level_leaf.cmpRR_step,
    cmova_step, live]
  simp [text]

end

/-- The state after the count block and `jae`: RAX the leaf count `mm`, at 0x8c. -/
structure AtW (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 0x8c
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.work
  rax : u.regs.get .rax = nv (mm m a)
  off : ∀ p, ¬stack e p → u.mem.read p = m p
  saved : Saved e u.mem
  sLo : u.mem.readSize .q (fs e 0) = nv (lo0 m a)
  sDp : u.mem.readSize .q (fs e 8) = nv (dp m a)
  sOut : u.mem.readSize .q (fs e 16) = nv a.out

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem count_part {u : Cpu} (hu : AtB e m a u) (rip : u.rip = pcAt e.link 0x6f) (hc : lo0 m a < cnt m a) :
    ∃ tr v n, SPiece e m a N u v tr n ∧ n ≤ 9 ∧ AtW e m a v := by
  have d64 := h.depth_le64
  have text := h.text_off hu.off
  have sp8 : u.regs.get .rsp + 8 = fs e 8 := by rw [hu.rsp, h.sp_add]; rfl
  have lc : lo0 m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have cc : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x6f cntB l_cnt u rip
    (cnt_straight u hu.live e.link text) cnt_plain
    (by rw [cnt_access u hu.live, sp8]; intro acc hacc j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc; left; exact h.fs_stack 8 j (by simp at hj; omega))
    (fun x hx => by rw [cnt_rsp u hu.live x hx, hu.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, fl1, ax1, cx1, oth1⟩ := cnt_facts u hu.live
  generalize hs1 : runBlock cntB u = s1 at p1 l1 rip1 mem1 df1 fl1 ax1 cx1 oth1
  have ax : s1.regs.get .rax = nv (cnt m a - lo0 m a) := by
    rw [ax1, hu.rax, hu.rcx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt cc, toNat_ofNat_lt lc, toNat_ofNat_lt (by omega)]; omega
  have cx : s1.regs.get .rcx = nv (dp m a) := by rw [cx1, sp8, hu.sDp]
  have off1 : ∀ p, ¬stack e p → s1.mem.read p = m p := by rw [mem1]; exact hu.off
  have t1 : TextLoaded e.link s1.mem := h.text_off off1
  have sp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide), hu.rsp]
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x7b 2 0x8c .ae 0xf l_jae (t_jae e.link) (by decide)
    h.adm.valid s1 (by rw [rip1, rip, pcOf_next]) l1 t1 (by rw [sp1]; exact h.dsp)
  have ev : Cc.ae.eval s1.flags = decide (64 ≤ dp m a) := by
    rw [fl1, sp8, hu.sDp, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (by omega)]; rfl
  rw [ev] at p2
  generalize hb : decide (64 ≤ dp m a) = b at p2
  have base (w : Cpu) (lw : w.ms = none) (dw : w.flags.df = false) (pw : w.rip = pcAt e.link 0x8c)
      (gw : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → w.regs.get g = u.regs.get g) (mw : w.mem = u.mem)
      (aw : w.regs.get .rax = nv (mm m a)) : AtW e m a w :=
    ⟨lw, dw, pw, by rw [gw .rsp (by decide) (by decide) (by decide), hu.rsp],
      by rw [gw .rbx (by decide) (by decide) (by decide), hu.rbx], by rw [gw .r12 (by decide) (by decide) (by decide), hu.r12],
      by rw [gw .r13 (by decide) (by decide) (by decide), hu.r13], aw, by rw [mw]; exact hu.off,
      by rw [mw]; exact hu.saved, by rw [mw]; exact hu.sLo, by rw [mw]; exact hu.sDp, by rw [mw]; exact hu.sOut⟩
  cases b
  · -- depth < 64: the cap block
    have dlt : dp m a < 64 := by have := of_decide_eq_false hb; omega
    generalize hs2 : ({s1 with rip := if false = true then pcAt e.link 0x8c else pcAt e.link (0x7b + 2)} : Cpu) = s2 at p2
    have l2 : s2.ms = none := by rw [← hs2]; exact l1
    have pc2 : s2.rip = pcAt e.link 0x7d := by rw [← hs2]; rfl
    have t2 : TextLoaded e.link s2.mem := by rw [← hs2]; exact t1
    have sp2 : s2.regs.get .rsp = SP e := by rw [← hs2]; exact sp1
    obtain ⟨tr3, p3⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x7d capB l_cap s2 pc2
      (cap_straight s2 l2 e.link t2) cap_plain (by rw [cap_access s2 l2]; exact safeAcc_nil _ _)
      (fun x hx => by rw [cap_rsp s2 l2 x hx, sp2]; exact h.dsp)
    obtain ⟨l3, rip3, mem3, df3, ax3, oth3⟩ := cap_facts s2 l2
    have ax2 : s2.regs.get .rax = nv (cnt m a - lo0 m a) := by rw [← hs2]; exact ax
    have cx2 : s2.regs.get .rcx = nv (dp m a) := by rw [← hs2]; exact cx
    have d3 : (runBlock capB s2).flags.df = false := by
      rw [df3, ← hs2]; show s1.flags.df = _; rw [df1, hu.df]
    have g3 : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → (runBlock capB s2).regs.get g = u.regs.get g := by
      intro g n1 n2 n3
      rw [oth3 g n1 n2, ← hs2]; show s1.regs.get g = _; rw [oth1 g n1 n3]
    have m3 : (runBlock capB s2).mem = u.mem := by rw [mem3, ← hs2]; exact mem1
    have len : cntB.length + 1 + capB.length ≤ 9 := by decide
    refine ⟨_, _, _, (p1.append p2).append p3, len, base _ l3 d3 (by rw [rip3, pc2, pcOf_next]) g3 m3 ?_⟩
    rw [ax3, ax2, cx2, toNat_ofNat_lt (by omega), shl1 _ dlt, toNat_ofNat_lt (by omega)]
    show _ = nv (subtreeLeaves (cnt m a) (lo0 m a) (dp m a))
    unfold subtreeLeaves
    rw [if_pos dlt]
    split
    · rename_i q
      rw [Nat.min_eq_right (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [shl1 _ dlt, toNat_ofNat_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    · rw [Nat.min_eq_left (by omega)]
  · -- depth = 64
    have dge : 64 ≤ dp m a := of_decide_eq_true hb
    have d1 : s1.flags.df = false := by rw [df1, hu.df]
    have len : cntB.length + 1 ≤ 9 := by decide
    refine ⟨_, _, _, p1.append p2, len, base _ l1 d1 rfl
      (fun g n1 n2 n3 => by show s1.regs.get g = _; rw [oth1 g n1 n3]) (by show s1.mem = _; exact mem1) ?_⟩
    show s1.regs.get .rax = nv (subtreeLeaves (cnt m a) (lo0 m a) (dp m a))
    unfold subtreeLeaves
    rw [if_neg (by omega), ax]

end Setup

end Ssz.X86_64.ssz_subtree_root
