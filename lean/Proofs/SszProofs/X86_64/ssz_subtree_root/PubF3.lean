import SszProofs.X86_64.ssz_subtree_root.PubF2

/-! The zero path of `ssz_subtree_root` (0x3a to label 90) with its exact access list
(`zero_x`, a copy of `zero_path` with `XP` pieces). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem zero_x {u : Cpu} (hu : AtB e m a u) (rip : u.rip = pcAt e.link 0x3a) :
    ∃ g, XP e m a N u g 13 ([⟨false, fs e 8, 8⟩, ⟨false, nv a.ctx + 0x28, 8⟩, ⟨false, fs e 16, 8⟩] ++
      cpAcc a.out (ctxZero m a.ctx + 32 * dp m a)) ∧ Exit e g ∧ LvKeep a u g := by
  have r := h.room; have := h.big
  have zf := h.zeroFits
  have of := h.outFits
  have d64 := h.depth_le64
  have text := h.text_off hu.off
  have sp8 : u.regs.get .rsp + 8 = fs e 8 := by rw [hu.rsp, h.sp_add]; rfl
  have sp16 : u.regs.get .rsp + 0x10 = fs e 16 := by rw [hu.rsp, h.sp_add]; rfl
  have safe : SafeAcc e (Allowed m a) (accessList (observe u zeroH)) := by
    rw [zeroH_access u hu.live, sp8, sp16, hu.rbx]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl
    · left; exact h.fs_stack 8 j (by simp at hj; omega)
    · right; right; show readable m a _ ∨ writable m a _; left
      have hj' : j < 8 := hj
      have cf := h.ctxFits
      rw [show (0x28 : Val) = nv 40 from rfl, nv_add, nv_add, toNat_ofNat_lt (show (40 : Nat) < 2 ^ 64 by omega),
        toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_assoc]
      exact h.within_ctx _ (by omega)
    · left; exact h.fs_stack 16 j (by simp at hj; omega)
  have p1 := xp_block (N := N) (m := m) (a := a) 0x3a zeroH l_zeroH u rip
    (zeroH_straight u hu.live e.link text) zeroH_plain safe
    (fun x hx => by rw [zeroH_rsp u hu.live x hx, hu.rsp]; exact h.dsp)
  rw [zeroH_access u hu.live, sp8, sp16, hu.rbx] at p1
  obtain ⟨l1, rip1, mem1, df1, rcx1, rdx1, oth1⟩ := zeroH_facts u hu.live
  generalize hs1 : runBlock zeroH u = s1 at p1 l1 rip1 mem1 df1 rcx1 rdx1 oth1
  set Z := ctxZero m a.ctx + 32 * dp m a with hZ
  have cx : s1.regs.get .rcx = nv Z := by
    rw [rcx1, sp8, hu.sDp, hu.rbx, h.ctx_zero_read hu.off, ssz_level_leaf.shl5 _ (by omega), ← BitVec.ofNat_add, hZ,
      Nat.add_comm]
  have dx : s1.regs.get .rdx = nv a.out := by rw [rdx1, sp16, hu.sOut]
  have off1 : ∀ p, ¬stack e p → s1.mem.read p = m p := by rw [mem1]; exact hu.off
  have t1 : TextLoaded e.link s1.mem := h.text_off off1
  have ns : (GPR.rcx ≠ GPR.r8 ∧ GPR.rcx ≠ GPR.r9 ∧ GPR.rcx ≠ GPR.r10 ∧ GPR.rcx ≠ GPR.r11) := by decide
  have nd : (GPR.rdx ≠ GPR.r8 ∧ GPR.rdx ≠ GPR.r9 ∧ GPR.rdx ≠ GPR.r10 ∧ GPR.rdx ≠ GPR.r11) := by decide
  have pc1 : s1.rip = pcAt e.link 0x4c := by rw [rip1, rip, pcOf_next]
  have sp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide) (by decide), hu.rsp]
  have safe2 : SafeAcc e (Allowed m a) (accessList (observe s1 (copy32 .rcx .rdx 3))) := by
    rw [copy_access s1 l1 .rcx .rdx 3 a.out Z cx dx ns nd]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    have rdz (d : Nat) (hd : d + 8 ≤ 32) (hj : j < 8) : Allowed m a false (nv Z + nv d + BitVec.ofNat 64 j) := by
      show readable m a _ ∨ writable m a _; left
      rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega), hZ,
        show ctxZero m a.ctx + 32 * dp m a + d + j = ctxZero m a.ctx + (32 * dp m a + d + j) by omega]
      exact h.within_zero _ (by omega)
    have wro (d : Nat) (hd : d + 8 ≤ 32) (hj : j < 8) : Allowed m a true (nv a.out + nv d + BitVec.ofNat 64 j) := by
      show writable m a _
      rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega),
        Nat.add_assoc]
      exact h.within_out _ (by omega)
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> right <;> right
    · exact rdz 0 (by omega) hj
    · exact rdz 8 (by omega) hj
    · exact rdz 16 (by omega) hj
    · exact rdz 24 (by omega) hj
    · exact wro 0 (by omega) hj
    · exact wro 8 (by omega) hj
    · exact wro 16 (by omega) hj
    · exact wro 24 (by omega) hj
  have ta : ∀ k, k < 4 → TextApart e.link (nv (a.out + 8 * k)) := fun k hk =>
    h.textApart_writable _ (by omega) (fun p lo hi => Or.inl ⟨by omega, by omega⟩)
  have p2 := xp_block (N := N) (m := m) (a := a) 0x4c (copy32 .rcx .rdx 3)
    l_zeroC s1 pc1 (copy_straight s1 l1 .rcx .rdx 3 a.out dx ns nd e.link t1 ta) (copy_plain _ _ _) safe2
    (fun x hx => by rw [copy_rsp s1 l1 _ _ _ x hx, sp1]; exact h.dsp)
  rw [copy_access s1 l1 .rcx .rdx 3 a.out Z cx dx ns nd] at p2
  obtain ⟨l2, rip2, mem2, fl2, oth2⟩ := copy_facts s1 l1 .rcx .rdx 3 a.out Z cx dx ns nd
  generalize hs2 : runBlock (copy32 .rcx .rdx 3) s1 = s2 at p2 l2 rip2 mem2 fl2 oth2
  have off2 : ∀ p, ¬Within a.out 32 p → ¬stack e p → s2.mem.read p = m p := by
    intro p hp ns'
    rw [mem2, copy4_outside _ _ _ _ of p (by unfold Within at hp; omega)]
    exact off1 p ns'
  have t2 : TextLoaded e.link s2.mem := h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    rw [off2 p (fun w => h.adm.dataApart p (Or.inl w) c) (fun st' => (h.adm.stackApart p st').1 c), h.adm.memory])
  have sp2 : s2.regs.get .rsp = SP e := by rw [oth2 .rsp (by decide) (by decide) (by decide) (by decide), sp1]
  have p3 := xp_one (jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x6a 5 0x233 0x1c4 l_jmpZ (t_jmpZ e.link)
    (by decide) h.adm.valid s2 (by rw [rip2, pc1, pcOf_next]) l2 t2 (by rw [sp2]; exact h.dsp)) rfl
  have lk : LvKeep a u {s2 with rip := pcAt e.link 0x233} := h.lvKeep_out (fun p hp => by
    show s2.mem.read p = u.mem.read p
    rw [mem2, copy4_outside _ _ _ _ of p (by unfold Within at hp; omega), mem1])
  refine ⟨_, ((p1.append p2).append p3).congr rfl (by simp [zeroH, copy32])
    (by simp [jmp, accessOf_jmp, cpAcc]),
    ⟨l2, t2, by show s2.flags.df = false; rw [fl2, df1, hu.df], rfl, sp2, ?_⟩, lk⟩
  intro p lo hi
  show s2.mem.read p = _
  rw [mem2, copy4_outside _ _ _ _ of p ?_, mem1]
  · exact hu.saved p lo hi
  · by_contra c
    exact h.writable_not_stack (p := p) (Or.inl ⟨by omega, by omega⟩) (h.stack_frame p (by omega) hi)

end Setup

end Ssz.X86_64.ssz_subtree_root
