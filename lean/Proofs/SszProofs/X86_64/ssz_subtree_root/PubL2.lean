import SszProofs.X86_64.ssz_subtree_root.PubL1
import SszProofs.X86_64.ssz_subtree_root.PubLeaf3

/-! Exact access lists (`XP`) of the local parts around the calls of the leaf and merge loops:
`leafB_x` (the leaf block before the leaf call), `j0_x` (`j := 0` after it), `merge_pre_x`
(label 21 test and the merge block before the hash call), `mst_hash` (the merge state after the
hash call), `merge_post_x` (`j += 1`, `jmp`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem leafB_x {u : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a u k F hv)
    (pc : u.rip = pcAt e.link 0xd2) :
    ∃ s1, XP e m a N u s1 8 [⟨false, fs e 0, 8⟩, ⟨true, fs e 0x20, 8⟩, ⟨false, fs e 0x30, 8⟩] ∧
      LSt e m a s1 k F hv ∧ s1.rip = pcAt e.link 0xf1 ∧
      s1.regs.get .rdi = nv a.ctx ∧ s1.regs.get .rsi = nv a.level ∧ s1.regs.get .rdx = nv (xW e) ∧
      s1.regs.get .rcx = nv (lw m a) ∧ s1.regs.get .r8 = nv (hN m a) ∧
      s1.mem.readSize .q (fs e 0x20) = nv (lo0 m a + k) ∧
      (∀ p, ¬stack e p → s1.mem.read p = u.mem.read p) := by
  have c := s.core
  have r := h.room; have := h.big
  have text := h.text_core c
  have s0 : u.regs.get .rsp + 0 = fs e 0 := by rw [c.rsp, h.sp_add]; rfl
  have s20 : u.regs.get .rsp + 0x20 = fs e 0x20 := by rw [c.rsp, h.sp_add]; rfl
  have s30 : u.regs.get .rsp + 0x30 = fs e 0x30 := by rw [c.rsp, h.sp_add]; rfl
  have safe : SafeAcc e (Allowed m a) (accessList (observe u leafB)) := by
    rw [leaf_access u c.live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl
    · left; exact h.fs_acc u c false 0 (by decide) j (by simpa using hj)
    · left; exact h.fs_acc u c true 0x20 (by decide) j (by simpa using hj)
    · left; exact h.fs_acc u c false 0x30 (by decide) j (by simpa using hj)
  have p1 := xp_block (N := N) (m := m) (a := a) 0xd2 leafB l_leaf u pc
    (leaf_straight u c.live e.link text (by rw [s20]; exact h.textApart_stack _ (by omega) (by omega))) leaf_plain safe
    (fun x hx => by rw [leaf_rsp u c.live x hx, c.rsp]; exact h.dsp)
  rw [leaf_access u c.live, s0, s20, s30] at p1
  obtain ⟨l1, rip1, mem1, df1, rdi1, rsi1, rdx1, rcx1, r81, oth1⟩ := leaf_facts u c.live
  generalize hs1 : runBlock leafB u = s1 at p1 l1 rip1 mem1 df1 rdi1 rsi1 rdx1 rcx1 r81 oth1
  have val : u.mem.readSize .q (u.regs.get .rsp + 0) + u.regs.get .rbp = nv (lo0 m a + k) := by
    rw [s0, c.sLo, s.rbp, ← BitVec.ofNat_add]
  rw [val, s20] at mem1
  rw [val, s20, s30] at rcx1
  have regs1 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s1.regs.get g = u.regs.get g := by
    intro g hg
    apply oth1 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have s1s : LSt e m a s1 k F hv := h.lst_fs s 0x20 (by simp) _ l1 (by rw [df1]; exact c.df) regs1 mem1
  refine ⟨s1, p1, s1s, by rw [rip1, pc, pcOf_next], by rw [rdi1, c.rbx], by rw [rsi1, c.r12],
    by rw [rdx1, s20], by rw [rcx1, h.slot_other _ 0x30 0x20 (by omega) (by omega) (by omega)]; exact c.sLw,
    by rw [r81, c.r15], by rw [mem1, load_store], fun p ns => by
      rw [mem1]; exact h.store_fs_off _ 0x20 (by omega) _ p ns⟩

/-- `j := 0` at 0xf6 after the leaf call. -/
theorem j0_x {f : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a f k F hv)
    (ripf : f.rip = pcAt e.link 0xf6) :
    ∃ v, XP e m a N f v 1 [⟨true, fs e 0x38, 8⟩] ∧ MSt e m a v k 0 F hv ∧ v.rip = pcAt e.link 0xff ∧
      (∀ p, ¬stack e p → v.mem.read p = f.mem.read p) := by
  have cf := s.core
  have s38 : f.regs.get .rsp + 0x38 = fs e 0x38 := by rw [cf.rsp, h.sp_add]; rfl
  have p3 := xp_one (h.one_frame 0xf6 _ l_j0 f cf ripf rfl rfl (by
    rw [stI, accessOf_stImm]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x38, by omega, rfl⟩)) rfl
  rw [stI, accessOf_stImm, stImm_step f cf.live, s38] at p3
  refine ⟨_, p3, ⟨h.lst_fs s 0x38 (by simp) _ cf.live cf.df (fun _ _ => rfl) rfl, ?_⟩, ?_, ?_⟩
  · show (f.mem.writeSize .q (fs e 0x38) 0).readSize .q (fs e 0x38) = _
    rw [load_store]; rfl
  · show f.rip + _ = _; rw [ripf, pcOf_next]
  · intro p ns; exact h.store_fs_off _ 0x38 (by omega) _ p ns

theorem merge_pre_x {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (pc : u.rip = pcAt e.link 0xff) (hk : k < mm m a) (hj : j < 64) (hjd : j ≤ dp m a)
    (hb : k.testBit j = true) :
    ∃ s2, XP e m a N u s2 10 [⟨false, fs e 0x38, 8⟩] ∧ MSt e m a s2 k j F hc ∧ s2.rip = pcAt e.link 0x11f ∧
      s2.regs.get .rdi = nv a.ctx ∧ s2.regs.get .rsi = nv (subtreeSlotAt a.work j) ∧
      s2.regs.get .rdx = nv (hN m a) ∧ s2.regs.get .rcx = nv (hN m a) ∧ s2.mem = u.mem := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  obtain ⟨s1, p1, m1, rcx1, rip1, mem1⟩ := h.test21_x s pc hk hj
  rw [hb, if_pos rfl] at rip1
  have c1 := m1.l.core
  have p2 := xp_block (N := N) (m := m) (a := a) 0x10e mergeB l_merge s1 rip1
    (merge_straight s1 c1.live e.link (h.text_core c1)) merge_plain
    (by rw [merge_access s1 c1.live]; exact safeAcc_nil _ _)
    (fun x hx => by rw [merge_rsp s1 c1.live x hx, c1.rsp]; exact h.dsp)
  rw [merge_access s1 c1.live] at p2
  obtain ⟨l2, rip2, mem2, df2, rdi2, rsi2, rdx2, rcx2, oth2⟩ := merge_facts s1 c1.live
  generalize hs2 : runBlock mergeB s1 = s2 at p2 l2 rip2 mem2 df2 rdi2 rsi2 rdx2 rcx2 oth2
  have regs2 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s2.regs.get g = s1.regs.get g := by
    intro g hg
    apply oth2 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have m2 : MSt e m a s2 k j F hc :=
    ⟨h.lst_transfer m1.l l2 (by rw [df2]; exact c1.df) regs2 mem2, by rw [mem2]; exact m1.j38⟩
  have slotA : subtreeSlotAt a.work j = a.work + 8 + 32 * j := rfl
  have hsl : s2.regs.get .rsi = nv (subtreeSlotAt a.work j) := by
    rw [rsi2, c1.r14, rcx1, ssz_level_leaf.shl5 j (by omega), slotA]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, toNat_ofNat_lt (show a.work + 8 < 2 ^ 64 by omega),
      toNat_ofNat_lt (show 32 * j < 2 ^ 64 by omega), toNat_ofNat_lt (show a.work + 8 + 32 * j < 2 ^ 64 by omega)]
    simp; omega
  exact ⟨s2, (p1.append p2).congr rfl rfl (by simp), m2, by rw [rip2, rip1, pcOf_next], by rw [rdi2, c1.rbx], hsl,
    by rw [rdx2, c1.r15], by rw [rcx2, c1.r15], by rw [mem2, mem1]⟩

/-- The merge state after the hash call. -/
theorem mst_hash {u f : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (hjd : j ≤ dp m a) (hp : HashPost e m a 0x11f (subtreeSlotAt a.work j) (hN m a) u f) :
    MSt e m a f k j F (hashPair (F j) hc) := by
  obtain ⟨cf, ripf, gf, hf, keepf, slotf⟩ := hp
  refine ⟨⟨cf, by rw [gf .rbp (by simp [calleeSaved])]; exact s.l.rbp, h.fr_keep s.l.fr keepf, ?_,
    h.wz_keep s.l.wz keepf⟩, by rw [slotf 0x38 (by omega)]; exact s.j38⟩
  rw [hf, s.l.fr j hjd, s.l.hv]

theorem merge_post_x {f : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a f k j F hc)
    (ripf : f.rip = pcAt e.link 0x124) :
    ∃ v, XP e m a N f v 2 [⟨false, fs e 0x38, 8⟩, ⟨true, fs e 0x38, 8⟩] ∧ MSt e m a v k (j + 1) F hc ∧
      v.rip = pcAt e.link 0xff ∧ (∀ p, ¬stack e p → v.mem.read p = f.mem.read p) := by
  have cf := s.l.core
  have p4 := xp_one (h.one_frame 0x124 _ l_incJ f cf ripf rfl rfl (by
    intro x hx
    obtain ⟨xa, xb⟩ := accessOf_incM .rsp 0x38 5 f x hx
    exact ⟨xb, 0x38, by omega, xa⟩)) rfl
  have s38 : f.regs.get .rsp + 0x38 = fs e 0x38 := by rw [cf.rsp, h.sp_add]; rfl
  rw [incM, accessOf_incM', incM_step' f cf.live] at p4
  generalize hs4 : ({f with rip := f.rip + BitVec.ofNat 64 5, flags := Flags.inc .q (f.mem.readSize .q (f.regs.get .rsp + 0x38)) f.flags, mem := f.mem.writeSize .q (f.regs.get .rsp + 0x38) (f.mem.readSize .q (f.regs.get .rsp + 0x38) + 1#64)} : Cpu) = s4 at p4
  rw [s38] at p4
  have m4 : MSt e m a s4 k (j + 1) F hc := by
    refine ⟨h.lst_fs s.l 0x38 (by simp) (nv (j + 1)) (by rw [← hs4]; exact cf.live)
      (by rw [← hs4]; show (Flags.inc _ _ _).df = false; rw [df_inc]; exact cf.df) (fun _ _ => by rw [← hs4])
      (by rw [← hs4]; show f.mem.writeSize .q _ _ = _; rw [s38, s.j38, ← BitVec.ofNat_add]), ?_⟩
    rw [← hs4]; show (f.mem.writeSize .q _ _).readSize .q _ = _
    rw [s38, load_store, s.j38, ← BitVec.ofNat_add]
  have p5 := xp_one (jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x129 2 0xff _ l_jmp21 (t_jmp21 e.link)
    (by decide) h.adm.valid s4 (by rw [← hs4]; show f.rip + _ = _; rw [ripf, pcOf_next]) m4.l.core.live
    (h.text_core m4.l.core) (by rw [m4.l.core.rsp]; exact h.dsp)) rfl
  refine ⟨_, (p4.append p5).congr rfl rfl (by simp [jmp, accessOf_jmp]),
    ⟨h.lst_transfer m4.l m4.l.core.live m4.l.core.df (fun _ _ => rfl) rfl, m4.j38⟩, rfl, fun p ns => ?_⟩
  show s4.mem.read p = _
  rw [← hs4]; show (f.mem.writeSize .q _ _).read p = _
  rw [s38]; exact h.store_fs_off _ 0x38 (by omega) _ p ns

end Setup

end Ssz.X86_64.ssz_subtree_root
