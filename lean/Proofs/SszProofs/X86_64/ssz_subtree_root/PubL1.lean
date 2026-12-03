import SszProofs.X86_64.ssz_subtree_root.PubX

/-! Exact access lists (`XP`) of the fixed-length local parts of the leaf and merge loops:
`test20_x` (label 20 test), `test21_x` (label 21 test), `store_part_x` (store of label 21's end,
`rbp += 1`, `jmp`). Copies of `test20`, `test21`, `store_part` with `XP` pieces. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of `copy32` from `B` to `A`. -/
def cpAcc (A B : Nat) : List DataAccess :=
  [⟨false, nv B + 0, 8⟩, ⟨false, nv B + 8, 8⟩, ⟨false, nv B + 0x10, 8⟩, ⟨false, nv B + 0x18, 8⟩,
    ⟨true, nv A + 0, 8⟩, ⟨true, nv A + 8, 8⟩, ⟨true, nv A + 0x10, 8⟩, ⟨true, nv A + 0x18, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem test20_x {u : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a u k F hv)
    (pc : u.rip = pcAt e.link 0xc7) (hk : k ≤ mm m a) :
    ∃ v, XP e m a N u v 2 [⟨false, fs e 0x18, 8⟩] ∧ LSt e m a v k F hv ∧
      v.rip = (if k < mm m a then pcAt e.link 0xd2 else pcAt e.link 0x15e) ∧ v.mem = u.mem := by
  have c := s.core
  have mlt : mm m a < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : cnt m a = (levelAt m a.level).count := rfl
    have : mm m a ≤ cnt m a - lo0 m a := by unfold mm subtreeLeaves; split <;> omega
    omega
  have s18 : u.regs.get .rsp + 0x18 = fs e 0x18 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_one (h.one_frame 0xc7 _ l_cmp20 u c pc rfl rfl (by
    rw [binM, accessOf_cmpRM]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x18, by omega, rfl⟩)) rfl
  have a1 : accessOf (binM .cmp .rbp .rsp 0x18 5) u = [⟨false, fs e 0x18, 8⟩] := by
    rw [binM, accessOf_cmpRM, s18]
  rw [a1, binM, cmpRM_step' u c.live] at p1
  generalize hs1 : ({u with rip := u.rip + BitVec.ofNat 64 5, flags := Flags.sub .q (u.regs.get .rbp) (u.mem.readSize .q (u.regs.get .rsp + 0x18)) u.flags} : Cpu) = s1 at p1
  have l1 : s1.ms = none := by rw [← hs1]; exact c.live
  have s1s : LSt e m a s1 k F hv := h.lst_transfer s (by rw [← hs1]; exact c.live)
    (by rw [← hs1]; show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact c.df) (fun g _ => by rw [← hs1])
    (by rw [← hs1])
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0xcc 6 0x15e .ae 0x8c l_jae20 (t_jae20 e.link)
    (by decide) h.adm.valid s1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]) l1 (h.text_core s1s.core)
    (by rw [s1s.core.rsp]; exact h.dsp)
  have ev : Cc.ae.eval s1.flags = decide (mm m a ≤ k) := by
    rw [← hs1]; show Cc.ae.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.ae_sub, s.rbp, c.rsp, h.sp_add, show (0x18 : Val).toNat = 0x18 from rfl, c.sM,
      toNat_ofNat_lt mlt, toNat_ofNat_lt (by omega)]
  have q2 := xp_one p2 rfl
  rw [ev] at q2
  generalize hd : decide (mm m a ≤ k) = d at q2
  refine ⟨_, (p1.append q2).congr rfl rfl (by simp [jcc, accessOf_jcc]),
    h.lst_transfer s1s l1 s1s.core.df (fun _ _ => rfl) rfl, ?_, by show s1.mem = u.mem; rw [← hs1]⟩
  cases d
  · have q : k < mm m a := by have := of_decide_eq_false hd; omega
    rw [if_pos q]
    show (if (false = true) then pcAt e.link 0x15e else pcAt e.link (0xcc + 6)) = pcAt e.link 0xd2
    rw [if_neg Bool.false_ne_true]
  · have q : ¬k < mm m a := by have := of_decide_eq_true hd; omega
    rw [if_neg q]
    show (if (true = true) then pcAt e.link 0x15e else pcAt e.link (0xcc + 6)) = pcAt e.link 0x15e
    rw [if_pos rfl]

theorem test21_x {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (pc : u.rip = pcAt e.link 0xff) (hk : k < mm m a) (hj : j < 64) :
    ∃ v, XP e m a N u v 5 [⟨false, fs e 0x38, 8⟩] ∧ MSt e m a v k j F hc ∧ v.regs.get .rcx = nv j ∧
      v.rip = (if k.testBit j then pcAt e.link 0x10e else pcAt e.link 0x12b) ∧ v.mem = u.mem := by
  have c := s.l.core
  have text := h.text_core c
  obtain ⟨kd, k64⟩ := h.k_lt k hk
  have s38 : u.regs.get .rsp + 0x38 = fs e 0x38 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_block (N := N) (m := m) (a := a) 0xff m21B l_m21 u pc
    (m21_straight u c.live e.link text) m21_plain (by
      rw [m21_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x38 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [m21_rsp u c.live x hx, c.rsp]; exact h.dsp)
  rw [m21_access u c.live, s38] at p1
  obtain ⟨l1, rip1, mem1, df1, ev1, rcx1, oth1⟩ := m21_facts u c.live
  generalize hs1 : runBlock m21B u = s1 at p1 l1 rip1 mem1 df1 ev1 rcx1 oth1
  have regs1 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s1.regs.get g = u.regs.get g := by
    intro g hg
    apply oth1 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have m1 : MSt e m a s1 k j F hc := ⟨h.lst_transfer s.l l1 (by rw [df1]; exact c.df) regs1 mem1, by rw [mem1]; exact s.j38⟩
  rw [s38, s.j38, s.l.rbp, shr_bit k j (by omega) hj] at ev1
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x10c 2 0x12b .e 0x1d l_je21 (t_je21 e.link)
    (by decide) h.adm.valid s1 (by rw [rip1, pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)
  have q2 := xp_one p2 rfl
  rw [ev1] at q2
  refine ⟨_, (p1.append q2).congr rfl rfl (by simp [jcc, accessOf_jcc]),
    ⟨h.lst_transfer m1.l l1 m1.l.core.df (fun _ _ => rfl) rfl, m1.j38⟩,
    by show s1.regs.get .rcx = _; rw [rcx1, s38, s.j38], ?_, by show s1.mem = u.mem; exact mem1⟩
  show (if (!k.testBit j) = true then pcAt e.link 0x12b else pcAt e.link (0x10c + 2)) = _
  cases k.testBit j <;> rfl

theorem store_part_x {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (pc : u.rip = pcAt e.link 0x12b) (hjd : j ≤ dp m a) (hk : k + 1 < 2 ^ 64) :
    ∃ v, XP e m a N u v 13 ([⟨false, fs e 0x38, 8⟩] ++ cpAcc (subtreeSlotAt a.work j) (hN m a)) ∧
      LSt e m a v (k + 1) (setSlot F j hc) hc ∧ v.rip = pcAt e.link 0xc7 ∧
      (∀ p, ¬Within (subtreeSlotAt a.work j) 32 p → v.mem.read p = u.mem.read p) := by
  have c := s.l.core
  have r := h.room; have := h.big
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have lf := h.levelFits
  have d64 := h.depth_le64
  have text := h.text_core c
  have s38 : u.regs.get .rsp + 0x38 = fs e 0x38 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_block (N := N) (m := m) (a := a) 0x12b storeH l_storeH u pc
    (storeH_straight u c.live e.link text) storeH_plain (by
      rw [storeH_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x38 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [storeH_rsp u c.live x hx, c.rsp]; exact h.dsp)
  rw [storeH_access u c.live, s38] at p1
  obtain ⟨l1, rip1, mem1, df1, rdx1, oth1⟩ := storeH_facts u c.live
  generalize hs1 : runBlock storeH u = s1 at p1 l1 rip1 mem1 df1 rdx1 oth1
  have regs1 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s1.regs.get g = u.regs.get g := by
    intro g hg
    apply oth1 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have l1s : LSt e m a s1 k F hc := h.lst_transfer s.l l1 (by rw [df1]; exact c.df) regs1 mem1
  have slotA : subtreeSlotAt a.work j = a.work + 8 + 32 * j := rfl
  have hA : s1.regs.get .rdx = nv (subtreeSlotAt a.work j) := by
    rw [rdx1, c.r14, s38, s.j38, ssz_level_leaf.shl5 j (by omega), slotA]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, toNat_ofNat_lt (show a.work + 8 < 2 ^ 64 by omega),
      toNat_ofNat_lt (show 32 * j < 2 ^ 64 by omega), toNat_ofNat_lt (show a.work + 8 + 32 * j < 2 ^ 64 by omega)]
    simp; omega
  have hB : s1.regs.get .r15 = nv (hN m a) := by rw [regs1 .r15 (by simp)]; exact c.r15
  have fA : subtreeSlotAt a.work j + 32 ≤ 2 ^ 64 := by rw [slotA]; omega
  have fB : hN m a + 32 ≤ 2 ^ 64 := by omega
  have p2 := xp_block (N := N) (m := m) (a := a) 0x138 (copy32 .r15 .rdx 3)
    l_storeC s1 (by rw [rip1, pc, pcOf_next])
    (copy_straight s1 l1 .r15 .rdx 3 _ hA (by decide) (by decide) e.link (h.text_core l1s.core)
      (h.ta32 _ fA (h.slot_w j hjd))) (copy_plain _ _ _)
    (by rw [copy_access s1 l1 .r15 .rdx 3 _ _ hB hA (by decide) (by decide)]
        exact h.copy_safe _ _ fA fB (h.slot_w j hjd) h.node_w)
    (fun x hx => by rw [copy_rsp s1 l1 .r15 .rdx 3 x hx, l1s.core.rsp]; exact h.dsp)
  rw [copy_access s1 l1 .r15 .rdx 3 _ _ hB hA (by decide) (by decide)] at p2
  obtain ⟨l2, rip2, mem2, fl2, oth2⟩ := copy_facts s1 l1 .r15 .rdx 3 _ _ hB hA (by decide) (by decide)
  generalize hs2 : runBlock (copy32 .r15 .rdx 3) s1 = s2 at p2 l2 rip2 mem2 fl2 oth2
  have regs2 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s2.regs.get g = s1.regs.get g := by
    intro g hg
    apply oth2 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have out : ∀ p : Val, ¬Within (subtreeSlotAt a.work j) 32 p → s2.mem.read p = s1.mem.read p := by
    intro p hp
    rw [mem2]; exact copy4_outside _ _ _ _ fA p (by unfold Within at hp; omega)
  have inA : ∀ p, Within (subtreeSlotAt a.work j) 32 p → ¬stack e p := fun p hp => (h.slot_bytes j hjd p hp).1
  have core2 : Core e m a s2 := by
    apply h.core_mem l1s.core l2 (by rw [fl2]; exact l1s.core.df) (fun g hg => regs2 g (by
      rcases hg with q | q | q | q | q | q <;> simp [q]))
    intro p hp
    apply out p
    intro w
    rcases hp with q | q | q | q
    · exact inA p w q
    · exact q (h.slot_w j hjd p w)
    · have wl : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Apart levelSize at wl
      unfold Within at q w; rw [slotA] at w; omega
    · obtain ⟨_, q⟩ := q; unfold Within at q w; rw [slotA] at w; omega
  have fr2 : FrOK m a s2.mem (setSlot F j hc) := by
    intro i hi
    unfold setSlot
    by_cases q : i = j
    · subst q; rw [if_pos rfl, mem2, rootAt_copy4 _ _ _ fA]
      rw [← l1s.hv]; rfl
    · rw [if_neg q, ← l1s.fr i hi]
      apply h.rootAt_keep _ (by unfold subtreeSlotAt; omega)
      intro t ht
      apply out
      unfold Within subtreeSlotAt
      rw [toNat_ofNat_lt (by omega)]
      rcases Nat.lt_or_gt_of_ne q with q' | q' <;> omega
  have hv2 : rootAt s2.mem.read (hN m a) = hc := by
    rw [← l1s.hv]
    apply h.rootAt_keep _ fB
    intro t ht
    apply out
    unfold Within; rw [toNat_ofNat_lt (by omega), slotA]; omega
  have wz2 : WZ m a s2.mem := by
    intro i hi
    rw [out _ (by unfold Within; rw [toNat_ofNat_lt (by omega), slotA]; omega)]; exact l1s.wz i hi
  have rbp2 : s2.regs.get .rbp = nv k := by rw [regs2 .rbp (by simp)]; exact l1s.rbp
  -- inc rbp
  have p3 := xp_one (h.one_frame 0x156 (incR .rbp) l_incB s2 core2 (by rw [rip2, rip1, pc, pcOf_next, pcOf_next]) rfl rfl
    (by rw [incR, accessOf_incR]; simp)) rfl
  rw [incR, accessOf_incR, ssz_get_generalized_index.inc_step s2 core2.live] at p3
  generalize hs3 : ({s2 with regs := s2.regs.set .rbp (s2.regs.get .rbp + 1#64), rip := s2.rip + BitVec.ofNat 64 3, flags := Flags.inc .q (s2.regs.get .rbp) s2.flags} : Cpu) = s3 at p3
  have l3 : LSt e m a s3 (k + 1) (setSlot F j hc) hc := by
    refine ⟨h.core_transfer core2 (by rw [← hs3]; exact core2.live)
      (by rw [← hs3]; show (Flags.inc _ _ _).df = false; rw [df_inc]; exact core2.df) (fun g hg => ?_) (by rw [← hs3]),
      ?_, by rw [← hs3]; exact fr2, by rw [← hs3]; exact hv2, by rw [← hs3]; exact wz2⟩
    · have : g ≠ .rbp := by rcases hg with q | q | q | q | q | q <;> subst q <;> decide
      rw [← hs3]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
    · rw [← hs3]; simp only [Regs.get_set_same]; rw [rbp2, ← BitVec.ofNat_add]
  have p4 := xp_one (jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x159 5 0xc7 _ l_jmp20 (t_jmp20 e.link)
    (by decide) h.adm.valid s3 (by rw [← hs3]; show s2.rip + _ = _; rw [rip2, rip1, pc, pcOf_next, pcOf_next, pcOf_next])
    l3.core.live (h.text_core l3.core) (by rw [l3.core.rsp]; exact h.dsp)) rfl
  refine ⟨_, (((p1.append p2).append p3).append p4).congr rfl rfl (by simp [jmp, accessOf_jmp, cpAcc]),
    h.lst_transfer l3 l3.core.live l3.core.df (fun _ _ => rfl) rfl, rfl, fun p hp => by
      show s3.mem.read p = _; rw [← hs3]; show s2.mem.read p = _; rw [out p hp, mem1]⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
