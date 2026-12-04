import SszProofs.X86_64.ssz_subtree_root.Loop3

/-! The end of a leaf turn of `ssz_subtree_root` (0x12b to label 20): `F[j] := h`, `rbp += 1`,
`jmp` back (13 instructions). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- An 8-byte access inside a 32-byte writable buffer is allowed in both directions. -/
theorem acc32 (A : Nat) (fit : A + 32 ≤ 2 ^ 64) (hA : ∀ p, Within A 32 p → writable m a p) (w : Bool) (d : Val)
    (hd : d.toNat + 8 ≤ 32) (jj : Nat) (hj : jj < 8) : Allowed m a w (nv A + d + BitVec.ofNat 64 jj) := by
  have : Within A 32 (nv A + d + BitVec.ofNat 64 jj) := by
    rw [nv_add, nv_add, toNat_ofNat_lt (show jj < 2 ^ 64 by omega)]
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  cases w
  · right; exact hA _ this
  · exact hA _ this

theorem copy_safe (A B : Nat) (fA : A + 32 ≤ 2 ^ 64) (fB : B + 32 ≤ 2 ^ 64) (wA : ∀ p, Within A 32 p → writable m a p)
    (wB : ∀ p, Within B 32 p → writable m a p) :
    SafeAcc e (Allowed m a) [⟨false, nv B + 0, 8⟩, ⟨false, nv B + 8, 8⟩, ⟨false, nv B + 0x10, 8⟩, ⟨false, nv B + 0x18, 8⟩,
      ⟨true, nv A + 0, 8⟩, ⟨true, nv A + 8, 8⟩, ⟨true, nv A + 0x10, 8⟩, ⟨true, nv A + 0x18, 8⟩] := by
  intro acc hacc jj hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
  right; right
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.acc32 B fB wB false 0 (by decide) jj hj
  · exact h.acc32 B fB wB false 8 (by decide) jj hj
  · exact h.acc32 B fB wB false 0x10 (by decide) jj hj
  · exact h.acc32 B fB wB false 0x18 (by decide) jj hj
  · exact h.acc32 A fA wA true 0 (by decide) jj hj
  · exact h.acc32 A fA wA true 8 (by decide) jj hj
  · exact h.acc32 A fA wA true 0x10 (by decide) jj hj
  · exact h.acc32 A fA wA true 0x18 (by decide) jj hj

/-- Text apart of 4 words of a writable 32-byte buffer. -/
theorem ta32 (A : Nat) (fA : A + 32 ≤ 2 ^ 64) (wA : ∀ p, Within A 32 p → writable m a p) :
    ∀ k, k < 4 → TextApart e.link (nv (A + 8 * k)) := by
  intro k hk
  apply h.textApart_writable _ (by omega)
  intro p lo hi
  exact wA p ⟨by omega, by omega⟩

theorem slot_w (j : Nat) (hj : j ≤ dp m a) : ∀ p, Within (subtreeSlotAt a.work j) 32 p → writable m a p :=
  fun p hp => (h.slot_bytes j hj p hp).2.2.2

theorem node_w : ∀ p, Within (hN m a) 32 p → writable m a p := fun p hp => (h.node_bytes p hp).2.2

/-- The store of label 21's end, `rbp += 1` and `jmp` to label 20. -/
theorem store_part {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (pc : u.rip = pcAt e.link 0x12b) (hjd : j ≤ dp m a) (hk : k + 1 < 2 ^ 64) :
    ∃ tr v, SPiece e m a N u v tr 13 ∧ LSt e m a v (k + 1) (setSlot F j hc) hc ∧ v.rip = pcAt e.link 0xc7 := by
  have c := s.l.core
  have r := h.room; have := h.big
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have lf := h.levelFits
  have d64 := h.depth_le64
  have text := h.text_core c
  have s38 : u.regs.get .rsp + 0x38 = fs e 0x38 := by rw [c.rsp, h.sp_add]; rfl
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x12b storeH l_storeH u pc
    (storeH_straight u c.live e.link text) storeH_plain (by
      rw [storeH_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x38 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [storeH_rsp u c.live x hx, c.rsp]; exact h.dsp)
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
  obtain ⟨tr2, p2⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x138 (copy32 .r15 .rdx 3)
    l_storeC s1 (by rw [rip1, pc, pcOf_next])
    (copy_straight s1 l1 .r15 .rdx 3 _ hA (by decide) (by decide) e.link (h.text_core l1s.core)
      (h.ta32 _ fA (h.slot_w j hjd))) (copy_plain _ _ _)
    (by rw [copy_access s1 l1 .r15 .rdx 3 _ _ hB hA (by decide) (by decide)]
        exact h.copy_safe _ _ fA fB (h.slot_w j hjd) h.node_w)
    (fun x hx => by rw [copy_rsp s1 l1 .r15 .rdx 3 x hx, l1s.core.rsp]; exact h.dsp)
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
  have p3 := h.one_frame 0x156 (incR .rbp) l_incB s2 core2 (by rw [rip2, rip1, pc, pcOf_next, pcOf_next]) rfl rfl
    (by rw [incR, accessOf_incR]; simp)
  rw [incR, ssz_get_generalized_index.inc_step s2 core2.live] at p3
  generalize hs3 : ({s2 with regs := s2.regs.set .rbp (s2.regs.get .rbp + 1#64), rip := s2.rip + BitVec.ofNat 64 3, flags := Flags.inc .q (s2.regs.get .rbp) s2.flags} : Cpu) = s3 at p3
  have l3 : LSt e m a s3 (k + 1) (setSlot F j hc) hc := by
    refine ⟨h.core_transfer core2 (by rw [← hs3]; exact core2.live)
      (by rw [← hs3]; show (Flags.inc _ _ _).df = false; rw [df_inc]; exact core2.df) (fun g hg => ?_) (by rw [← hs3]),
      ?_, by rw [← hs3]; exact fr2, by rw [← hs3]; exact hv2, by rw [← hs3]; exact wz2⟩
    · have : g ≠ .rbp := by rcases hg with q | q | q | q | q | q <;> subst q <;> decide
      rw [← hs3]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
    · rw [← hs3]; simp only [Regs.get_set_same]; rw [rbp2, ← BitVec.ofNat_add]
  have p4 := jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x159 5 0xc7 _ l_jmp20 (t_jmp20 e.link) (by decide)
    h.adm.valid s3 (by rw [← hs3]; show s2.rip + _ = _; rw [rip2, rip1, pc, pcOf_next, pcOf_next, pcOf_next])
    l3.core.live (h.text_core l3.core) (by rw [l3.core.rsp]; exact h.dsp)
  refine ⟨_, _, ((p1.append p2).append p3).append p4,
    h.lst_transfer l3 l3.core.live l3.core.df (fun _ _ => rfl) rfl, rfl⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
