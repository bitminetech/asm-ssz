import SszProofs.X86_64.ssz_subtree_root.Loop9

/-! The end of `ssz_subtree_root` after the closing loop (0x1dc to label 90): `out := h` when
`pending`, else `out := F[depth]` (at most 15 instructions). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem out_w : ∀ p, Within a.out 32 p → writable m a p := fun p hp => Or.inl hp

/-- The copy of 32 writable bytes at `B` into `out` keeps `Core`, the level walk and the work
size word, and gives `out` the root at `B`. -/
theorem out_copy {u v : Cpu} (c : Core e m a u) (wz : WZ m a u.mem) (B : Nat) (fB : B + 32 ≤ 2 ^ 64)
    (live : v.ms = none) (df : v.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 → v.regs.get g = u.regs.get g)
    (mem : v.mem = copy4 u.mem u.mem a.out B) :
    Core e m a v ∧ WZ m a v.mem ∧ rootAt v.mem.read a.out = rootAt u.mem.read B := by
  have of := h.outFits
  have lf := h.levelFits
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have wo : Apart a.work (workSize m a.work) a.out 32 := h.entry.2.2.2.2.2.2.2.2.2.2.1
  have ol : Apart a.out 32 a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Apart at wo ol
  unfold levelSize at ol
  have out : ∀ p : Val, ¬Within a.out 32 p → v.mem.read p = u.mem.read p := by
    intro p hp
    rw [mem]; exact copy4_outside _ _ _ _ of p (by unfold Within at hp; omega)
  refine ⟨?_, ?_, ?_⟩
  · apply h.core_mem c live df regs
    intro p hp
    apply out p
    intro w
    rcases hp with q | q | q | q
    · exact h.writable_not_stack (Or.inl w) q
    · exact q (Or.inl w)
    · unfold Within at q w; omega
    · obtain ⟨hm, q⟩ := q
      have := h.lws_ge hm c.lt
      unfold Within at q w; omega
  · intro i hi
    rw [out _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)]; exact wz i hi
  · rw [mem, rootAt_copy4 _ _ _ of]; rfl

/-- From 0x1dc to label 90. -/
theorem fin_part {u : Cpu} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u (dp m a) F hc p)
    (pc : u.rip = pcAt e.link 0x1dc) :
    ∃ tr g n, SPiece e m a N u g tr n ∧ n ≤ 15 ∧ Exit e g ∧ Core e m a g ∧ WZ m a g.mem ∧
      rootAt g.mem.read a.out = (if p then hc else F (dp m a)) := by
  have c := s.l.core
  have d64 := h.depth_le64
  have of := h.outFits
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have s10 : u.regs.get .rsp + 0x10 = fs e 16 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := h.one_frame 0x1dc _ l_fin1 u c pc rfl rfl (by
    rw [ld, accessOf_load]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x10, by omega, rfl⟩)
  rw [ld, movLoad_step u c.live] at p1
  generalize hs1 : ({u with regs := u.regs.set .rdx (u.mem.readSize .q (u.regs.get .rsp + 0x10)), rip := u.rip + BitVec.ofNat 64 5} : Cpu) = s1 at p1
  have m1 : CSt e m a s1 (dp m a) F hc p := h.cst_transfer s (by rw [← hs1]; exact c.live) (by rw [← hs1]; exact c.df)
    (fun g hg => by
      have : g ≠ .rdx := by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
      rw [← hs1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]) (by rw [← hs1])
  have rdx1 : s1.regs.get .rdx = nv a.out := by rw [← hs1]; simp only [Regs.get_set_same]; rw [s10, c.sOut]
  have c1 := m1.l.core
  have p2 := h.one_frame 0x1e1 _ l_fin2 s1 c1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]) rfl rfl (by
    rw [cmpMI, accessOf_cmpMI]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x28, by omega, rfl⟩)
  rw [cmpMI, ssz_get_generalized_index.cmpMI_step s1 c1.live] at p2
  have s28 : s1.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c1.rsp, h.sp_add]; rfl
  generalize hs2 : ({s1 with rip := s1.rip + BitVec.ofNat 64 6, flags := Flags.sub .q (s1.mem.readSize .q (s1.regs.get .rsp + 0x28)) 0 s1.flags} : Cpu) = s2 at p2
  have l2 : s2.ms = none := by rw [← hs2]; exact c1.live
  have m2 : CSt e m a s2 (dp m a) F hc p := h.cst_transfer m1 l2
    (by rw [← hs2]; show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact c1.df) (fun g _ => by rw [← hs2])
    (by rw [← hs2])
  have rdx2 : s2.regs.get .rdx = nv a.out := by rw [← hs2]; exact rdx1
  have pc1 : s1.rip = pcAt e.link 0x1e1 := by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have pc2 : s2.rip = pcAt e.link 0x1e7 := by rw [← hs2]; show s1.rip + _ = _; rw [pc1, pcOf_next]
  have p3 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1e7 2 0x215 .ne 0x2c l_jneF (t_jneF e.link)
    (by decide) h.adm.valid s2 pc2 l2 (h.text_core m2.l.core) (by rw [m2.l.core.rsp]; exact h.dsp)
  have ev : Cc.ne.eval s2.flags = p := by
    rw [← hs2]; show Cc.ne.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.ne_sub, s28, m1.p28, pend_ne]
  rw [ev] at p3
  have svAll : ∀ {g : Cpu}, Core e m a g → g.rip = pcAt e.link 0x233 → Exit e g := fun cg rg =>
    ⟨cg.live, h.text_core cg, cg.df, rg, cg.rsp, cg.saved⟩
  have regsF : ∀ (v w : Cpu), (∀ g, g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → v.regs.get g = w.regs.get g) →
      ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 → v.regs.get g = w.regs.get g :=
    fun v w hvw g hg => hvw g (by rcases hg with q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q <;> subst q <;> decide)
  cases p
  · -- out := F[depth]
    generalize hs3 : ({s2 with rip := if false = true then pcAt e.link 0x215 else pcAt e.link (0x1e7 + 2)} : Cpu) = s3 at p3
    have m3 : CSt e m a s3 (dp m a) F hc false := h.cst_transfer m2 (by rw [← hs3]; exact l2)
      (by rw [← hs3]; exact m2.l.core.df) (fun _ _ => by rw [← hs3]) (by rw [← hs3])
    have c3 := m3.l.core
    have pc3 : s3.rip = pcAt e.link 0x1e9 := by rw [← hs3]; rfl
    have s8 : s3.regs.get .rsp + 8 = fs e 8 := by rw [c3.rsp, h.sp_add]; rfl
    obtain ⟨tr4, p4⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x1e9 outH l_outH1 s3 pc3
      (outH_straight s3 c3.live e.link (h.text_core c3)) outH_plain (by
        rw [outH_access s3 c3.live]
        intro acc hacc jj hjj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc; left; exact h.fs_acc s3 c3 false 8 (by decide) jj (by simpa using hjj))
      (fun x hx => by rw [outH_rsp s3 c3.live x hx, c3.rsp]; exact h.dsp)
    obtain ⟨l4, rip4, mem4, df4, rcx4, oth4⟩ := outH_facts s3 c3.live
    generalize hs4 : runBlock outH s3 = s4 at p4 l4 rip4 mem4 df4 rcx4 oth4
    have m4 : CSt e m a s4 (dp m a) F hc false := h.cst_transfer m3 l4 (by rw [df4]; exact c3.df)
      (fun g hg => oth4 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem4
    rw [s8, c3.sDp, c3.r14, h.slot_reg _ (le_refl _)] at rcx4
    have rdx4 : s4.regs.get .rdx = nv a.out := by
      rw [oth4 .rdx (by decide), ← hs3]; exact rdx2
    have fA : subtreeSlotAt a.work (dp m a) + 32 ≤ 2 ^ 64 := by unfold subtreeSlotAt; omega
    obtain ⟨tr5, p5⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x1f5 (copy32 .rcx .rdx 3)
      l_outC s4 (by rw [rip4, pc3, pcOf_next])
      (copy_straight s4 l4 .rcx .rdx 3 _ rdx4 (by decide) (by decide) e.link (h.text_core m4.l.core)
        (h.ta32 _ of h.out_w)) (copy_plain _ _ _)
      (by rw [copy_access s4 l4 .rcx .rdx 3 _ _ rcx4 rdx4 (by decide) (by decide)]
          exact h.copy_safe _ _ of fA h.out_w (h.slot_w _ (le_refl _)))
      (fun x hx => by rw [copy_rsp s4 l4 .rcx .rdx 3 x hx, m4.l.core.rsp]; exact h.dsp)
    obtain ⟨l5, rip5, mem5, fl5, oth5⟩ := copy_facts s4 l4 .rcx .rdx 3 _ _ rcx4 rdx4 (by decide) (by decide)
    generalize hs5 : runBlock (copy32 .rcx .rdx 3) s4 = s5 at p5 l5 rip5 mem5 fl5 oth5
    obtain ⟨c5, wz5, r5⟩ := h.out_copy m4.l.core m4.l.wz _ fA l5 (by rw [fl5]; exact m4.l.core.df)
      (regsF s5 s4 oth5) mem5
    have p6 := jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x213 2 0x233 _ l_jmpF (t_jmpF e.link) (by decide)
      h.adm.valid s5 (by rw [rip5, rip4, pc3, pcOf_next, pcOf_next]) l5 (h.text_core c5) (by rw [c5.rsp]; exact h.dsp)
    have c6 : Core e m a {s5 with rip := pcAt e.link 0x233} := h.core_transfer c5 l5 c5.df (fun _ _ => rfl) rfl
    refine ⟨_, _, _, ((((p1.append p2).append p3).append p4).append p5).append p6,
      by simp only [outH, copy32, List.length_cons, List.length_nil]; omega, svAll c6 rfl, c6, wz5, ?_⟩
    show rootAt s5.mem.read a.out = _
    rw [r5, m4.l.fr _ (le_refl _)]; rfl
  · -- out := h
    generalize hs3 : ({s2 with rip := if true = true then pcAt e.link 0x215 else pcAt e.link (0x1e7 + 2)} : Cpu) = s3 at p3
    have m3 : CSt e m a s3 (dp m a) F hc true := h.cst_transfer m2 (by rw [← hs3]; exact l2)
      (by rw [← hs3]; exact m2.l.core.df) (fun _ _ => by rw [← hs3]) (by rw [← hs3])
    have c3 := m3.l.core
    have pc3 : s3.rip = pcAt e.link 0x215 := by rw [← hs3]; rfl
    have rdx3 : s3.regs.get .rdx = nv a.out := by rw [← hs3]; exact rdx2
    obtain ⟨tr5, p5⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x215 (copy32 .r15 .rdx 3)
      l_outH s3 pc3
      (copy_straight s3 c3.live .r15 .rdx 3 _ rdx3 (by decide) (by decide) e.link (h.text_core c3)
        (h.ta32 _ of h.out_w)) (copy_plain _ _ _)
      (by rw [copy_access s3 c3.live .r15 .rdx 3 _ _ c3.r15 rdx3 (by decide) (by decide)]
          exact h.copy_safe _ _ of (by omega) h.out_w h.node_w)
      (fun x hx => by rw [copy_rsp s3 c3.live .r15 .rdx 3 x hx, c3.rsp]; exact h.dsp)
    obtain ⟨l5, rip5, mem5, fl5, oth5⟩ := copy_facts s3 c3.live .r15 .rdx 3 _ _ c3.r15 rdx3 (by decide) (by decide)
    generalize hs5 : runBlock (copy32 .r15 .rdx 3) s3 = s5 at p5 l5 rip5 mem5 fl5 oth5
    obtain ⟨c5, wz5, r5⟩ := h.out_copy c3 m3.l.wz _ (by omega) l5 (by rw [fl5]; exact c3.df)
      (regsF s5 s3 oth5) mem5
    refine ⟨_, _, _, (((p1.append p2).append p3).append p5),
      by simp only [copy32, List.length_cons, List.length_nil]; omega, svAll c5 (by rw [rip5, pc3, pcOf_next]), c5, wz5, ?_⟩
    rw [r5, m3.l.hv]; rfl

end Setup

end Ssz.X86_64.ssz_subtree_root
