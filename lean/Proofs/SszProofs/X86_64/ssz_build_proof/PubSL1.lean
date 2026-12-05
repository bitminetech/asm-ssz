import SszProofs.X86_64.ssz_hash_tree_root.PubTSub4

/-! `SubLvEq` part 1: the end of `ssz_subtree_root` keeps the `level` bytes. Copies of `fin_x`, `zero_x`
and `tail_two` (PubF1, PubF3 of ssz_subtree_root) that also state that the memory differs from the
start of the piece only inside `out`, and that the final state of the `ret` has the memory of label 90. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

theorem ret_mem (W : Cpu) : (X86.step retI W).mem = W.mem := by
  unfold retI X86.step
  simp [Cpu.stopped, Cpu.readMem, Cpu.setReg, Value.writeView, Op.lockIllegal]
  split
  · rfl
  · split
    · rfl
    · unfold Cpu.halt; split <;> rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem fin_lv {u : Cpu} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u (dp m a) F hc p)
    (pc : u.rip = pcAt e.link 0x1dc) :
    ∃ g, XP e m a N u g (if p then 11 else 15)
      ([⟨false, fs e 16, 8⟩, ⟨false, fs e 0x28, 8⟩] ++
        (if p then cpAcc a.out (hN m a) else [⟨false, fs e 8, 8⟩] ++ cpAcc a.out (subtreeSlotAt a.work (dp m a)))) ∧
      Exit e g ∧ (∀ p, ¬Within a.out 32 p → g.mem.read p = u.mem.read p) := by
  have c := s.l.core
  have d64 := h.depth_le64
  have of := h.outFits
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have s10 : u.regs.get .rsp + 0x10 = fs e 16 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_one (h.one_frame 0x1dc _ l_fin1 u c pc rfl rfl (by
    rw [ld, accessOf_load]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x10, by omega, rfl⟩)) rfl
  have a1 : accessOf (ld .rdx .rsp 0x10 5) u = [⟨false, fs e 16, 8⟩] := by rw [ld, accessOf_load, s10]
  rw [a1, ld, movLoad_step u c.live] at p1
  generalize hs1 : ({u with regs := u.regs.set .rdx (u.mem.readSize .q (u.regs.get .rsp + 0x10)), rip := u.rip + BitVec.ofNat 64 5} : Cpu) = s1 at p1
  have m1 : CSt e m a s1 (dp m a) F hc p := h.cst_transfer s (by rw [← hs1]; exact c.live) (by rw [← hs1]; exact c.df)
    (fun g hg => by
      have : g ≠ .rdx := by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
      rw [← hs1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]) (by rw [← hs1])
  have rdx1 : s1.regs.get .rdx = nv a.out := by rw [← hs1]; simp only [Regs.get_set_same]; rw [s10, c.sOut]
  have c1 := m1.l.core
  have s28 : s1.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c1.rsp, h.sp_add]; rfl
  have p2 := xp_one (h.one_frame 0x1e1 _ l_fin2 s1 c1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]) rfl rfl
    (by
    rw [cmpMI, accessOf_cmpMI]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x28, by omega, rfl⟩)) rfl
  have a2 : accessOf (cmpMI .rsp 0x28 0 6) s1 = [⟨false, fs e 0x28, 8⟩] := by rw [cmpMI, accessOf_cmpMI, s28]
  rw [a2, cmpMI, ssz_get_generalized_index.cmpMI_step s1 c1.live] at p2
  generalize hs2 : ({s1 with rip := s1.rip + BitVec.ofNat 64 6, flags := Flags.sub .q (s1.mem.readSize .q (s1.regs.get .rsp + 0x28)) 0 s1.flags} : Cpu) = s2 at p2
  have l2 : s2.ms = none := by rw [← hs2]; exact c1.live
  have m2 : CSt e m a s2 (dp m a) F hc p := h.cst_transfer m1 l2
    (by rw [← hs2]; show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact c1.df) (fun g _ => by rw [← hs2])
    (by rw [← hs2])
  have rdx2 : s2.regs.get .rdx = nv a.out := by rw [← hs2]; exact rdx1
  have pc1 : s1.rip = pcAt e.link 0x1e1 := by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have pc2 : s2.rip = pcAt e.link 0x1e7 := by rw [← hs2]; show s1.rip + _ = _; rw [pc1, pcOf_next]
  have p3 := xp_one (jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1e7 2 0x215 .ne 0x2c l_jneF
    (t_jneF e.link) (by decide) h.adm.valid s2 pc2 l2 (h.text_core m2.l.core) (by rw [m2.l.core.rsp]; exact h.dsp)) rfl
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
    have p4 := xp_block (N := N) (m := m) (a := a) 0x1e9 outH l_outH1 s3 pc3
      (outH_straight s3 c3.live e.link (h.text_core c3)) outH_plain (by
        rw [outH_access s3 c3.live]
        intro acc hacc jj hjj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc; left; exact h.fs_acc s3 c3 false 8 (by decide) jj (by simpa using hjj))
      (fun x hx => by rw [outH_rsp s3 c3.live x hx, c3.rsp]; exact h.dsp)
    rw [outH_access s3 c3.live, s8] at p4
    obtain ⟨l4, rip4, mem4, df4, rcx4, oth4⟩ := outH_facts s3 c3.live
    generalize hs4 : runBlock outH s3 = s4 at p4 l4 rip4 mem4 df4 rcx4 oth4
    have m4 : CSt e m a s4 (dp m a) F hc false := h.cst_transfer m3 l4 (by rw [df4]; exact c3.df)
      (fun g hg => oth4 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem4
    rw [s8, c3.sDp, c3.r14, h.slot_reg _ (le_refl _)] at rcx4
    have rdx4 : s4.regs.get .rdx = nv a.out := by
      rw [oth4 .rdx (by decide), ← hs3]; exact rdx2
    have fA : subtreeSlotAt a.work (dp m a) + 32 ≤ 2 ^ 64 := by unfold subtreeSlotAt; omega
    have p5 := xp_block (N := N) (m := m) (a := a) 0x1f5 (copy32 .rcx .rdx 3)
      l_outC s4 (by rw [rip4, pc3, pcOf_next])
      (copy_straight s4 l4 .rcx .rdx 3 _ rdx4 (by decide) (by decide) e.link (h.text_core m4.l.core)
        (h.ta32 _ of h.out_w)) (copy_plain _ _ _)
      (by rw [copy_access s4 l4 .rcx .rdx 3 _ _ rcx4 rdx4 (by decide) (by decide)]
          exact h.copy_safe _ _ of fA h.out_w (h.slot_w _ (le_refl _)))
      (fun x hx => by rw [copy_rsp s4 l4 .rcx .rdx 3 x hx, m4.l.core.rsp]; exact h.dsp)
    rw [copy_access s4 l4 .rcx .rdx 3 _ _ rcx4 rdx4 (by decide) (by decide)] at p5
    obtain ⟨l5, rip5, mem5, fl5, oth5⟩ := copy_facts s4 l4 .rcx .rdx 3 _ _ rcx4 rdx4 (by decide) (by decide)
    generalize hs5 : runBlock (copy32 .rcx .rdx 3) s4 = s5 at p5 l5 rip5 mem5 fl5 oth5
    obtain ⟨c5, wz5, r5⟩ := h.out_copy m4.l.core m4.l.wz _ fA l5 (by rw [fl5]; exact m4.l.core.df)
      (regsF s5 s4 oth5) mem5
    have p6 := xp_one (jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x213 2 0x233 _ l_jmpF (t_jmpF e.link)
      (by decide) h.adm.valid s5 (by rw [rip5, rip4, pc3, pcOf_next, pcOf_next]) l5 (h.text_core c5)
      (by rw [c5.rsp]; exact h.dsp)) rfl
    have c6 : Core e m a {s5 with rip := pcAt e.link 0x233} := h.core_transfer c5 l5 c5.df (fun _ _ => rfl) rfl
    have lvf : ∀ p, ¬Within a.out 32 p → s5.mem.read p = u.mem.read p := by
      intro p hp
      rw [mem5, copy4_outside _ _ _ _ of p (by unfold Within at hp; omega), mem4, ← hs3, ← hs2, ← hs1]
    exact ⟨_, (((((p1.append p2).append p3).append p4).append p5).append p6).congr rfl
      (by simp [outH, copy32]) (by simp [jcc, accessOf_jcc, jmp, accessOf_jmp, cpAcc]), svAll c6 rfl, lvf⟩
  · -- out := h
    generalize hs3 : ({s2 with rip := if true = true then pcAt e.link 0x215 else pcAt e.link (0x1e7 + 2)} : Cpu) = s3 at p3
    have m3 : CSt e m a s3 (dp m a) F hc true := h.cst_transfer m2 (by rw [← hs3]; exact l2)
      (by rw [← hs3]; exact m2.l.core.df) (fun _ _ => by rw [← hs3]) (by rw [← hs3])
    have c3 := m3.l.core
    have pc3 : s3.rip = pcAt e.link 0x215 := by rw [← hs3]; rfl
    have rdx3 : s3.regs.get .rdx = nv a.out := by rw [← hs3]; exact rdx2
    have p5 := xp_block (N := N) (m := m) (a := a) 0x215 (copy32 .r15 .rdx 3)
      l_outH s3 pc3
      (copy_straight s3 c3.live .r15 .rdx 3 _ rdx3 (by decide) (by decide) e.link (h.text_core c3)
        (h.ta32 _ of h.out_w)) (copy_plain _ _ _)
      (by rw [copy_access s3 c3.live .r15 .rdx 3 _ _ c3.r15 rdx3 (by decide) (by decide)]
          exact h.copy_safe _ _ of (by omega) h.out_w h.node_w)
      (fun x hx => by rw [copy_rsp s3 c3.live .r15 .rdx 3 x hx, c3.rsp]; exact h.dsp)
    rw [copy_access s3 c3.live .r15 .rdx 3 _ _ c3.r15 rdx3 (by decide) (by decide)] at p5
    obtain ⟨l5, rip5, mem5, fl5, oth5⟩ := copy_facts s3 c3.live .r15 .rdx 3 _ _ c3.r15 rdx3 (by decide) (by decide)
    generalize hs5 : runBlock (copy32 .r15 .rdx 3) s3 = s5 at p5 l5 rip5 mem5 fl5 oth5
    obtain ⟨c5, wz5, r5⟩ := h.out_copy c3 m3.l.wz _ (by omega) l5 (by rw [fl5]; exact c3.df)
      (regsF s5 s3 oth5) mem5
    have lvf : ∀ p, ¬Within a.out 32 p → s5.mem.read p = u.mem.read p := by
      intro p hp
      rw [mem5, copy4_outside _ _ _ _ of p (by unfold Within at hp; omega), ← hs3, ← hs2, ← hs1]
    exact ⟨_, (((p1.append p2).append p3).append p5).congr rfl (by simp [copy32])
      (by simp [jcc, accessOf_jcc, cpAcc]), svAll c5 (by rw [rip5, pc3, pcOf_next]), lvf⟩

theorem zero_lv {u : Cpu} (hu : AtB e m a u) (rip : u.rip = pcAt e.link 0x3a) :
    ∃ g, XP e m a N u g 13 ([⟨false, fs e 8, 8⟩, ⟨false, nv a.ctx + 0x28, 8⟩, ⟨false, fs e 16, 8⟩] ++
      cpAcc a.out (ctxZero m a.ctx + 32 * dp m a)) ∧ Exit e g ∧
      (∀ p, ¬Within a.out 32 p → g.mem.read p = u.mem.read p) := by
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
  have lvf : ∀ p, ¬Within a.out 32 p → s2.mem.read p = u.mem.read p := by
    intro p hp
    rw [mem2, copy4_outside _ _ _ _ of p (by unfold Within at hp; omega), mem1]
  refine ⟨_, ((p1.append p2).append p3).congr rfl (by simp [zeroH, copy32])
    (by simp [jmp, accessOf_jmp, cpAcc]),
    ⟨l2, t2, by show s2.flags.df = false; rw [fl2, df1, hu.df], rfl, sp2, ?_⟩, lvf⟩
  intro p lo hi
  show s2.mem.read p = _
  rw [mem2, copy4_outside _ _ _ _ of p ?_, mem1]
  · exact hu.saved p lo hi
  · by_contra c
    exact h.writable_not_stack (p := p) (Or.inl ⟨by omega, by omega⟩) (h.stack_frame p (by omega) hi)


end Setup

variable {a : Args}

/-- From the two exits at label 90: the post part and `ret`. -/
theorem tail_lv {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) {g₁ g₂ : Cpu} (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length ∧
      F₁.mem = g₁.mem ∧ F₂.mem = g₂.mem := by
  obtain ⟨W₁, ⟨t₁, P₁, acc₁, c₁⟩, l₁, p₁, r₁, mW₁⟩ := h₁.post_x x₁
  obtain ⟨W₂, ⟨t₂, P₂, acc₂, c₂⟩, l₂, p₂, r₂, mW₂⟩ := h₂.post_x x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run st member e₁.link 0x243 retI l_ret W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run st member e₂.link 0x243 retI l_ret W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len], by rw [ret_mem, mW₁], by rw [ret_mem, mW₂]⟩
  refine SameObs.run_app P₁.run P₂.run (SameObs.of_access E (by rw [acc₁, acc₂, sp]) (by rw [c₁, c₂])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

end Ssz.X86_64.ssz_subtree_root
