import SszProofs.X86_64.ssz_subtree_root.PubC1

/-! Exact access lists (`XP`) of the two branches of a closing turn of `ssz_subtree_root`
around their hash calls: bit set (`setF_x`, `setT_x` up to the call at 0x1af, `set_post_x`
after it) and bit clear (`cmpQ_x`, `clearF_x`, `clearT_x` up to the call at 0x1d2). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- Bit set, not pending: from 0x17e to the hash call at 0x1af (12 instructions). -/
theorem setF_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} (s : CSt e m a u j F hc false)
    (pc : u.rip = pcAt e.link 0x17e) (hj : j < dp m a) :
    ∃ v, XP e m a N u v 12 [⟨false, fs e 0x28, 8⟩, ⟨false, nv a.ctx + 0x28, 8⟩, ⟨true, fs e 0x28, 8⟩] ∧
      CSt e m a v j F hc true ∧ v.rip = pcAt e.link 0x1af ∧ v.regs.get .rdi = nv a.ctx ∧
      v.regs.get .rsi = nv (subtreeSlotAt a.work j) ∧ v.regs.get .rdx = nv (ctxZero m a.ctx + 32 * j) ∧
      v.regs.get .rcx = nv (hN m a) ∧ (∀ p, ¬stack e p → v.mem.read p = u.mem.read p) := by
  have c := s.l.core
  have d64 := h.depth_le64
  have r := h.room; have := h.big
  have s28 : u.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_block (N := N) (m := m) (a := a) 0x17e c1B l_c1 u pc
    (c1_straight u c.live e.link (h.text_core c)) c1_plain (by
      rw [c1_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x28 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [c1_rsp u c.live x hx, c.rsp]; exact h.dsp)
  rw [c1_access u c.live, s28] at p1
  obtain ⟨l1, rip1, mem1, df1, ev1, rsi1, oth1⟩ := c1_facts u c.live
  generalize hs1 : runBlock c1B u = s1 at p1 l1 rip1 mem1 df1 ev1 rsi1 oth1
  have m1 : CSt e m a s1 j F hc false := h.cst_transfer s l1 (by rw [df1]; exact c.df)
    (fun g hg => oth1 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem1
  rw [s28, s.p28, pend_ne] at ev1
  rw [s.l.rbp, c.r14, h.slot_reg j (by omega)] at rsi1
  have p2 := xp_one (jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x18e 2 0x1a6 .ne 0x16 l_jneP
    (t_jneP e.link) (by decide) h.adm.valid s1 (by rw [rip1, pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)) rfl
  rw [ev1] at p2
  generalize hs2 : ({s1 with rip := if false = true then pcAt e.link 0x1a6 else pcAt e.link (0x18e + 2)} : Cpu) = s2 at p2
  have m2 : CSt e m a s2 j F hc false := h.cst_transfer m1 (by rw [← hs2]; exact l1) (by rw [← hs2]; exact m1.l.core.df)
    (fun _ _ => by rw [← hs2]) (by rw [← hs2])
  have c2 := m2.l.core
  have pc2 : s2.rip = pcAt e.link 0x190 := by rw [← hs2]; rfl
  have t28 : s2.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c2.rsp, h.sp_add]; rfl
  have cf := h.ctxFits
  have p3 := xp_block (N := N) (m := m) (a := a) 0x190 zjB l_zj s2 pc2
    (zj_straight s2 c2.live e.link (h.text_core c2) (by rw [t28]; exact h.textApart_stack _ (by omega) (by omega)))
    zj_plain (by
      rw [zj_access s2 c2.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl
      · right; right; show readable m a _ ∨ writable m a _; left
        have hj' : jj < 8 := hjj
        rw [c2.rbx, nv_add, nv_add, show (0x28 : Val).toNat = 40 from rfl, toNat_ofNat_lt (show jj < 2 ^ 64 by omega),
          show a.ctx + 40 + jj = a.ctx + (40 + jj) by omega]
        exact h.within_ctx _ (by omega)
      · left; exact h.fs_acc s2 c2 true 0x28 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [zj_rsp s2 c2.live x hx, c2.rsp]; exact h.dsp)
  rw [zj_access s2 c2.live, c2.rbx, t28] at p3
  obtain ⟨l3, rip3, mem3, df3, rdx3, oth3⟩ := zj_facts s2 c2.live
  generalize hs3 : runBlock zjB s2 = s3 at p3 l3 rip3 mem3 df3 rdx3 oth3
  have regs3 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s3.regs.get g = s2.regs.get g := fun g hg =>
    oth3 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
  rw [t28] at mem3
  have m3 : CSt e m a s3 j F hc true :=
    ⟨h.lst_fs m2.l 0x28 (by simp) 1 l3 (by rw [df3]; exact c2.df) regs3 mem3, by rw [mem3, load_store]; rfl⟩
  rw [m2.l.rbp, c2.rbx, h.ctx_zero_core c2, h.zero_addr j (by omega)] at rdx3
  have p4 := xp_one (jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1a4 2 0x1a9 _ l_jmpP (t_jmpP e.link)
    (by decide) h.adm.valid s3 (by rw [rip3, pc2, pcOf_next]) l3 (h.text_core m3.l.core)
    (by rw [m3.l.core.rsp]; exact h.dsp)) rfl
  have m4 : CSt e m a {s3 with rip := pcAt e.link 0x1a9} j F hc true :=
    h.cst_transfer m3 l3 m3.l.core.df (fun _ _ => rfl) rfl
  have c4 := m4.l.core
  have p5 := xp_block (N := N) (m := m) (a := a) 0x1a9 _ l_argP {s3 with rip := pcAt e.link 0x1a9} rfl
    (argP_straight _ c4.live e.link (h.text_core c4)) argP_plain (by rw [argP_access _ c4.live]; exact safeAcc_nil _ _)
    (fun x hx => by rw [argP_rsp _ c4.live x hx, c4.rsp]; exact h.dsp)
  rw [argP_access _ c4.live] at p5
  obtain ⟨l5, rip5, mem5, fl5, rdi5, rcx5, oth5⟩ := argP_facts {s3 with rip := pcAt e.link 0x1a9} c4.live
  generalize hs5 : runBlock [movR .rdi .rbx, movR .rcx .r15] {s3 with rip := pcAt e.link 0x1a9} = s5
    at p5 l5 rip5 mem5 fl5 rdi5 rcx5 oth5
  have m5 : CSt e m a s5 j F hc true := h.cst_transfer m4 l5 (by rw [fl5]; exact c4.df)
    (fun g hg => oth5 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem5
  refine ⟨s5, ((((p1.append p2).append p3).append p4).append p5).congr rfl rfl
    (by simp [jcc, accessOf_jcc, jmp, accessOf_jmp]), m5,
    by rw [rip5]; show pcAt e.link 0x1a9 + _ = _; rw [pcOf_next], by rw [rdi5]; exact c4.rbx, ?_, ?_,
    by rw [rcx5]; exact c4.r15, ?_⟩
  · rw [oth5 .rsi (by decide) (by decide)]
    show s3.regs.get .rsi = _
    rw [oth3 .rsi (by decide), ← hs2]; exact rsi1
  · rw [oth5 .rdx (by decide) (by decide)]; exact rdx3
  · intro p ns
    rw [mem5]; show s3.mem.read p = _
    rw [mem3, h.store_fs_off _ 0x28 (by omega) _ p ns, ← hs2]
    show s1.mem.read p = _
    rw [mem1]

/-- Bit set, pending: from 0x17e to the hash call at 0x1af (8 instructions). -/
theorem setT_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} (s : CSt e m a u j F hc true)
    (pc : u.rip = pcAt e.link 0x17e) (hj : j < dp m a) :
    ∃ v, XP e m a N u v 8 [⟨false, fs e 0x28, 8⟩] ∧
      CSt e m a v j F hc true ∧ v.rip = pcAt e.link 0x1af ∧ v.regs.get .rdi = nv a.ctx ∧
      v.regs.get .rsi = nv (subtreeSlotAt a.work j) ∧ v.regs.get .rdx = nv (hN m a) ∧
      v.regs.get .rcx = nv (hN m a) ∧ v.mem = u.mem := by
  have c := s.l.core
  have d64 := h.depth_le64
  have s28 : u.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_block (N := N) (m := m) (a := a) 0x17e c1B l_c1 u pc
    (c1_straight u c.live e.link (h.text_core c)) c1_plain (by
      rw [c1_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x28 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [c1_rsp u c.live x hx, c.rsp]; exact h.dsp)
  rw [c1_access u c.live, s28] at p1
  obtain ⟨l1, rip1, mem1, df1, ev1, rsi1, oth1⟩ := c1_facts u c.live
  generalize hs1 : runBlock c1B u = s1 at p1 l1 rip1 mem1 df1 ev1 rsi1 oth1
  have m1 : CSt e m a s1 j F hc true := h.cst_transfer s l1 (by rw [df1]; exact c.df)
    (fun g hg => oth1 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem1
  rw [s28, s.p28, pend_ne] at ev1
  rw [s.l.rbp, c.r14, h.slot_reg j (by omega)] at rsi1
  have p2 := xp_one (jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x18e 2 0x1a6 .ne 0x16 l_jneP
    (t_jneP e.link) (by decide) h.adm.valid s1 (by rw [rip1, pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)) rfl
  rw [ev1] at p2
  generalize hs2 : ({s1 with rip := if true = true then pcAt e.link 0x1a6 else pcAt e.link (0x18e + 2)} : Cpu) = s2 at p2
  have m2 : CSt e m a s2 j F hc true := h.cst_transfer m1 (by rw [← hs2]; exact l1) (by rw [← hs2]; exact m1.l.core.df)
    (fun _ _ => by rw [← hs2]) (by rw [← hs2])
  have c2 := m2.l.core
  have pc2 : s2.rip = pcAt e.link 0x1a6 := by rw [← hs2]; rfl
  have p3 := xp_one (h.one_frame 0x1a6 (movR .rdx .r15) l_hP s2 c2 pc2 rfl rfl
    (by rw [movR, accessOf_movReg]; simp)) rfl
  rw [movR, accessOf_movReg, movReg_step s2 c2.live] at p3
  generalize hs3 : ({s2 with regs := s2.regs.set .rdx (s2.regs.get .r15), rip := s2.rip + BitVec.ofNat 64 3} : Cpu) = s3
    at p3
  have m3 : CSt e m a s3 j F hc true :=
    h.cst_transfer m2 (by rw [← hs3]; exact c2.live) (by rw [← hs3]; exact c2.df) (fun g hg => by
      have : g ≠ .rdx := by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
      rw [← hs3]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]) (by rw [← hs3])
  have c3 := m3.l.core
  have p5 := xp_block (N := N) (m := m) (a := a) 0x1a9 _ l_argP s3 (by rw [← hs3]; show s2.rip + _ = _; rw [pc2, pcOf_next])
    (argP_straight _ c3.live e.link (h.text_core c3)) argP_plain (by rw [argP_access _ c3.live]; exact safeAcc_nil _ _)
    (fun x hx => by rw [argP_rsp _ c3.live x hx, c3.rsp]; exact h.dsp)
  rw [argP_access _ c3.live] at p5
  obtain ⟨l5, rip5, mem5, fl5, rdi5, rcx5, oth5⟩ := argP_facts s3 c3.live
  generalize hs5 : runBlock [movR .rdi .rbx, movR .rcx .r15] s3 = s5 at p5 l5 rip5 mem5 fl5 rdi5 rcx5 oth5
  have m5 : CSt e m a s5 j F hc true := h.cst_transfer m3 l5 (by rw [fl5]; exact c3.df)
    (fun g hg => oth5 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem5
  refine ⟨s5, (((p1.append p2).append p3).append p5).congr rfl rfl
    (by simp [jcc, accessOf_jcc]), m5, ?_, by rw [rdi5]; exact c3.rbx, ?_, ?_, by rw [rcx5]; exact c3.r15, ?_⟩
  · rw [rip5, ← hs3]; show s2.rip + _ + _ = _; rw [pc2, pcOf_next, pcOf_next]
  · rw [oth5 .rsi (by decide) (by decide), ← hs3]
    show (s2.regs.set .rdx _).get .rsi = _
    simp only [Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ GPR.rsi by decide)]
    rw [← hs2]; exact rsi1
  · rw [oth5 .rdx (by decide) (by decide), ← hs3]
    show (s2.regs.set .rdx _).get .rdx = _
    simp only [Regs.get_set_same]; exact c2.r15
  · rw [mem5, ← hs3]; show s2.mem = _; rw [← hs2]; exact mem1

/-- After the hash call at 0x1af: `jmp` to 0x1d7, `rbp += 1`, `jmp` to label 41. -/
theorem set_post_x {f : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a f j F hc p)
    (ripf : f.rip = pcAt e.link 0x1b4) :
    ∃ v, XP e m a N f v 3 [] ∧ CSt e m a v (j + 1) F hc p ∧ v.rip = pcAt e.link 0x169 ∧ v.mem = f.mem := by
  have c := s.l.core
  have p3 := xp_one (jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1b4 2 0x1d7 _ l_jmpP2 (t_jmpP2 e.link)
    (by decide) h.adm.valid f ripf c.live (h.text_core c) (by rw [c.rsp]; exact h.dsp)) rfl
  obtain ⟨v, P, cv, rv, mv⟩ := h.close_inc_x
    (h.cst_transfer s c.live c.df (fun _ _ => rfl) rfl : CSt e m a {f with rip := pcAt e.link 0x1d7} j F hc p) rfl
  exact ⟨v, (p3.append P).congr rfl rfl (by simp [jmp, accessOf_jmp]), cv, rv, mv⟩

/-- Bit clear: `cmpq $0, 0x28(%rsp); je` (2 instructions): to 0x1be when pending, else 0x1d7. -/
theorem cmpQ_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x1b6) :
    ∃ v, XP e m a N u v 2 [⟨false, fs e 0x28, 8⟩] ∧ CSt e m a v j F hc p ∧
      v.rip = (if p then pcAt e.link 0x1be else pcAt e.link 0x1d7) ∧ v.mem = u.mem := by
  have c := s.l.core
  have s28 : u.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_one (h.one_frame 0x1b6 _ l_cmpQ u c pc rfl rfl (by
    rw [cmpMI, accessOf_cmpMI]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x28, by omega, rfl⟩)) rfl
  have a1 : accessOf (cmpMI .rsp 0x28 0 6) u = [⟨false, fs e 0x28, 8⟩] := by rw [cmpMI, accessOf_cmpMI, s28]
  rw [a1, cmpMI, ssz_get_generalized_index.cmpMI_step u c.live] at p1
  generalize hs1 : ({u with rip := u.rip + BitVec.ofNat 64 6, flags := Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x28)) 0 u.flags} : Cpu) = s1 at p1
  have l1 : s1.ms = none := by rw [← hs1]; exact c.live
  have m1 : CSt e m a s1 j F hc p := h.cst_transfer s l1
    (by rw [← hs1]; show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact c.df) (fun g _ => by rw [← hs1])
    (by rw [← hs1])
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1bc 2 0x1d7 .e 0x19 l_jeQ (t_jeQ e.link)
    (by decide) h.adm.valid s1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)
  have ev : Cc.e.eval s1.flags = !p := by
    rw [← hs1]; show Cc.e.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.e_sub, s28, s.p28, pend_e]
  have q2 := xp_one p2 rfl
  rw [ev] at q2
  refine ⟨_, (p1.append q2).congr rfl rfl (by simp [jcc, accessOf_jcc]),
    h.cst_transfer m1 l1 m1.l.core.df (fun _ _ => rfl) rfl, ?_, by show s1.mem = u.mem; rw [← hs1]⟩
  cases p <;> rfl

/-- Bit clear, not pending: to label 41 (4 instructions). -/
theorem clearF_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} (s : CSt e m a u j F hc false)
    (pc : u.rip = pcAt e.link 0x1b6) :
    ∃ v, XP e m a N u v 4 [⟨false, fs e 0x28, 8⟩] ∧ CSt e m a v (j + 1) F hc false ∧
      v.rip = pcAt e.link 0x169 ∧ v.mem = u.mem := by
  obtain ⟨s2, P, m2, r2, mem2⟩ := h.cmpQ_x s pc
  rw [if_neg (by decide)] at r2
  obtain ⟨v, Q, cv, rv, mv⟩ := h.close_inc_x m2 r2
  exact ⟨v, (P.append Q).congr rfl rfl (by simp), cv, rv, by rw [mv, mem2]⟩

/-- Bit clear, pending: to the hash call at 0x1d2 (8 instructions). -/
theorem clearT_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} (s : CSt e m a u j F hc true)
    (pc : u.rip = pcAt e.link 0x1b6) (hj : j < dp m a) :
    ∃ v, XP e m a N u v 8 [⟨false, fs e 0x28, 8⟩, ⟨false, nv a.ctx + 0x28, 8⟩] ∧ CSt e m a v j F hc true ∧
      v.rip = pcAt e.link 0x1d2 ∧ v.regs.get .rdi = nv a.ctx ∧ v.regs.get .rsi = nv (hN m a) ∧
      v.regs.get .rdx = nv (ctxZero m a.ctx + 32 * j) ∧ v.regs.get .rcx = nv (hN m a) ∧ v.mem = u.mem := by
  have d64 := h.depth_le64
  have cf := h.ctxFits
  obtain ⟨s2, P, m2, r2, mem2⟩ := h.cmpQ_x s pc
  rw [if_pos rfl] at r2
  have c2 := m2.l.core
  have p3 := xp_block (N := N) (m := m) (a := a) 0x1be c2B l_c2 s2 r2
    (c2_straight s2 c2.live e.link (h.text_core c2)) c2_plain (by
      rw [c2_access s2 c2.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right; show readable m a _ ∨ writable m a _; left
      have hj' : jj < 8 := hjj
      rw [c2.rbx, nv_add, nv_add, show (0x28 : Val).toNat = 40 from rfl, toNat_ofNat_lt (show jj < 2 ^ 64 by omega),
        show a.ctx + 40 + jj = a.ctx + (40 + jj) by omega]
      exact h.within_ctx _ (by omega))
    (fun x hx => by rw [c2_rsp s2 c2.live x hx, c2.rsp]; exact h.dsp)
  rw [c2_access s2 c2.live, c2.rbx] at p3
  obtain ⟨l3, rip3, mem3, df3, rdi3, rsi3, rdx3, rcx3, oth3⟩ := c2_facts s2 c2.live
  generalize hs3 : runBlock c2B s2 = s3 at p3 l3 rip3 mem3 df3 rdi3 rsi3 rdx3 rcx3 oth3
  have m3 : CSt e m a s3 j F hc true := h.cst_transfer m2 l3 (by rw [df3]; exact c2.df)
    (fun g hg => oth3 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
      (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem3
  rw [m2.l.rbp, c2.rbx, h.ctx_zero_core c2, h.zero_addr j (by omega)] at rdx3
  exact ⟨s3, (P.append p3).congr rfl rfl (by simp), m3, by rw [rip3, r2, pcOf_next], by rw [rdi3, c2.rbx],
    by rw [rsi3, c2.r15], rdx3, by rw [rcx3, c2.r15], by rw [mem3, mem2]⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
