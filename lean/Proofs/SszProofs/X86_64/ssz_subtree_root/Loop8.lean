import SszProofs.X86_64.ssz_subtree_root.Loop7

/-! The two branches of a closing turn of `ssz_subtree_root`: bit `j` of `m` set (0x17e) and
clear (0x1b6), each to 0x1d7 with `closeStep`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

theorem pend_ne (p : Bool) : (!decide (nv (if p then 1 else 0) = (0 : Val))) = p := by cases p <;> decide

theorem pend_e (p : Bool) : decide (nv (if p then 1 else 0) = (0 : Val)) = !p := by cases p <;> decide

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem slot_reg (j : Nat) (hj : j ≤ dp m a) : (nv j <<< 5) + nv (a.work + 8) = nv (subtreeSlotAt a.work j) := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have d64 := h.depth_le64
  rw [ssz_level_leaf.shl5 j (by omega), ← BitVec.ofNat_add]
  exact congrArg nv (by unfold subtreeSlotAt; omega)

/-- Bit `j` of `m` set, from 0x17e to 0x1d7. -/
theorem bit_set {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x17e) (hj : j < dp m a) (hb : (mm m a).testBit j = true) :
    ∃ tr v n, n ≤ closeTurn - 7 ∧ SPiece e m a N u v tr n ∧
      CSt e m a v j F (closeStep F (mm m a) j p hc).2 (closeStep F (mm m a) j p hc).1 ∧ v.rip = pcAt e.link 0x1d7 := by
  have c := s.l.core
  have d64 := h.depth_le64
  have r := h.room; have := h.big
  have s28 : u.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c.rsp, h.sp_add]; rfl
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x17e c1B l_c1 u pc
    (c1_straight u c.live e.link (h.text_core c)) c1_plain (by
      rw [c1_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x28 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [c1_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, ev1, rsi1, oth1⟩ := c1_facts u c.live
  generalize hs1 : runBlock c1B u = s1 at p1 l1 rip1 mem1 df1 ev1 rsi1 oth1
  have m1 : CSt e m a s1 j F hc p := h.cst_transfer s l1 (by rw [df1]; exact c.df)
    (fun g hg => oth1 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem1
  rw [s28, s.p28, pend_ne] at ev1
  rw [s.l.rbp, c.r14, h.slot_reg j (by omega)] at rsi1
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x18e 2 0x1a6 .ne 0x16 l_jneP (t_jneP e.link)
    (by decide) h.adm.valid s1 (by rw [rip1, pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)
  rw [ev1] at p2
  have hst : closeStep F (mm m a) j p hc = if p then (true, hashPair (F j) hc)
      else (true, hashPair (F j) (EthLib.Serialization.Ssz.zeroSubtree j)) := by
    unfold closeStep; rw [if_pos hb]
  rw [hst]
  cases p
  · -- not pending: the zero root, `pending := 1`
    generalize hs2 : ({s1 with rip := if false = true then pcAt e.link 0x1a6 else pcAt e.link (0x18e + 2)} : Cpu) = s2 at p2
    have m2 : CSt e m a s2 j F hc false := h.cst_transfer m1 (by rw [← hs2]; exact l1) (by rw [← hs2]; exact m1.l.core.df)
      (fun _ _ => by rw [← hs2]) (by rw [← hs2])
    have c2 := m2.l.core
    have pc2 : s2.rip = pcAt e.link 0x190 := by rw [← hs2]; rfl
    have t28 : s2.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c2.rsp, h.sp_add]; rfl
    have cf := h.ctxFits
    obtain ⟨tr3, p3⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x190 zjB l_zj s2 pc2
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
    obtain ⟨l3, rip3, mem3, df3, rdx3, oth3⟩ := zj_facts s2 c2.live
    generalize hs3 : runBlock zjB s2 = s3 at p3 l3 rip3 mem3 df3 rdx3 oth3
    have regs3 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
        s3.regs.get g = s2.regs.get g := fun g hg =>
      oth3 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
    rw [t28] at mem3
    have m3 : CSt e m a s3 j F hc true :=
      ⟨h.lst_fs m2.l 0x28 (by simp) 1 l3 (by rw [df3]; exact c2.df) regs3 mem3, by rw [mem3, load_store]; rfl⟩
    rw [m2.l.rbp, c2.rbx, h.ctx_zero_core c2, h.zero_addr j (by omega)] at rdx3
    have p4 := jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1a4 2 0x1a9 _ l_jmpP (t_jmpP e.link) (by decide)
      h.adm.valid s3 (by rw [rip3, pc2, pcOf_next]) l3 (h.text_core m3.l.core) (by rw [m3.l.core.rsp]; exact h.dsp)
    obtain ⟨tr5, f, k5, hk5, p5, cf5, ripf⟩ := h.argcall (u := {s3 with rip := pcAt e.link 0x1a9})
      (h.cst_transfer m3 l3 m3.l.core.df (fun _ _ => rfl) rfl) rfl _ _ (h.slot_node j (by omega)) (h.zero_node j (by omega))
      (by show s3.regs.get .rsi = _; rw [oth3 .rsi (by decide), ← hs2]; exact rsi1) rdx3
    have e1 : rootAt s3.mem.read (subtreeSlotAt a.work j) = F j := m3.l.fr j (by omega)
    have e2 : rootAt s3.mem.read (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j :=
      h.zero_root m3.l.core.keep j (by omega)
    change CSt e m a f j F (hashPair (rootAt s3.mem.read _) (rootAt s3.mem.read _)) true at cf5
    rw [e1, e2] at cf5
    exact ⟨_, f, _, by simp only [zjB, c1B, List.length_cons, List.length_nil]; show _ ≤ 21 + hpSteps - 7; omega,
      (((p1.append p2).append p3).append p4).append p5, cf5, ripf⟩
  · -- pending: `rdx := h`
    generalize hs2 : ({s1 with rip := if true = true then pcAt e.link 0x1a6 else pcAt e.link (0x18e + 2)} : Cpu) = s2 at p2
    have m2 : CSt e m a s2 j F hc true := h.cst_transfer m1 (by rw [← hs2]; exact l1) (by rw [← hs2]; exact m1.l.core.df)
      (fun _ _ => by rw [← hs2]) (by rw [← hs2])
    have c2 := m2.l.core
    have pc2 : s2.rip = pcAt e.link 0x1a6 := by rw [← hs2]; rfl
    have p3 := h.one_frame 0x1a6 (movR .rdx .r15) l_hP s2 c2 pc2 rfl rfl (by rw [movR, accessOf_movReg]; simp)
    rw [movR, movReg_step s2 c2.live] at p3
    have m3 : CSt e m a {s2 with regs := s2.regs.set .rdx (s2.regs.get .r15), rip := s2.rip + BitVec.ofNat 64 3} j F hc true :=
      h.cst_transfer m2 c2.live c2.df (fun g hg => by
        have : g ≠ .rdx := by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
        simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]) rfl
    obtain ⟨tr5, f, k5, hk5, p5, cf5, ripf⟩ := h.argcall m3 (by show s2.rip + _ = _; rw [pc2, pcOf_next]) _ _
      (h.slot_node j (by omega)) h.h_node
      (by show (s2.regs.set .rdx _).get .rsi = _; simp only [Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ GPR.rsi by decide)]
          rw [← hs2]; exact rsi1)
      (by show (s2.regs.set .rdx _).get .rdx = _; simp only [Regs.get_set_same]; exact c2.r15)
    change CSt e m a f j F (hashPair (rootAt s2.mem.read _) (rootAt s2.mem.read _)) true at cf5
    rw [m2.l.fr j (by omega), m2.l.hv] at cf5
    exact ⟨_, f, _, by simp only [c1B, List.length_cons, List.length_nil]; show _ ≤ 21 + hpSteps - 7; omega,
      ((p1.append p2).append p3).append p5, cf5, ripf⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
