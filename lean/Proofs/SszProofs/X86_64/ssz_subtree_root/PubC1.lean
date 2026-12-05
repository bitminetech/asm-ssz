import SszProofs.X86_64.ssz_subtree_root.PubL3

/-! Exact access lists (`XP`) of the local parts of the closing loop of `ssz_subtree_root`:
`close_start_x`, `test41_x`, `bit41_x`, `close_inc_x`, and `cst_hash` (the closing state after a
hash call). Copies of the one-run parts with `XP` pieces. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem close_start_x {u : Cpu} {k : Nat} {F : Frontier} {hc : ByteArray} (s : LSt e m a u k F hc)
    (pc : u.rip = pcAt e.link 0x15e) :
    ∃ v, XP e m a N u v 2 [⟨true, fs e 0x28, 8⟩] ∧ CSt e m a v 0 F hc false ∧ v.rip = pcAt e.link 0x169 ∧
      (∀ p, ¬stack e p → v.mem.read p = u.mem.read p) := by
  have c := s.core
  have s28 : u.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_one (h.one_frame 0x15e _ l_pend1 u c pc rfl rfl (by
    rw [stI, accessOf_stImm]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x28, by omega, rfl⟩)) rfl
  rw [stI, accessOf_stImm, stImm_step u c.live, s28] at p1
  generalize hs1 : ({u with mem := u.mem.writeSize .q (fs e 0x28) 0, rip := u.rip + BitVec.ofNat 64 9} : Cpu) = s1 at p1
  have l1 : LSt e m a s1 k F hc := h.lst_fs s 0x28 (by simp) 0 (by rw [← hs1]; exact c.live)
    (by rw [← hs1]; exact c.df) (fun _ _ => by rw [← hs1]) (by rw [← hs1])
  have q1 : s1.mem.readSize .q (fs e 0x28) = 0 := by
    rw [← hs1]; show (u.mem.writeSize .q _ _).readSize .q _ = _; rw [load_store]
  have c1 := l1.core
  have p2 := xp_one (h.one_frame 0x167 (xorD .rbp) l_pend2 s1 c1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next])
    rfl rfl (by rw [accessOf_xorD]; simp)) rfl
  rw [accessOf_xorD, xorD, ssz_get_generalized_index.zeroD_step s1 c1.live] at p2
  refine ⟨_, (p1.append p2).congr rfl rfl (by simp), ⟨⟨h.core_transfer c1 c1.live (by exact (df_logic _ _ _ _).trans c1.df)
    (fun g hg => by
      have : g ≠ .rbp := by rcases hg with q | q | q | q | q | q <;> subst q <;> decide
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]) rfl, by simp, l1.fr, l1.hv, l1.wz⟩, q1⟩, ?_, ?_⟩
  · show s1.rip + _ = _
    rw [← hs1]; show u.rip + _ + _ = _; rw [pc, pcOf_next, pcOf_next]
  · intro p ns
    show s1.mem.read p = _
    rw [← hs1]; exact h.store_fs_off _ 0x28 (by omega) _ p ns

theorem test41_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x169) (hj : j ≤ dp m a) :
    ∃ v, XP e m a N u v 2 [⟨false, fs e 8, 8⟩] ∧ CSt e m a v j F hc p ∧
      v.rip = (if j < dp m a then pcAt e.link 0x170 else pcAt e.link 0x1dc) ∧ v.mem = u.mem := by
  have c := s.l.core
  have d64 := h.depth_le64
  have s8 : u.regs.get .rsp + 8 = fs e 8 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_one (h.one_frame 0x169 _ l_cmp41 u c pc rfl rfl (by
    rw [binM, accessOf_cmpRM]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 8, by omega, rfl⟩)) rfl
  have a1 : accessOf (binM .cmp .rbp .rsp 8 5) u = [⟨false, fs e 8, 8⟩] := by
    rw [binM, accessOf_cmpRM, s8]
  rw [a1, binM, cmpRM_step' u c.live] at p1
  generalize hs1 : ({u with rip := u.rip + BitVec.ofNat 64 5, flags := Flags.sub .q (u.regs.get .rbp) (u.mem.readSize .q (u.regs.get .rsp + 8)) u.flags} : Cpu) = s1 at p1
  have l1 : s1.ms = none := by rw [← hs1]; exact c.live
  have s1s : CSt e m a s1 j F hc p := h.cst_transfer s (by rw [← hs1]; exact c.live)
    (by rw [← hs1]; show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact c.df) (fun g _ => by rw [← hs1])
    (by rw [← hs1])
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x16e 2 0x1dc .ae 0x6c l_jae41 (t_jae41 e.link)
    (by decide) h.adm.valid s1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]) l1 (h.text_core s1s.l.core)
    (by rw [s1s.l.core.rsp]; exact h.dsp)
  have ev : Cc.ae.eval s1.flags = decide (dp m a ≤ j) := by
    rw [← hs1]; show Cc.ae.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.ae_sub, s.l.rbp, c.rsp, h.sp_add, show (8 : Val).toNat = 8 from rfl, c.sDp,
      toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  have q2 := xp_one p2 rfl
  rw [ev] at q2
  generalize hd : decide (dp m a ≤ j) = d at q2
  refine ⟨_, (p1.append q2).congr rfl rfl (by simp [jcc, accessOf_jcc]),
    h.cst_transfer s1s l1 s1s.l.core.df (fun _ _ => rfl) rfl, ?_, by show s1.mem = u.mem; rw [← hs1]⟩
  cases d
  · have q : j < dp m a := by have := of_decide_eq_false hd; omega
    rw [if_pos q]
    show (if (false = true) then pcAt e.link 0x1dc else pcAt e.link (0x16e + 2)) = pcAt e.link 0x170
    rw [if_neg Bool.false_ne_true]
  · have q : ¬j < dp m a := by have := of_decide_eq_true hd; omega
    rw [if_neg q]
    show (if (true = true) then pcAt e.link 0x1dc else pcAt e.link (0x16e + 2)) = pcAt e.link 0x1dc
    rw [if_pos rfl]

theorem bit41_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x170) (hj : j < dp m a) :
    ∃ v, XP e m a N u v 5 [⟨false, fs e 0x18, 8⟩] ∧ CSt e m a v j F hc p ∧
      v.rip = (if (mm m a).testBit j then pcAt e.link 0x17e else pcAt e.link 0x1b6) ∧ v.mem = u.mem := by
  have c := s.l.core
  have d64 := h.depth_le64
  have text := h.text_core c
  have mlt : mm m a < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : cnt m a = (levelAt m a.level).count := rfl
    have : mm m a ≤ cnt m a - lo0 m a := by unfold mm subtreeLeaves; split <;> omega
    omega
  have s18 : u.regs.get .rsp + 0x18 = fs e 0x18 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := xp_block (N := N) (m := m) (a := a) 0x170 c41B l_c41 u pc
    (c41_straight u c.live e.link text) c41_plain (by
      rw [c41_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x18 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [c41_rsp u c.live x hx, c.rsp]; exact h.dsp)
  rw [c41_access u c.live, s18] at p1
  obtain ⟨l1, rip1, mem1, df1, ev1, oth1⟩ := c41_facts u c.live
  generalize hs1 : runBlock c41B u = s1 at p1 l1 rip1 mem1 df1 ev1 oth1
  have regs1 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s1.regs.get g = u.regs.get g := by
    intro g hg
    apply oth1 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have m1 : CSt e m a s1 j F hc p := h.cst_transfer s l1 (by rw [df1]; exact c.df) regs1 mem1
  rw [s18, c.sM, s.l.rbp, shr_bit_d (mm m a) j mlt (by omega)] at ev1
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x17c 2 0x1b6 .e 0x38 l_je41 (t_je41 e.link)
    (by decide) h.adm.valid s1 (by rw [rip1, pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)
  have q2 := xp_one p2 rfl
  rw [ev1] at q2
  refine ⟨_, (p1.append q2).congr rfl rfl (by simp [jcc, accessOf_jcc]),
    h.cst_transfer m1 l1 m1.l.core.df (fun _ _ => rfl) rfl, ?_, by show s1.mem = u.mem; exact mem1⟩
  show (if (!(mm m a).testBit j) = true then pcAt e.link 0x1b6 else pcAt e.link (0x17c + 2)) = _
  cases (mm m a).testBit j <;> rfl

theorem close_inc_x {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x1d7) :
    ∃ v, XP e m a N u v 2 [] ∧ CSt e m a v (j + 1) F hc p ∧ v.rip = pcAt e.link 0x169 ∧ v.mem = u.mem := by
  have c := s.l.core
  have p3 := xp_one (h.one_frame 0x1d7 (incR .rbp) l_inc41 u c pc rfl rfl (by rw [incR, accessOf_incR]; simp)) rfl
  rw [incR, accessOf_incR, ssz_get_generalized_index.inc_step u c.live] at p3
  generalize hs3 : ({u with regs := u.regs.set .rbp (u.regs.get .rbp + 1#64), rip := u.rip + BitVec.ofNat 64 3, flags := Flags.inc .q (u.regs.get .rbp) u.flags} : Cpu) = s3 at p3
  have l3 : CSt e m a s3 (j + 1) F hc p := by
    refine ⟨⟨h.core_transfer c (by rw [← hs3]; exact c.live)
      (by rw [← hs3]; show (Flags.inc _ _ _).df = false; rw [df_inc]; exact c.df) (fun g hg => ?_) (by rw [← hs3]),
      ?_, by rw [← hs3]; exact s.l.fr, by rw [← hs3]; exact s.l.hv, by rw [← hs3]; exact s.l.wz⟩,
      by rw [← hs3]; exact s.p28⟩
    · have : g ≠ .rbp := by rcases hg with q | q | q | q | q | q <;> subst q <;> decide
      rw [← hs3]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
    · rw [← hs3]; simp only [Regs.get_set_same]; rw [s.l.rbp, ← BitVec.ofNat_add]
  have p4 := xp_one (jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1da 2 0x169 _ l_jmp41 (t_jmp41 e.link)
    (by decide) h.adm.valid s3 (by rw [← hs3]; show u.rip + _ = _; rw [pc, pcOf_next])
    l3.l.core.live (h.text_core l3.l.core) (by rw [l3.l.core.rsp]; exact h.dsp)) rfl
  exact ⟨_, (p3.append p4).congr rfl rfl (by simp [jmp, accessOf_jmp]),
    h.cst_transfer l3 l3.l.core.live l3.l.core.df (fun _ _ => rfl) rfl, rfl,
    by show s3.mem = u.mem; rw [← hs3]⟩

/-- The closing state after a hash call. -/
theorem cst_hash {u f : Cpu} {jc j l r : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (hp : HashPost e m a jc l r u f) :
    CSt e m a f j F (hashPair (rootAt u.mem.read l) (rootAt u.mem.read r)) p := by
  obtain ⟨cf, ripf, gf, hf, keepf, slotf⟩ := hp
  exact ⟨⟨cf, by rw [gf .rbp (by simp [calleeSaved])]; exact s.l.rbp,
    h.fr_keep s.l.fr keepf, hf, h.wz_keep s.l.wz keepf⟩, by rw [slotf 0x28 (by omega)]; exact s.p28⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
