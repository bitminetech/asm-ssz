import SszProofs.X86_64.ssz_deserialize.Tail4

/-! The tail, part 4: the trailing bytes check (`end_stage`, 0x161), the fixed size tail
(`fix_tail`, 0x112) and the variable size tail (`var_tail`, 0x13f). -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr jcc8 jcc32 jmp8 cmpRI testRR movImmD subRR
  l_end_r l_fixE_r l_fixT_r l_varE_r l_varT_r l_zero_r size_r curN read_of_holds MVerdict)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same movE)

/-- `cmp 0x18(%rbx), %rcx` of the trailing bytes check. -/
def endCmp : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rbx, disp := 0x18}), 4⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {wr : Nat} {X : Address → Prop}

theorem ps_flag {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (j' : Nat) (F : Flags) (hF : F.df = false) :
    PS e m a wr X j' {w with rip := pcOf dsr e.link j', flags := F} :=
  ⟨hu.live, hF, rfl, hu.rsp, hu.rbx, hu.r12, hu.r14, hu.r15, hu.mm, hu.fin, hu.r13, hu.rbp⟩

theorem ps_err {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (code : Nat) (hax : w.regs.get .rax = nv code) :
    ErrSt dsr e m a wr X j code w := ⟨hu.live, hu.df, hu.rip, hu.rsp, hax, hu.mm⟩

theorem safe_root (k : Nat) (hk : k + 8 ≤ 72) (w : Cpu) (hr : w.regs.get .r12 = nv (rootAddr m a)) :
    SafeAcc e (Allowed e m a) [⟨false, w.regs.get .r12 + BitVec.ofNat 64 k, 8⟩] := by
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  intro acc hacc j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
  subst hacc
  simp only at hj ⊢
  rw [hr]
  simp only [ofNat_add_lit, nv_nv]
  right; right
  simp only [Allowed, Bool.false_eq_true, if_false]
  exact Or.inl (h.desc_r _ (by omega) (by omega))

/-- A compare of `rcx` with an immediate and a short jump, over the post-call state. -/
theorem ps_cmpj {j j2 j3 : Nat} {w : Cpu} (hu : PS e m a wr X j w) (k : Nat) (hk : k < 2 ^ 64) (K : Nat)
    (hK : K < 2 ^ 64) (hrcx : w.regs.get .rcx = nv K) (c : Cc) (d : Val) (T : Nat) (hT : T < dsr.bytes.size)
    (hj2 : j + 4 = j2) (hj3 : j2 + 2 = j3) (l1 : listed dsr j [cmpRI .rcx (nv k)] = true)
    (l2 : listed dsr j2 [jcc8 c d] = true)
    (tgt : BitVec.ofNat 64 (dsr.offset + j2) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (dsr.offset + T))
    (cond : Bool) (hcond : c.eval (Flags.sub .q (nv K) (nv k) w.flags) = cond) :
    ∃ tr w1, SPiece e m a w w1 tr 2 ∧ w1.regs = w.regs ∧ w1.mem = w.mem ∧ (cond = true → PS e m a wr X T w1) ∧
      (cond = false → PS e m a wr X j3 w1) ∧ tr.map Prod.snd = [cmpRI .rcx (nv k), jcc8 c d] := by
  have hF : (Flags.sub .q (w.regs.get .rcx) (nv k) w.flags).df = false := by
    rw [Ssz.X86_64.df_sub]; exact hu.df
  obtain ⟨tr, p, obs⟩ := cmp_jcc (m := m) (a := a) (by simp [routines]) h.adm.valid j j2 j3 (cmpRI .rcx (nv k)) c d 2 T
    (by show _ + 4 = _; omega) hj3 hT l1 l2 rfl rfl tgt w hu.rip hu.live (h.ps_text hu) _
    (cmpRegImm_step w hu.live .rcx (nv k) 4) (by simp [cmpRI, accessOf_binRegImm, safeAcc_nil])
    (by rw [hu.rsp]; exact h.dsp)
  rw [hrcx] at hF
  refine ⟨tr, _, p, rfl, rfl, fun hc => ?_, fun hc => ?_, obs⟩
  · rw [hrcx, hcond, hc, if_pos rfl]; exact h.ps_flag hu T _ (by rw [← hrcx]; exact hF)
  · rw [hrcx, hcond, hc]; simp only [Bool.false_eq_true, if_false]
    exact h.ps_flag hu j3 _ (by rw [← hrcx]; exact hF)

def endInstr (atEnd : Bool) : List Instr :=
  [ld .rcx .rsp 0x20 5, movImmD 6, endCmp, jcc8 .ne 2] ++
    if atEnd then okInstr else errInstr

/-- The trailing bytes check from 0x161: `pos` against `ctx.end`; status 6 or the size `sz`. -/
theorem end_stage (hb : Big m a) {w : Cpu} {pos sz : Nat} (hu : PS e m a 0 X 0x161 w)
    (posW : w.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) = nv pos)
    (szW : w.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) = nv sz)
    (hpos : pos < 2 ^ 64) (hsz : sz < 2 ^ 64) :
    ∃ tr g n, n ≤ 11 ∧ SPiece e m a w g tr n ∧
      (pos ≠ startOf m a + countOf m a → DExit e m a X g 6 0) ∧
      (pos = startOf m a + countOf m a → DExit e m a X g 0 sz) ∧
      tr.map Prod.snd = endInstr (decide (pos = startOf m a + countOf m a)) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have e56 := h.end56
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  obtain ⟨a1, h1⟩ := listed_cons2 l_end_r (j' := 0x166) (by show _ + 5 = _; omega)
  obtain ⟨a2, h2⟩ := listed_cons2 h1 (j' := 0x16b) (by show _ + 5 = _; omega)
  obtain ⟨a3, h3⟩ := listed_cons2 h2 (j' := 0x16f) (by show _ + 4 = _; omega)
  obtain ⟨tr1, s1, p1, u1, rcx1, m1, _, i1⟩ := h.ps_ld hu .rcx .rsp 0x20 5 (Or.inr rfl) a1
    (h.safe_frame 0x20 (by omega) w hu.rsp false)
  have rcx1' : s1.regs.get .rcx = nv pos := by rw [rcx1, hu.rsp, spv, ofNat_add_lit]; exact posW
  obtain ⟨tr2, s2, p2, u2, rax2, m2, k2, i2⟩ := h.ps_movd u1 6 a2
  have rcx2 : s2.regs.get .rcx = nv pos := by rw [k2 _ (by decide)]; exact rcx1'
  have rax2' : s2.regs.get .rax = nv 6 := by rw [rax2]; decide
  have hy : s2.mem.readSize .q (s2.regs.get .rbx + 0x18) = nv (startOf m a + countOf m a) := by
    rw [u2.rbx, ofNat_add_lit, show a.scratch + 96 + 24 = a.scratch + 120 by omega]; exact u2.fin
  have hF : (Flags.sub .q (s2.regs.get .rcx) (s2.mem.readSize .q (s2.regs.get .rbx + 0x18)) s2.flags).df = false := by
    rw [Ssz.X86_64.df_sub]; exact u2.df
  have hcond : Cc.ne.eval (Flags.sub .q (s2.regs.get .rcx) (s2.mem.readSize .q (s2.regs.get .rbx + 0x18)) s2.flags) =
      !decide (pos = startOf m a + countOf m a) := by
    rw [rcx2, hy]; exact h.ne9 _ hpos _ (by omega) _
  obtain ⟨trC, pC, i3⟩ := cmp_jcc (m := m) (a := a) (by simp [routines]) h.adm.valid 0x16b 0x16f 0x171 endCmp .ne 2 2 0x173
    (by show _ + 4 = _; omega) (by omega) (by rw [size_r]; decide) a3 h3 rfl rfl (by decide) s2 u2.rip u2.live
    (h.ps_text u2) _ (MerkleSteps.cmpRM_step s2 u2.live .rcx .rbx 0x18 4)
    (by
      rw [show accessOf endCmp s2 = _ from acc_cmpRM .rcx .rbx 0x18 4 s2]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      have hk8 : k < 8 := hk
      simp only
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      rw [u2.rbx]
      simp only [ofNat_add_lit, nv_nv]
      exact Or.inr (Or.inl (h.scr_w _ (by omega) (by omega))))
    (by rw [u2.rsp]; exact h.dsp)
  by_cases hp : pos = startOf m a + countOf m a
  · have hc : Cc.ne.eval (Flags.sub .q (s2.regs.get .rcx) (s2.mem.readSize .q (s2.regs.get .rbx + 0x18)) s2.flags) = false := by
      rw [hcond]; simp [hp]
    rw [hc] at pC
    simp only [Bool.false_eq_true, if_false] at pC
    have u3 := h.ps_flag u2 0x171 _ hF
    obtain ⟨tr4, g, p4, d4, i4⟩ := h.ok_exit u3 sz (by
      show s2.mem.readSize .q _ = _; rw [m2, m1]; exact szW)
    refine ⟨_, g, _, ?_, ((p1.append p2).append pC).append p4, fun hne => absurd hp hne, fun _ => d4, ?_⟩
    · omega
    · simp [endInstr, hp, i1, i2, i3, i4, jcc8]
  · have hc : Cc.ne.eval (Flags.sub .q (s2.regs.get .rcx) (s2.mem.readSize .q (s2.regs.get .rbx + 0x18)) s2.flags) = true := by
      rw [hcond]; simp [hp]
    rw [hc] at pC
    simp only [if_true] at pC
    obtain ⟨tr4, g, p4, d4, i4⟩ := h.err_exit (X := X) (w := {s2 with rip := pcOf dsr e.link 0x173, flags := Flags.sub .q (s2.regs.get .rcx) (s2.mem.readSize .q (s2.regs.get .rbx + 0x18)) s2.flags})
      ⟨u2.live, hF, rfl, u2.rsp, rax2', u2.mm⟩ (by decide) (by decide)
    refine ⟨_, g, _, ?_, ((p1.append p2).append pC).append p4, fun _ => d4, fun hq => absurd hq hp, ?_⟩
    · omega
    · simp [endInstr, hp, i1, i2, i3, i4, jcc8]

end Setup

end Ssz.X86_64.ssz_deserialize
