import SszProofs.X86_64.ssz_level_root.CallPRun
import SszProofs.X86_64.ssz_level_root.CallSRun
import SszProofs.X86_64.ssz_get_generalized_index.Steps

/-! After the data root is computed (offset 0x58): `ld mixin`, `test`, `je` to 0xb4 (mixin 0); `cmp 1`, `jne` to 0x8f
(mixin 2) or on to 0x68 (mixin 1). The state `AfterD` at offset `j`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The state after the data root of the level is in `out`, at offset `j`. -/
structure AfterD (e : Env) (m : Bytes) (a : Args) (f : Cpu) (j : Nat) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link j
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv a.ctx
  r12 : f.regs.get .r12 = nv a.level
  r13 : f.regs.get .r13 = nv a.work
  r14 : f.regs.get .r14 = nv a.out
  saved : Saved e f.mem
  keep : ∀ p, ¬stack e p → ¬writable m a p → f.mem.read p = m p
  out : rootAt f.mem.read a.out = dataRoot (D m a) m (valueFuel (D m a)) (L m a)
  walk : WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt f.mem.read a.level)
  work : workSize f.mem.read a.work = workSize m a.work
  noMix : (L m a).mixin = 0 → result m a Status.OK f.mem.read

theorem AfterD.mk' {e : Env} {m : Bytes} {a : Args} {f g : Cpu} {j j' : Nat} (hf : AfterD e m a f j)
    (live : g.ms = none) (mem : g.mem = f.mem) (df : g.flags.df = false) (rip : g.rip = pcAt e.link j')
    (regs : ∀ q, q ∈ [GPR.rsp, GPR.rbx, GPR.r12, GPR.r13, GPR.r14] → g.regs.get q = f.regs.get q) :
    AfterD e m a g j' := by
  have r : ∀ q, q ∈ [GPR.rsp, GPR.rbx, GPR.r12, GPR.r13, GPR.r14] → g.regs.get q = f.regs.get q := regs
  refine ⟨live, by rw [mem]; exact hf.text, df, rip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r _ (by simp)]; exact hf.rsp
  · rw [r _ (by simp)]; exact hf.rbx
  · rw [r _ (by simp)]; exact hf.r12
  · rw [r _ (by simp)]; exact hf.r13
  · rw [r _ (by simp)]; exact hf.r14
  · rw [mem]; exact hf.saved
  · rw [mem]; exact hf.keep
  · rw [mem]; exact hf.out
  · rw [mem]; exact hf.walk
  · rw [mem]; exact hf.work
  · rw [mem]; exact hf.noMix

theorem AfterS.toD {e : Env} {m : Bytes} {a : Args} {f : Cpu} (hf : AfterS e m a f) :
    AfterD e m a {f with rip := pcAt e.link 0x58} 0x58 :=
  ⟨hf.live, hf.text, hf.df, rfl, hf.rsp, hf.rbx, hf.r12, hf.r13, hf.r14, hf.saved, hf.keep, hf.out, hf.walk, hf.work, hf.noMix⟩

theorem AfterP.toD {e : Env} {m : Bytes} {a : Args} {f : Cpu} (hf : AfterP e m a f) : AfterD e m a f 0x58 :=
  ⟨hf.live, hf.text, hf.df, hf.rip, hf.rsp, hf.rbx, hf.r12, hf.r13, hf.r14, hf.saved, hf.keep, hf.out, hf.walk, hf.work, hf.noMix⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The level bytes below the walk fields are not writable. -/
theorem level_low_not_writable (k : Nat) (hk : k < 64) : ¬writable m a (nv (a.level + k)) := by
  have lf := h.levelFits
  obtain ⟨_, _, _, _, _, _, _, hwl, hol, _, _, ⟨_, _, hsl, _⟩, _⟩ := h.entry
  intro w
  rcases w with w | w | w | w
  · unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; unfold Apart levelSize at hol; omega
  · unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; unfold Apart levelSize at hwl; omega
  · unfold walkBytes Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega
  · unfold shaInput Within at w; rw [toNat_ofNat_lt (by omega)] at w; unfold Apart levelSize at hsl; omega

/-- A level word below the walk fields, read after the callee. -/
theorem level_low_u64 {f : Cpu} {j : Nat} (hf : AfterD e m a f j) (d : Nat) (hd : d + 8 ≤ 64) :
    f.mem.readSize .q (nv a.level + nv d) = nv (u64At m (a.level + d)) := by
  have lf := h.levelFits
  rw [nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m f.mem _ (fun j hj => by
    rw [show a.level + d + j = a.level + (d + j) by omega]
    exact hf.keep _ (h.readable_not_stack (h.within_level (d + j) (by omega)))
      (h.level_low_not_writable (d + j) (by omega)))

/-- The `jmp` of the subtree path (0x48 to 0x58). -/
theorem jmp_to_d {f : Cpu} (hf : AfterS e m a f) :
    ∃ tr, RPiece e m a N f {f with rip := pcAt e.link 0x58} tr 1 := by
  have r := h.room; have := h.big
  have dep : (e.cpu.regs.get .rsp + 8 - f.regs.get .rsp).toNat ≤ N := by rw [hf.rsp, h.depth_sp]; omega
  exact ⟨_, jmpP (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0x48 2 0x58 0xe l_jmp1 (jmp1_target e.link)
    (by rw [size_eq]; decide) h.adm.valid f hf.rip hf.live hf.text dep⟩

/-- The mixin dispatch from offset 0x58: to 0xb4 (mixin 0), 0x68 (mixin 1) or 0x8f (mixin 2). -/
theorem mid {f : Cpu} (hf : AfterD e m a f 0x58) :
    ∃ tr g, RPiece e m a N f g tr (if (L m a).mixin = 0 then 3 else 5) ∧
      AfterD e m a g (if (L m a).mixin = 0 then 0xb4 else if (L m a).mixin = 1 then 0x68 else 0x8f) ∧
      accessList (observe f (tr.map Prod.snd)) = [⟨false, nv a.level + 0x30, 8⟩] ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  have mx := (LevelWalk.level_mixin _ m a.node a.slot _ h.entry.2.1).1
  have dep : (e.cpu.regs.get .rsp + 8 - f.regs.get .rsp).toNat ≤ N := by rw [hf.rsp, h.depth_sp]; omega
  have rd : f.mem.readSize .q (f.regs.get .r12 + 0x30) = nv (L m a).mixin := by
    rw [hf.r12, show (0x30 : Val) = nv 48 from rfl, h.level_low_u64 hf 48 (by decide)]; rfl
  have p1 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x58 (ld .rax .r12 0x30 5) l_mixld1 f
    hf.rip hf.live hf.text rfl rfl (by
      rw [ld, accessOf_load]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [hf.r12, show (0x30 : Val) = nv 48 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
        toNat_ofNat_lt (by omega)]
      have w := h.within_level (48 + j) (by omega)
      rw [← Nat.add_assoc] at w; exact w) dep
  rw [ld, movLoad_step f hf.live .rax .r12 0x30 5, rd] at p1
  generalize hs1 : ({f with regs := f.regs.set .rax (nv (L m a).mixin), rip := f.rip + BitVec.ofNat 64 5} : Cpu) = s1 at p1
  have l1 : s1.ms = none := by rw [← hs1]; exact hf.live
  have m1 : s1.mem = f.mem := by rw [← hs1]
  have d1 : s1.flags.df = false := by rw [← hs1]; exact hf.df
  have rp1 : s1.rip = pcAt e.link 0x5d := by rw [← hs1]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have rg1 : ∀ q, q ≠ .rax → s1.regs.get q = f.regs.get q := by
    intro q hq; rw [← hs1]; exact Regs.get_set_ne _ _ _ _ (Ne.symm hq)
  have ax1 : s1.regs.get .rax = nv (L m a).mixin := by rw [← hs1]; simp only [Regs.get_set_same]
  have d1' : (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ N := by rw [rg1 _ (by decide)]; exact dep
  have p2 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x5d testRax l_test1 s1 rp1 l1
    (by rw [m1]; exact hf.text) rfl rfl (by simp [testRax, accessOf_binRegReg, safeAcc_nil]) d1'
  rw [testRax, ssz_get_generalized_index.testRR_step s1 l1 .rax 3, ax1] at p2
  generalize hs2 : ({s1 with rip := s1.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (nv (L m a).mixin) (s1.oracle.bits s1.oracle.cursor) s1.flags, oracle := s1.oracle.draw.2} : Cpu) = s2 at p2
  have l2 : s2.ms = none := by rw [← hs2]; exact l1
  have m2 : s2.mem = f.mem := by rw [← hs2]; exact m1
  have d2 : s2.flags.df = false := by rw [← hs2]; show (Flags.logic _ _ _ _).df = _; rw [df_logic]; exact d1
  have rp2 : s2.rip = pcAt e.link 0x60 := by rw [← hs2]; show s1.rip + _ = _; rw [rp1, pcOf_next]
  have rg2 : ∀ q, s2.regs.get q = s1.regs.get q := by intro q; rw [← hs2]
  have ze : Cc.e.eval s2.flags = decide ((L m a).mixin = 0) := by
    rw [← hs2]
    show Cc.e.eval (Flags.logic .q (nv (L m a).mixin) _ _) = _
    rw [ssz_value_level.e_logic]
    have := ssz_child_level.u64_lt m (a.level + 48)
    apply decide_eq_decide.mpr
    constructor
    · intro q; exact ssz_child_level.nv_inj this (by decide) q
    · intro q; rw [show (L m a).mixin = u64At m (a.level + 48) from rfl] at q ⊢; rw [q]; rfl
  have d2' : (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ N := by rw [rg2, rg1 _ (by decide)]; exact dep
  have p3 := jccP (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0x60 2 0xb4 .e 0x52 l_je2 (je2_target e.link)
    (by rw [size_eq]; decide) h.adm.valid s2 rp2 l2 (by rw [m2]; exact hf.text) d2'
  have base : ∀ g : Cpu, g.ms = none → g.mem = f.mem → g.flags.df = false → (∀ q, q ≠ .rax → g.regs.get q = f.regs.get q) →
      ∀ j, g.rip = pcAt e.link j → AfterD e m a g j := by
    intro g gl gm gd gr j gp
    exact hf.mk' gl gm gd gp (fun q hq => gr q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide))
  by_cases hm : (L m a).mixin = 0
  · have ht : Cc.e.eval s2.flags = true := by rw [ze]; exact decide_eq_true hm
    refine ⟨_, _, ((p1.append p2).append p3).congr rfl (by rw [if_pos hm]), ?_, ?_, ?_⟩
    · rw [if_pos hm]
      simp only [ht, ↓reduceIte]
      exact base {s2 with rip := pcAt e.link 0xb4} l2 m2 d2 (fun q hq => by rw [rg2, rg1 q hq]) 0xb4 rfl
    · simp [observe, accessList, ld, accessOf_load, testRax, accessOf_binRegReg, jccI, accessOf_jcc, cmpRax1, accessOf_binRegImm, hf.r12]
    · 
      apply MerkleRec.calls_none
      intro x hx
      simp only [List.singleton_append, List.cons_append, List.nil_append, List.map_append, List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> first | rfl | decide
  · have hf0 : Cc.e.eval s2.flags = false := by rw [ze]; exact decide_eq_false hm
    simp only [hf0, Bool.false_eq_true, ↓reduceIte] at p3
    generalize hs3 : ({s2 with rip := pcAt e.link (0x60 + 2)} : Cpu) = s3 at p3
    have l3 : s3.ms = none := by rw [← hs3]; exact l2
    have m3 : s3.mem = f.mem := by rw [← hs3]; exact m2
    have d3 : s3.flags.df = false := by rw [← hs3]; exact d2
    have rp3 : s3.rip = pcAt e.link 0x62 := by rw [← hs3]
    have rg3 : ∀ q, s3.regs.get q = s2.regs.get q := by intro q; rw [← hs3]
    have ax3 : s3.regs.get .rax = nv (L m a).mixin := by rw [rg3, rg2, ax1]
    have d3' : (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ N := by rw [rg3]; exact d2'
    have p4 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x62 cmpRax1 l_cmp1 s3 rp3 l3
      (by rw [m3]; exact hf.text) rfl rfl (by simp [cmpRax1, accessOf_binRegImm, safeAcc_nil]) d3'
    rw [cmpRax1, cmpRegImm_step s3 l3 .rax 1 4, ax3] at p4
    generalize hs4 : ({s3 with rip := s3.rip + BitVec.ofNat 64 4, flags := Flags.sub .q (nv (L m a).mixin) 1 s3.flags} : Cpu) = s4 at p4
    have l4 : s4.ms = none := by rw [← hs4]; exact l3
    have m4 : s4.mem = f.mem := by rw [← hs4]; exact m3
    have d4 : s4.flags.df = false := by rw [← hs4]; show (Flags.sub _ _ _ _).df = _; rw [df_sub]; exact d3
    have rp4 : s4.rip = pcAt e.link 0x66 := by rw [← hs4]; show s3.rip + _ = _; rw [rp3, pcOf_next]
    have rg4 : ∀ q, s4.regs.get q = s3.regs.get q := by intro q; rw [← hs4]
    have d4' : (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ N := by rw [rg4]; exact d3'
    have p5 := jccP (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0x66 2 0x8f .ne 0x27 l_jne (jne_target e.link)
      (by rw [size_eq]; decide) h.adm.valid s4 rp4 l4 (by rw [m4]; exact hf.text) d4'
    have ne : Cc.ne.eval s4.flags = !decide ((L m a).mixin = 1) := by
      rw [← hs4]
      show Cc.ne.eval (Flags.sub .q (nv (L m a).mixin) 1 s3.flags) = _
      rw [ssz_value_level.ne_sub]
      have e1 : (1 : Val) = nv 1 := rfl
      have hq : decide (nv (L m a).mixin = (1 : Val)) = decide ((L m a).mixin = 1) := by
        apply decide_eq_decide.mpr
        have := ssz_child_level.u64_lt m (a.level + 48)
        constructor
        · intro q; rw [e1] at q; exact ssz_child_level.nv_inj this (by decide) q
        · intro q; rw [q]; rfl
      rw [hq]
    have gr : ∀ q, q ≠ .rax → s4.regs.get q = f.regs.get q := fun q hq => by rw [rg4, rg3, rg2, rg1 q hq]
    refine ⟨_, _, ((((p1.append p2).append p3).append p4).append p5).congr rfl (by rw [if_neg hm]), ?_, ?_, ?_⟩
    · rw [if_neg hm]
      by_cases h1 : (L m a).mixin = 1
      · have nt : Cc.ne.eval s4.flags = false := by rw [ne]; simp [h1]
        simp only [nt, Bool.false_eq_true, ↓reduceIte, if_pos h1]
        exact base {s4 with rip := pcAt e.link (0x66 + 2)} l4 m4 d4 gr (0x66 + 2) rfl
      · have nt : Cc.ne.eval s4.flags = true := by rw [ne]; simp [h1]
        simp only [nt, ↓reduceIte, if_neg h1]
        exact base {s4 with rip := pcAt e.link 0x8f} l4 m4 d4 gr 0x8f rfl

    · simp [observe, accessList, ld, accessOf_load, testRax, accessOf_binRegReg, jccI, accessOf_jcc, cmpRax1, accessOf_binRegImm, hf.r12]
    · 
      apply MerkleRec.calls_none
      intro x hx
      simp only [List.singleton_append, List.cons_append, List.nil_append, List.map_append, List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | rfl | decide

end Setup

end Ssz.X86_64.ssz_level_root
