import SszProofs.X86_64.ssz_subtree_root.Blocks5

/-! The closing loop of `ssz_subtree_root` (label 41), shared parts: the start at 0x15e
(`pending := 0`, `rbp := 0`), the test `rbp < depth` (0x169), the bit test of `m` (0x170),
the end of a turn (`rbp += 1`, `jmp`, 0x1d7), and the zero root address. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

/-- The closing loop state: `LSt` with RBP = `j` and `pending` in frame slot 0x28. -/
structure CSt (e : Env) (m : Bytes) (a : Args) (u : Cpu) (j : Nat) (F : Frontier) (hc : ByteArray) (p : Bool) :
    Prop where
  l : LSt e m a u j F hc
  p28 : u.mem.readSize .q (fs e 0x28) = nv (if p then 1 else 0)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem cst_transfer {u v : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (live : v.ms = none) (df : v.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      v.regs.get g = u.regs.get g)
    (mem : v.mem = u.mem) : CSt e m a v j F hc p :=
  ⟨h.lst_transfer s.l live df regs mem, by rw [mem]; exact s.p28⟩

/-- The zero roots' address, read from the `Ctx` in a loop state. -/
theorem ctx_zero_core {u : Cpu} (c : Core e m a u) :
    u.mem.readSize .q (nv a.ctx + 0x28) = nv (ctxZero m a.ctx) := by
  have cf := h.ctxFits
  have wO : ApartFromShared m a.ctx a.desc a.out 32 := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wW : ApartFromShared m a.ctx a.desc a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wL : ApartFromShared m a.ctx a.desc a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cS : Apart a.ctx 64 (ctxSha m a.ctx) 88 := (Ssz.Proofs.Reference.CallSite.SubtreeCall.extraOf h.entry).1
  obtain ⟨_, o2, _, _⟩ := wO
  obtain ⟨_, w2, _, _⟩ := wW
  obtain ⟨_, l2, _, _⟩ := wL
  unfold Apart at o2 w2 l2 cS
  unfold levelSize at l2
  rw [show (0x28 : Val) = nv 40 from rfl, nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m u.mem _ (fun j hj => by
    have hp : (addr (a.ctx + 40 + j)).toNat = a.ctx + 40 + j := toNat_ofNat_lt (by omega)
    have rd := h.within_ctx (40 + j) (by omega)
    rw [show a.ctx + (40 + j) = a.ctx + 40 + j by omega] at rd
    refine c.keep _ (h.readable_not_stack rd) ?_
    intro w
    rcases w with w | w | w | w
    · unfold Within at w; rw [hp] at w; omega
    · unfold Within at w; rw [hp] at w; omega
    · unfold walkBytes Within at w; rw [hp] at w; omega
    · unfold shaInput Within at w; rw [hp] at w; omega)

/-- `(rbp << 5) + zero` for `rbp = j ≤ 64`. -/
theorem zero_addr (j : Nat) (hj : j ≤ 64) :
    (nv j <<< 5) + nv (ctxZero m a.ctx) = nv (ctxZero m a.ctx + 32 * j) := by
  have zf := h.zeroFits
  rw [ssz_level_leaf.shl5 j (by omega), ← BitVec.ofNat_add]
  exact congrArg nv (by omega)

/-- The start of the closing loop: `pending := 0`, `rbp := 0` (2 instructions). -/
theorem close_start {u : Cpu} {k : Nat} {F : Frontier} {hc : ByteArray} (s : LSt e m a u k F hc)
    (pc : u.rip = pcAt e.link 0x15e) :
    ∃ tr v, SPiece e m a N u v tr 2 ∧ CSt e m a v 0 F hc false ∧ v.rip = pcAt e.link 0x169 := by
  have c := s.core
  have p1 := h.one_frame 0x15e _ l_pend1 u c pc rfl rfl (by
    rw [stI, accessOf_stImm]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x28, by omega, rfl⟩)
  rw [stI, stImm_step u c.live] at p1
  have s28 : u.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c.rsp, h.sp_add]; rfl
  generalize hs1 : ({u with mem := u.mem.writeSize .q (u.regs.get .rsp + 0x28) 0, rip := u.rip + BitVec.ofNat 64 9} : Cpu) = s1 at p1
  have l1 : LSt e m a s1 k F hc := h.lst_fs s 0x28 (by simp) 0 (by rw [← hs1]; exact c.live)
    (by rw [← hs1]; exact c.df) (fun _ _ => by rw [← hs1]) (by rw [← hs1]; show u.mem.writeSize .q _ _ = _; rw [s28])
  have q1 : s1.mem.readSize .q (fs e 0x28) = 0 := by
    rw [← hs1]; show (u.mem.writeSize .q _ _).readSize .q _ = _; rw [s28, load_store]
  have c1 := l1.core
  have p2 := h.one_frame 0x167 (xorD .rbp) l_pend2 s1 c1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next])
    rfl rfl (by rw [accessOf_xorD]; simp)
  rw [xorD, ssz_get_generalized_index.zeroD_step s1 c1.live] at p2
  refine ⟨_, _, p1.append p2, ⟨⟨h.core_transfer c1 c1.live (by exact (df_logic _ _ _ _).trans c1.df)
    (fun g hg => by
      have : g ≠ .rbp := by rcases hg with q | q | q | q | q | q <;> subst q <;> decide
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]) rfl, by simp, l1.fr, l1.hv, l1.wz⟩, q1⟩, ?_⟩
  show s1.rip + _ = _
  rw [← hs1]; show u.rip + _ + _ = _; rw [pc, pcOf_next, pcOf_next]

/-- Label 41: `cmp 8(%rsp), %rbp; jae` (2 instructions). -/
theorem test41 {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x169) (hj : j ≤ dp m a) :
    ∃ tr v, SPiece e m a N u v tr 2 ∧ CSt e m a v j F hc p ∧
      v.rip = (if j < dp m a then pcAt e.link 0x170 else pcAt e.link 0x1dc) := by
  have c := s.l.core
  have d64 := h.depth_le64
  have p1 := h.one_frame 0x169 _ l_cmp41 u c pc rfl rfl (by
    rw [binM, accessOf_cmpRM]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 8, by omega, rfl⟩)
  rw [binM, cmpRM_step' u c.live] at p1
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
  rw [ev] at p2
  generalize hd : decide (dp m a ≤ j) = d at p2
  refine ⟨_, _, p1.append p2, h.cst_transfer s1s l1 s1s.l.core.df (fun _ _ => rfl) rfl, ?_⟩
  cases d
  · have q : j < dp m a := by have := of_decide_eq_false hd; omega
    rw [if_pos q]
    show (if (false = true) then pcAt e.link 0x1dc else pcAt e.link (0x16e + 2)) = pcAt e.link 0x170
    rw [if_neg Bool.false_ne_true]
  · have q : ¬j < dp m a := by have := of_decide_eq_true hd; omega
    rw [if_neg q]
    show (if (true = true) then pcAt e.link 0x1dc else pcAt e.link (0x16e + 2)) = pcAt e.link 0x1dc
    rw [if_pos rfl]

/-- The bit test of `m` at 0x170 (`c41B`, `je`: 5 instructions): to 0x17e when bit `j` is 1,
else 0x1b6. -/
theorem bit41 {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x170) (hj : j < dp m a) :
    ∃ tr v, SPiece e m a N u v tr 5 ∧ CSt e m a v j F hc p ∧
      v.rip = (if (mm m a).testBit j then pcAt e.link 0x17e else pcAt e.link 0x1b6) := by
  have c := s.l.core
  have d64 := h.depth_le64
  have text := h.text_core c
  have mlt : mm m a < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
    have : cnt m a = (levelAt m a.level).count := rfl
    have : mm m a ≤ cnt m a - lo0 m a := by unfold mm subtreeLeaves; split <;> omega
    omega
  have s18 : u.regs.get .rsp + 0x18 = fs e 0x18 := by rw [c.rsp, h.sp_add]; rfl
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x170 c41B l_c41 u pc
    (c41_straight u c.live e.link text) c41_plain (by
      rw [c41_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x18 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [c41_rsp u c.live x hx, c.rsp]; exact h.dsp)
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
  rw [ev1] at p2
  refine ⟨_, _, p1.append p2, h.cst_transfer m1 l1 m1.l.core.df (fun _ _ => rfl) rfl, ?_⟩
  show (if (!(mm m a).testBit j) = true then pcAt e.link 0x1b6 else pcAt e.link (0x17c + 2)) = _
  cases (mm m a).testBit j <;> rfl

/-- The end of a closing turn at 0x1d7: `rbp += 1`, `jmp` to label 41 (2 instructions). -/
theorem close_inc {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x1d7) (hj : j < 64) :
    ∃ tr v, SPiece e m a N u v tr 2 ∧ CSt e m a v (j + 1) F hc p ∧ v.rip = pcAt e.link 0x169 := by
  have c := s.l.core
  have p3 := h.one_frame 0x1d7 (incR .rbp) l_inc41 u c pc rfl rfl (by rw [incR, accessOf_incR]; simp)
  rw [incR, ssz_get_generalized_index.inc_step u c.live] at p3
  generalize hs3 : ({u with regs := u.regs.set .rbp (u.regs.get .rbp + 1#64), rip := u.rip + BitVec.ofNat 64 3, flags := Flags.inc .q (u.regs.get .rbp) u.flags} : Cpu) = s3 at p3
  have l3 : CSt e m a s3 (j + 1) F hc p := by
    refine ⟨⟨h.core_transfer c (by rw [← hs3]; exact c.live)
      (by rw [← hs3]; show (Flags.inc _ _ _).df = false; rw [df_inc]; exact c.df) (fun g hg => ?_) (by rw [← hs3]),
      ?_, by rw [← hs3]; exact s.l.fr, by rw [← hs3]; exact s.l.hv, by rw [← hs3]; exact s.l.wz⟩,
      by rw [← hs3]; exact s.p28⟩
    · have : g ≠ .rbp := by rcases hg with q | q | q | q | q | q <;> subst q <;> decide
      rw [← hs3]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
    · rw [← hs3]; simp only [Regs.get_set_same]; rw [s.l.rbp, ← BitVec.ofNat_add]
  have p4 := jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1da 2 0x169 _ l_jmp41 (t_jmp41 e.link) (by decide)
    h.adm.valid s3 (by rw [← hs3]; show u.rip + _ = _; rw [pc, pcOf_next])
    l3.l.core.live (h.text_core l3.l.core) (by rw [l3.l.core.rsp]; exact h.dsp)
  exact ⟨_, _, p3.append p4, h.cst_transfer l3 l3.l.core.live l3.l.core.df (fun _ _ => rfl) rfl, rfl⟩

end Setup

end Ssz.X86_64.ssz_subtree_root
