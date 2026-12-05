import SszProofs.X86_64.ssz_serialize.Blocks
import SszProofs.X86_64.ssz_serialize_size.Tail

/-! `ssz_serialize` after the measuring call: the state `M2` (the call kept every byte off
the stack and the cursor), the size check block and `ja` (to label 80 at 262 when
`serialized.size < 24 + n`, else to the header block at 0xd2). -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference SerTop
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

theorem add0 (x : Val) : x + 0 = x := by bv_omega

/-- The state at offset `j` past the measuring call with cursor word `n`. -/
structure M2 (r : Routine) (e : Env) (m : Bytes) (a : SerTop.Args) (j n : Nat) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcOf r e.link j
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv (a.scratch + 96)
  r12 : f.regs.get .r12 = nv (rootAddr m a)
  r15 : f.regs.get .r15 = nv a.out
  rbp : f.regs.get .rbp = nv a.scratch
  saved : Saved e f.mem
  keep : ∀ p, ¬stack e p → ¬CtxBytes a p → f.mem.read p = m p
  ctx : CtxWords e m a 0 f.mem
  slot : SlotWords e m a f.mem
  cur : f.mem.readSize .q (nv (curN e)) = nv n

/-- The same state after instructions that kept the registers and the memory. -/
theorem M2.shift {r : Routine} {e : Env} {m : Bytes} {a : SerTop.Args} {j j' n : Nat} {f g : Cpu}
    (hf : M2 r e m a j n f) (gl : g.ms = none) (gm : g.mem = f.mem) (gr : g.regs = f.regs)
    (gd : g.flags.df = false) (gp : g.rip = pcOf r e.link j') : M2 r e m a j' n g :=
  ⟨gl, by rw [gm]; exact hf.text, gd, gp, by rw [gr]; exact hf.rsp, by rw [gr]; exact hf.rbx,
    by rw [gr]; exact hf.r12, by rw [gr]; exact hf.r15, by rw [gr]; exact hf.rbp, by rw [gm]; exact hf.saved,
    by rw [gm]; exact hf.keep, by rw [gm]; exact hf.ctx, by rw [gm]; exact hf.slot, by rw [gm]; exact hf.cur⟩

namespace Setup'
variable {r : Routine} {e : Env} {m : Bytes} {a : SerTop.Args} {R : Address → Prop} (h : SerTop.Setup r e m a R)
include h

theorem frame_same {f w : Cpu} {j wr o : Nat} {ok : Bool} {bytes : ByteArray} (cf : AfterCall r e j wr o ok bytes w f)
    (hw : wr = 0) (k : Nat) (hk : k + 8 ≤ 32) :
    f.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + k)) =
      w.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + k)) := by
  have rm := h.room
  apply read_same _ (by omega)
  intro i hi
  apply cf.same _ (Or.inl (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by unfold curN Within; rw [toNat_ofNat_lt (by omega)]; omega) (fun h1 => by rw [hw] at h1; cases h1)

/-- After the measuring call. -/
theorem after1 {w f : Cpu} {bytes : ByteArray} (hb : Big m a) (cw : AtCall r e m a (CtxBytes a) 0xba 0 0 w)
    (cf : AfterCall r e 0xba 0 0 true bytes w f) : M2 r e m a 0xbf bytes.size f := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have reg (g : GPR) (hg : g ∈ calleeSaved) : f.regs.get g = w.regs.get g := cf.regs g hg
  have notCur : ∀ p, ¬stack e p → ¬Within (curN e) 8 p := fun p ns q =>
    ns (h.stack_frame p (by unfold curN Within at q; omega) (by unfold curN Within at q; omega))
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  refine ⟨cf.live, cf.text, cf.df, cf.rip, cf.rsp, by rw [reg .rbx (by simp [calleeSaved]), cw.rbx],
    by rw [reg .r12 (by simp [calleeSaved]), cw.r12], by rw [reg .r15 (by simp [calleeSaved]), cw.r15],
    by rw [reg .rbp (by simp [calleeSaved]), cw.rbp], ?_, ?_, ?_, ?_, ?_⟩
  · intro p lo hi
    rw [cf.same p (Or.inl (by omega)) (by unfold curN Within; omega) (fun h1 => by cases h1)]
    exact cw.saved p lo hi
  · intro p ns nc
    rw [cf.same p (Or.inr ns) (notCur p ns) (fun h1 => by cases h1)]
    exact cw.keep p ns nc
  · apply cw.ctx.transfer (by omega)
    intro p cb
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_w hb p cb) s'
    exact cf.same p (Or.inr ns) (notCur p ns) (fun h1 => by cases h1)
  · refine ⟨?_, ?_, ?_⟩
    · have := Setup'.frame_same h cf rfl 0 (by omega)
      rw [Nat.add_zero, ← spv] at this
      rw [this]; exact cw.slot.p
    · have h1 := Setup'.frame_same h cf rfl 8 (by omega)
      have h2 := cw.slot.b
      rw [spv, ofNat_add_lit] at h2 ⊢
      exact h1.trans h2
    · have h1 := Setup'.frame_same h cf rfl 16 (by omega)
      have h2 := cw.slot.form
      rw [spv, ofNat_add_lit] at h2 ⊢
      exact h1.trans h2
  · have := cf.cur rfl; rw [Nat.zero_add] at this
    exact read_of_holds _ _ _ this

/-- The size check: `rax = n + 24` against the `size` word of the output buffer. -/
theorem mid (hb : Big m a) (hR8 : ∀ j < 8, R (nv (a.out + j))) (hN : a.outN = u64At m a.out) {f : Cpu} {n : Nat}
    (hn : n ≤ 2 ^ 56) (hf : M2 serialize e m a 0xc4 n f) :
    (a.outN < n + 24 ∧ ∃ tr g, SPiece e m a R f g tr 4 ∧ g.ms = none ∧ g.rip = pcOf serialize e.link 262 ∧
      g.regs.get .rsp = SP e ∧ g.flags.df = false ∧ g.mem = f.mem ∧ TextLoaded e.link g.mem) ∨
    (n + 24 ≤ a.outN ∧ ∃ tr g, SPiece e m a R f g tr 4 ∧ M2 serialize e m a 0xd2 n g ∧ g.regs.get .r13 = nv n) := by
  have rm := h.room
  have dsp := h.dsp
  have oF := h.outFit
  have o8 := h.outN8
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  have apOS := h.apOS
  unfold Apart at apOS
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨tr1, p1⟩ := block_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize serCode.member
    0xc4 midB l_mid f hf.rip (mid_straight f hf.live e.link hf.text) mid_plain (by
      rw [mid_access f hf.live, hf.rsp, hf.r15, spv, ofNat_add_lit, add0]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stack_sp 32 j (by omega)
      · right; right; simp only [Allowed, Bool.false_eq_true, if_false]
        rw [nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega)]
        exact Or.inl (hR8 j hj))
    (fun x hx => by rw [mid_rsp f hf.live x hx, hf.rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, r131, cf1, zf1, df1, g1⟩ := mid_facts f hf.live
  generalize hs1 : runBlock midB f = s1 at p1 l1 rip1 mem1 r131 cf1 zf1 df1 g1
  have cw : curW f = nv n := by
    show f.mem.readSize .q (f.regs.get .rsp + 0x20) = _
    rw [hf.rsp, spv, ofNat_add_lit, show (e.cpu.regs.get .rsp).toNat - 104 + 0x20 = curN e by unfold curN; omega]
    exact hf.cur
  have so : f.mem.readSize .q (f.regs.get .r15 + 0) = nv a.outN := by
    rw [hf.r15, add0, hN]
    apply u64_read_local m f.mem a.out
    intro j hj
    have ns : ¬stack e (nv (a.out + j)) := h.readable_not_stack (hR8 j hj)
    exact hf.keep _ ns (fun cb => by
      unfold CtxBytes Within at cb; rw [toNat_ofNat_lt (by omega)] at cb; omega)
  have outLt : a.outN < 2 ^ 64 := by rw [hN]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ax : curW f + 0x18 = nv (n + 24) := by rw [cw, ofNat_add_lit]
  have hcf : s1.flags.cf = decide (n + 24 < a.outN) := by
    rw [cf1, ax, so, toNat_ofNat_lt (by omega), toNat_ofNat_lt outLt]
  have hzf : s1.flags.zf = decide (n + 24 = a.outN) := by
    rw [zf1, ax, so]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro c; have := congrArg BitVec.toNat c; rwa [toNat_ofNat_lt (by omega), toNat_ofNat_lt outLt] at this
    · intro c; rw [c]
  have ev : Cc.a.eval s1.flags = decide (a.outN < n + 24) := by
    show (!s1.flags.cf && !s1.flags.zf) = _
    rw [hcf, hzf]
    by_cases c1 : n + 24 < a.outN
    · simp [c1] <;> omega
    · by_cases c2 : n + 24 = a.outN
      · simp [c1, c2] <;> omega
      · simp [c1, c2] <;> omega
  have pc1 : s1.rip = pcOf serialize e.link 0xd0 := by rw [rip1, hf.rip, pcOf_next]
  have t1 : TextLoaded e.link s1.mem := by rw [mem1]; exact hf.text
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide) (by decide), hf.rsp]
  have p2 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize serCode.member 0xd0 jaI l_ja s1 pc1 l1 t1
    rfl rfl (by simp [jaI, accessOf_jcc, safeAcc_nil]) (by rw [sp1]; exact dsp)
  have cn : canonical (s1.rip + BitVec.ofNat 64 2 + 0x34) = true := by
    rw [pc1, ja_target]; exact pcOf_canonical serialize serCode.member e.link h.adm.valid 262 (by decide +kernel)
  by_cases big : a.outN < n + 24
  · left
    refine ⟨big, _, _, p1.append p2, ?_⟩
    rw [jaI, jcc_taken s1 l1 .a 0x34 2 (by rw [ev]; simp [big]) cn]
    exact ⟨l1, by show s1.rip + _ + _ = _; rw [pc1, ja_target], sp1, by rw [df1, hf.df], mem1, t1⟩
  · right
    refine ⟨by omega, _, _, p1.append p2, ?_⟩
    have st : X86.step jaI s1 = {s1 with rip := s1.rip + BitVec.ofNat 64 2} := by
      rw [jaI, jcc_not s1 l1 .a 0x34 2 (by rw [ev]; simp [big])]
    rw [st]
    generalize hg : ({s1 with rip := s1.rip + BitVec.ofNat 64 2} : Cpu) = g
    have gm : g.mem = f.mem := by rw [← hg]; exact mem1
    have gl : g.ms = none := by rw [← hg]; exact l1
    have gd : g.flags.df = false := by rw [← hg]; show s1.flags.df = false; rw [df1, hf.df]
    have gp : g.rip = pcOf serialize e.link 0xd2 := by rw [← hg]; show s1.rip + _ = _; rw [pc1, pcOf_next]
    have gg (q : GPR) (n1 : q ≠ .r13) (n2 : q ≠ .rax) : g.regs.get q = f.regs.get q := by
      rw [← hg]; exact g1 q n1 n2
    have g13 : g.regs.get .r13 = nv n := by rw [← hg]; show s1.regs.get .r13 = _; rw [r131, cw]
    refine ⟨⟨gl, by rw [gm]; exact hf.text, gd, gp,
      by rw [gg .rsp (by decide) (by decide), hf.rsp], by rw [gg .rbx (by decide) (by decide), hf.rbx],
      by rw [gg .r12 (by decide) (by decide), hf.r12], by rw [gg .r15 (by decide) (by decide), hf.r15],
      by rw [gg .rbp (by decide) (by decide), hf.rbp], by rw [gm]; exact hf.saved, by rw [gm]; exact hf.keep,
      by rw [gm]; exact hf.ctx, by rw [gm]; exact hf.slot, by rw [gm]; exact hf.cur⟩, g13⟩

end Setup'

end Ssz.X86_64.ssz_serialize
