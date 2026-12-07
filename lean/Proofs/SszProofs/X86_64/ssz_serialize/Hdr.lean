import SszProofs.X86_64.ssz_serialize.Mid

/-! `ssz_serialize` from the header block (0xd2) to the writing call (0xfd): the header
words `offset = 24` and `count = n` of `serialized`, `ctx.write = 1`, the cursor
`serialized + 24`, and the arguments (`AtCall` with changed bytes `X2`: the `Ctx`, the
`sha` header and the two header words). -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference SerTop
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

/-- The bytes changed off the stack before the writing call. -/
def X2 (a : SerTop.Args) (p : Address) : Prop := CtxBytes a p ∨ Within (a.out + 8) 16 p

/-- Four word stores at natural addresses. -/
def st4 (M : Mem) (A B C D : Nat) (vA vB vC vD : Val) : Mem :=
  (((M.writeSize .q (nv A) vA).writeSize .q (nv B) vB).writeSize .q (nv C) vC).writeSize .q (nv D) vD

theorem st4_read (M : Mem) (A B C D : Nat) (vA vB vC vD : Val) (x : Nat) (hx : x + 8 ≤ 2 ^ 64)
    (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64) (hC : C + 8 ≤ 2 ^ 64) (hD : D + 8 ≤ 2 ^ 64)
    (dA : x + 8 ≤ A ∨ A + 8 ≤ x) (dB : x + 8 ≤ B ∨ B + 8 ≤ x) (dC : x + 8 ≤ C ∨ C + 8 ≤ x)
    (dD : x + 8 ≤ D ∨ D + 8 ≤ x) :
    (st4 M A B C D vA vB vC vD).readSize .q (nv x) = M.readSize .q (nv x) := by
  unfold st4
  rw [rd_over _ x D _ hx hD dD, rd_over _ x C _ hx hC dC, rd_over _ x B _ hx hB dB, rd_over _ x A _ hx hA dA]

theorem st4_byte (M : Mem) (A B C D : Nat) (vA vB vC vD : Val) (p : Val)
    (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64) (hC : C + 8 ≤ 2 ^ 64) (hD : D + 8 ≤ 2 ^ 64)
    (dA : p.toNat < A ∨ A + 8 ≤ p.toNat) (dB : p.toNat < B ∨ B + 8 ≤ p.toNat) (dC : p.toNat < C ∨ C + 8 ≤ p.toNat)
    (dD : p.toNat < D ∨ D + 8 ≤ p.toNat) :
    (st4 M A B C D vA vB vC vD).read p = M.read p := by
  unfold st4
  rw [store_nat_outside _ _ hD _ _ dD, store_nat_outside _ _ hC _ _ dC, store_nat_outside _ _ hB _ _ dB,
    store_nat_outside _ _ hA _ _ dA]

namespace Setup'
variable {e : Env} {m : Bytes} {a : SerTop.Args} {R : Address → Prop} (h : SerTop.Setup serialize e m a R)
include h

theorem hdr (hb : Big m a) {g : Cpu} {n : Nat} (hn : n ≤ 2 ^ 56) (hfit : n + 24 ≤ a.outN)
    (hg : M2 serialize e m a 0xd2 n g) (g13 : g.regs.get .r13 = nv n) :
    ∃ tr w, SPiece e m a R g w tr 9 ∧ AtCall serialize e m a (X2 a) 0xfd 1 (a.out + 24) w ∧
      w.mem.readSize .q (nv (a.out + 8)) = nv 24 ∧ w.mem.readSize .q (nv (a.out + 16)) = nv n := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have dsp := h.dsp
  have oF := h.outFit
  have apOS := h.apOS
  unfold Apart at apOS
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 104 + 32 := by unfold curN; omega
  have a8 : g.regs.get .r15 + 8 = nv (a.out + 8) := by rw [hg.r15, ofNat_add_lit]
  have a16 : g.regs.get .r15 + 0x10 = nv (a.out + 16) := by rw [hg.r15, ofNat_add_lit]
  have aw : g.regs.get .rbx + 0x10 = nv (a.scratch + 112) := by rw [hg.rbx, ofNat_add_lit]
  have ac : g.regs.get .rsp + 0x20 = nv (curN e) := by rw [hg.rsp, spv, ofNat_add_lit, cN]
  have a24 : g.regs.get .r15 + 0x18 = nv (a.out + 24) := by rw [hg.r15, ofNat_add_lit]
  have outW (x : Nat) (lo : a.out ≤ x) (hi : x < a.out + a.outN) : W m a (nv x) := by
    left; unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  -- the stack is apart from the scratch and the output buffer
  have scrA : curN e + 8 ≤ a.scratch ∨ a.scratch + scratchSize m a.scratch ≤ curN e :=
    h.stack_apart _ 8 _ _ (by omega) (by omega) (by unfold curN; omega) (by unfold curN; omega) (by omega) (W m a)
      (fun i hi => h.scr_w _ (by omega) (by omega)) (fun p q => h.writable_not_stack q)
  have outA : curN e + 8 ≤ a.out ∨ a.out + a.outN ≤ curN e :=
    h.stack_apart _ 8 _ _ (by omega) (by omega) (by unfold curN; omega) (by unfold curN; omega) (by omega) (W m a)
      (fun i hi => outW _ (by omega) (by omega)) (fun p q => h.writable_not_stack q)
  have slA : (e.cpu.regs.get .rsp).toNat - 104 + 24 ≤ a.out ∨ a.out + a.outN ≤ (e.cpu.regs.get .rsp).toNat - 104 :=
    h.stack_apart _ 24 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (W m a)
      (fun i hi => outW _ (by omega) (by omega)) (fun p q => h.writable_not_stack q)
  have slS : (e.cpu.regs.get .rsp).toNat - 104 + 24 ≤ a.scratch ∨ a.scratch + scratchSize m a.scratch ≤ (e.cpu.regs.get .rsp).toNat - 104 :=
    h.stack_apart _ 24 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (W m a)
      (fun i hi => h.scr_w _ (by omega) (by omega)) (fun p q => h.writable_not_stack q)
  -- the header block
  obtain ⟨tr1, p1⟩ := block_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize serCode.member
    0xd2 hdrB l_hdr g hg.rip
    (hdr_straight g hg.live e.link hg.text
      (by rw [a8]; exact h.textApart_writable _ (by omega) (fun k hk => outW _ (by omega) (by omega)))
      (by rw [a16]; exact h.textApart_writable _ (by omega) (fun k hk => outW _ (by omega) (by omega)))
      (by rw [aw]; exact h.textApart_writable _ (by omega) (fun k hk => h.scr_w _ (by omega) (by omega)))
      (by rw [ac]; exact h.textApart_stack _ (by unfold curN; omega) (by unfold curN; omega)))
    hdr_plain (by
      rw [hdr_access g hg.live, a8, a16, aw, ac]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;>
        rw [nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega)]
      · right; right; simp only [Allowed, if_true]; exact outW _ (by omega) (by omega)
      · right; right; simp only [Allowed, if_true]; exact outW _ (by omega) (by omega)
      · right; right; simp only [Allowed, if_true]; exact h.scr_w _ (by omega) (by omega)
      · left; rw [cN]; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega)
          (by rw [toNat_ofNat_lt (by omega)]; omega))
    (fun x hx => by rw [hdr_rsp g hg.live x hx, hg.rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, fl1, g1⟩ := hdr_facts g hg.live
  generalize hs1 : runBlock hdrB g = s1 at p1 l1 rip1 mem1 fl1 g1
  have mem1' : s1.mem = st4 g.mem (a.out + 8) (a.out + 16) (a.scratch + 112) (curN e) 0x18 (nv n) 1 (nv (a.out + 24)) := by
    rw [mem1]; unfold hdrM st4; rw [a8, a16, aw, ac, a24, g13]
  have text1 : TextLoaded e.link s1.mem := by
    rw [mem1']; unfold st4
    rw [textLoaded_store (h.textApart_stack (curN e) (by unfold curN; omega) (by unfold curN; omega)),
      textLoaded_store (h.textApart_writable (a.scratch + 112) (by omega) (fun k hk => h.scr_w _ (by omega) (by omega))),
      textLoaded_store (h.textApart_writable (a.out + 16) (by omega) (fun k hk => outW _ (by omega) (by omega))),
      textLoaded_store (h.textApart_writable (a.out + 8) (by omega) (fun k hk => outW _ (by omega) (by omega)))]
    exact hg.text
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide), hg.rsp]
  -- the arguments
  obtain ⟨tr2, p2⟩ := block_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize serCode.member 0xef argB
    l_arg2 s1 (by rw [rip1, hg.rip, pcOf_next]) (arg_straight s1 l1 e.link text1) arg_plain
    (by rw [arg_access]; exact safeAcc_nil _ _)
    (fun x hx => by rw [arg_rsp s1 l1 x hx, sp1]; exact dsp)
  obtain ⟨l2, rip2, mem2, fl2, rdi, rsi, rdx, rcx, g2⟩ := arg_facts s1 l1
  have gg (q : GPR) (n2 : q ≠ .rdi) (n3 : q ≠ .rsi) (n4 : q ≠ .rdx) (n5 : q ≠ .rcx) (n6 : q ≠ .rax) :
      (runBlock argB s1).regs.get q = g.regs.get q := by rw [g2 q n2 n3 n4 n5, g1 q n6]
  have M_eq : (runBlock argB s1).mem = st4 g.mem (a.out + 8) (a.out + 16) (a.scratch + 112) (curN e) 0x18 (nv n) 1
      (nv (a.out + 24)) := by rw [mem2, mem1']
  have hA : a.out + 8 + 8 ≤ 2 ^ 64 := by omega
  have hB : a.out + 16 + 8 ≤ 2 ^ 64 := by omega
  have hC : a.scratch + 112 + 8 ≤ 2 ^ 64 := by omega
  have hD : curN e + 8 ≤ 2 ^ 64 := by unfold curN; omega
  -- a scratch word other than `write` is kept
  have scrWord (x : Nat) (lo : a.scratch ≤ x) (hi : x + 8 ≤ a.scratch + 144) (nw : x + 8 ≤ a.scratch + 112 ∨ a.scratch + 120 ≤ x) :
      (runBlock argB s1).mem.readSize .q (nv x) = g.mem.readSize .q (nv x) := by
    rw [M_eq]; exact st4_read _ _ _ _ _ _ _ _ _ _ (by omega) hA hB hC hD (by omega) (by omega) (by omega) (by omega)
  refine ⟨tr1 ++ tr2, _, p1.append p2, ⟨l2, by rw [fl2, fl1, hg.df], by rw [rip2, rip1, hg.rip, pcOf_next, pcOf_next],
    by rw [gg .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hg.rsp],
    by rw [gg .rbx (by decide) (by decide) (by decide) (by decide) (by decide), hg.rbx],
    by rw [gg .r12 (by decide) (by decide) (by decide) (by decide) (by decide), hg.r12],
    by rw [gg .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hg.r15],
    by rw [gg .rbp (by decide) (by decide) (by decide) (by decide) (by decide), hg.rbp],
    by rw [rdi, g1 .rbx (by decide), hg.rbx], by rw [rsi, g1 .r12 (by decide), hg.r12],
    by rw [rdx, sp1], by rw [rcx, g1 .rsp (by decide), ac], ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rcases hp with q | q
    · exact h.ctx_w hb p q
    · left; unfold Within at q ⊢; omega
  · intro p ns nx
    have ncx : ¬CtxBytes a p := fun q => nx (Or.inl q)
    have nh : ¬Within (a.out + 8) 16 p := fun q => nx (Or.inr q)
    have nc : ¬Within (a.scratch + 96) 48 p := fun q => ncx (Or.inr q)
    have nd : p.toNat < curN e ∨ curN e + 8 ≤ p.toNat := by
      by_contra c; exact ns (h.stack_frame p (by unfold curN at c; omega) (by unfold curN at c; omega))
    unfold Within at nh nc
    rw [M_eq, st4_byte _ _ _ _ _ _ _ _ _ p hA hB hC hD (by omega) (by omega) (by omega) nd]
    exact hg.keep p ns ncx
  · intro p lo hi
    have st := h.stack_frame p (by omega) hi
    have nO : ¬Within a.out a.outN p := fun q => h.writable_not_stack (Or.inl q) st
    have nS : ¬(a.scratch ≤ p.toNat ∧ p.toNat < a.scratch + scratchSize m a.scratch) :=
      fun q => h.writable_not_stack (Or.inr q) st
    unfold Within at nO
    rw [M_eq, st4_byte _ _ _ _ _ _ _ _ _ p hA hB hC hD (by omega) (by omega) (by omega) (by unfold curN; omega)]
    exact hg.saved p lo hi
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [scrWord _ (by omega) (by omega) (by omega)]; exact hg.ctx.nodes
    · rw [scrWord _ (by omega) (by omega) (by omega)]; exact hg.ctx.fields
    · rw [M_eq]; unfold st4
      rw [rd_over _ (a.scratch + 112) (curN e) _ (by omega) hD (by omega), load_store]; rfl
    · rw [scrWord _ (by omega) (by omega) (by omega)]; exact hg.ctx.sha
    · rw [scrWord _ (by omega) (by omega) (by omega)]; exact hg.ctx.zero
    · rw [scrWord _ (by omega) (by omega) (by omega)]; exact hg.ctx.s0
    · rw [scrWord _ (by omega) (by omega) (by omega)]; exact hg.ctx.s8
    · rw [scrWord _ (by omega) (by omega) (by omega)]; exact hg.ctx.s16
  · have sw (k : Nat) (hk : k + 8 ≤ 24) :
        (runBlock argB s1).mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + k)) =
          g.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + k)) := by
      rw [M_eq]
      exact st4_read _ _ _ _ _ _ _ _ _ _ (by omega) hA hB hC hD (by omega) (by omega) (by omega)
        (by unfold curN; omega)
    refine ⟨?_, ?_, ?_⟩
    · have := sw 0 (by omega); rw [Nat.add_zero, ← spv] at this; rw [this]; exact hg.slot.p
    · have h1 := sw 8 (by omega)
      have h2 := hg.slot.b
      rw [spv, ofNat_add_lit] at h2 ⊢
      exact h1.trans h2
    · have h1 := sw 16 (by omega)
      have h2 := hg.slot.form
      rw [spv, ofNat_add_lit] at h2 ⊢
      exact h1.trans h2
  · rw [M_eq]; unfold st4; rw [load_store]
  · rw [M_eq]; unfold st4
    rw [rd_over _ (a.out + 8) (curN e) _ (by omega) hD (by omega), rd_over _ (a.out + 8) (a.scratch + 112) _ (by omega) hC
      (by omega), rd_over _ (a.out + 8) (a.out + 16) _ (by omega) hB (by omega), load_store]; rfl
  · rw [M_eq]; unfold st4
    rw [rd_over _ (a.out + 16) (curN e) _ (by omega) hD (by omega), rd_over _ (a.out + 16) (a.scratch + 112) _ (by omega) hC
      (by omega), load_store]

end Setup'

end Ssz.X86_64.ssz_serialize
