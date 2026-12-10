import SszProofs.X86_64.ssz_build_proof.MixR

/-! The whole mixin turn (offsets 299 to 497/895/1265), `seg_mix`: with `t = D − used` bits
left and bit `t − 1` of the index,
- bit 0: on to label 35 with `used + 1` and, in pass 1, the node `lengthWord length`;
- bit 1 with bits left: `SSZ_PATH_INTO_MIXIN` (1265);
- bit 1, no bits left: label 70; in pass 1 node `used` is `ssz_subtree_root(level, (0, depth))`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open EthLib.Serialization.Ssz (lengthWord)
open Ssz.Reference (dataRoot walkMixinWord)

theorem dataRoot_sib (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) (hd : (refL m a i s).depth ≠ depthSpine) :
    dataRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s) =
      sibRoot m a i s 0 (refL m a i s).depth := by
  unfold dataRoot; rw [if_neg hd]

theorem dataRoot_spine (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) (hd : (refL m a i s).depth = depthSpine) :
    dataRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s) =
      spineRoot m a i s 0 0 := by
  unfold dataRoot; rw [if_pos hd] <;> rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A right mixin turn, offsets 403 to 468/478/895/1265. -/
theorem mix_right (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Mx e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 403) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 14 ∧
      ((dOf m a - used - 1 ≠ 0 ∧ At e 1265 v ∧ Inv e m a v.mem) ∨
       (dOf m a - used - 1 = 0 ∧ P = 0 ∧ At70 e m a 0 acc v) ∨
       (dOf m a - used - 1 = 0 ∧ P = 1 ∧ (refL m a i s).depth ≠ 64 ∧
         AtS e m a lv w i s used acc 0 (refL m a i s).depth 468 v) ∨
       (dOf m a - used - 1 = 0 ∧ P = 1 ∧ (refL m a i s).depth = 64 ∧
         AtS e m a lv w i s used acc 0 (refL m a i s).depth 478 v)) := by
  have dl := h.d_lt
  have text := h.inv_text c.inv
  have p1 := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 403 _ l_b403 u rip c.live text
    rfl rfl (by simp [b403, accessOf_binRegReg, safeAcc_nil]) (by rw [c.rsp]; exact h.dsp)
  have tc : X86.step b403 u = X86.step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ u := rfl
  have e1 := testRR_step u c.live .rcx 3
  generalize hs2 : X86.step b403 u = s2 at p1
  have l2 : s2.ms = none := by rw [← hs2, tc, e1]; exact c.live
  have pc2 : s2.rip = pcAt e.link 406 := by rw [← hs2, tc, e1]; show u.rip + _ = _; rw [rip, pcOf_next]
  have rg2 : s2.regs = u.regs := by rw [← hs2, tc, e1]
  have mm2 : s2.mem = u.mem := by rw [← hs2, tc, e1]
  have d2 : s2.flags.df = false := by
    rw [← hs2, tc, e1]; show (Flags.logic .q _ _ _).df = _; rw [df_logic]; exact c.df
  have ne2 : Cc.ne.eval s2.flags = !decide (dOf m a - used - 1 = 0) := by
    rw [← hs2, tc, e1]; show Cc.ne.eval (Flags.logic .q _ _ _) = _
    rw [ne_e, ssz_value_level.e_logic, c.rcx, show (0 : Val) = nv 0 from rfl]
    exact congrArg (fun b => !b) (decide_eq_decide.mpr (h.nv_eq_iff (by omega) (by omega)))
  have c2 := c.same l2 d2 rg2 mm2
  obtain ⟨t3, s3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.jcc_piece l_j406 (j406_target e.link) (by decide)
    (h.Mx_at c2 pc2)
  have c3 := c2.same l3 (by rw [fl3]; exact d2) rg3 mm3
  rw [ne2] at pc3
  by_cases q : dOf m a - used - 1 = 0
  case neg =>
    rw [decide_eq_false q, Bool.not_false, if_pos rfl] at pc3
    exact ⟨_, _, _, p1.append p3, by omega, Or.inl ⟨q, h.Mx_at c3 pc3, c3.inv⟩⟩
  rw [decide_eq_true q, Bool.not_true, if_neg (by decide)] at pc3
  obtain ⟨t4, g4, p4, a4, rg4, mm4, e4, _⟩ := h.pass_cmp hP l_b412 (h.Mx_at c3 pc3) c3.pass
  have c4 := c3.same a4.live a4.df rg4 mm4
  obtain ⟨t5, g5, p5, l5, pc5, rg5, mm5, fl5⟩ := h.jcc_piece l_j418 (j418_target e.link) (by decide) a4
  have c5 := c4.same l5 (by rw [fl5]; exact a4.df) rg5 mm5
  rw [e4] at pc5
  by_cases qP : P = 0
  · rw [decide_eq_true qP, if_pos rfl] at pc5
    subst qP
    exact ⟨_, _, _, ((p1.append p3).append p4).append p5, by omega, Or.inr (Or.inl ⟨q, rfl,
      ⟨c5.live, c5.df, pc5, c5.rsp, c5.rbx, c5.rbp, c5.r15, c5.inv, c5.pass, c5.head, c5.nodes⟩⟩)⟩
  rw [decide_eq_false qP, if_neg (by decide)] at pc5
  have q1 : P = 1 := by omega
  subst q1
  obtain ⟨t6, g6, p6, -, c6⟩ := h.right_args hb (hbig rfl) c5 pc5
  obtain ⟨t7, g7, n7, p7, n7le, hc⟩ := h.right_cmp c6
  rcases hc with ⟨d7, c7⟩ | ⟨d7, c7⟩
  · exact ⟨_, _, _, ((((p1.append p3).append p4).append p5).append p6).append p7, by omega,
      Or.inr (Or.inr (Or.inl ⟨q, rfl, d7, c7⟩))⟩
  · exact ⟨_, _, _, ((((p1.append p3).append p4).append p5).append p6).append p7, by omega,
      Or.inr (Or.inr (Or.inr ⟨q, rfl, d7, c7⟩))⟩

/-- Offsets 468 to 895: the `call` of `ssz_subtree_root` for the right mixin node, then label 70. -/
theorem mix_call (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hd : (refL m a i s).depth ≠ 64)
    (c : AtS e m a lv w i s used acc 0 (refL m a i s).depth 468 u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 2 + subS (levelsOf (descriptorAt m a.type) i) ∧
      At70 e m a 1 (acc ++ [dataRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s)]) v := by
  obtain ⟨t1, f, k, kle, p1, cr, rip1, _, _⟩ := h.call_sub hb (d := 0xfffffffffffff6d7) l_c468
    (c468_target e.link) ⟨_, l_j473, rfl⟩ (by decide) u c
  obtain ⟨t2, g, p2, a2, rg2, mm2, _⟩ := h.jmp_piece l_j473 (j473_target e.link) (by decide) (h.Cr_at cr rip1)
  rw [dataRoot_sib m a i s hd]
  exact ⟨_, _, _, p1.append p2, by omega, (cr.same a2.live a2.df (fun g' _ => by rw [rg2]) mm2).at70 a2.rip⟩

/-- Offsets 478 to 895: the range depth 0, the `call` of `ssz_progressive_root` for the right mixin node of a
level of depth 64, then label 70. -/
theorem mix_call_prog (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch) (hd : (refL m a i s).depth = 64)
    (c : AtS e m a lv w i s used acc 0 (refL m a i s).depth 478 u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 3 + progS (levelsOf (descriptorAt m a.type) i) ∧
      At70 e m a 1 (acc ++ [dataRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s)]) v := by
  obtain ⟨t0, v0, p0, cp, -⟩ := h.zero_depth hb hbig c hd
  obtain ⟨t1, f, k, kle, p1, cr, rip1, _, _⟩ := h.call_prog hb (d := 0xfffffffffffff914) (d' := 0x18e) l_c487
    (c487_target e.link) l_j492 (by decide) v0 cp
  obtain ⟨t2, g, p2, a2, rg2, mm2, _⟩ := h.jmp_piece l_j492 (j492_target e.link) (by decide) (h.Cr_at cr rip1)
  rw [dataRoot_spine m a i s hd]
  exact ⟨_, _, _, (p0.append p1).append p2, by omega, (cr.same a2.live a2.df (fun g' _ => by rw [rg2]) mm2).at70 a2.rip⟩

/-- **The mixin turn**, offsets 299 to 497/895/1265. -/
theorem seg_mix (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 299)
    (rcx : u.regs.get .rcx = nv (dOf m a - used)) (ul : used < dOf m a) (hmx : (refL m a i s).mixin ≠ 0) :
    ∃ tr v n, BPiece e m a u v tr n ∧
      n ≤ 29 + afN + subS (levelsOf (descriptorAt m a.type) i) + progS (levelsOf (descriptorAt m a.type) i) ∧
      ((idxBit (index m a) (dOf m a - used - 1) = 0 ∧ v.rip = pcAt e.link 497 ∧
          Cr e m a P lv w i s (used + 1) (acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) v) ∨
       (idxBit (index m a) (dOf m a - used - 1) = 1 ∧ dOf m a - used - 1 ≠ 0 ∧ At e 1265 v ∧ Inv e m a v.mem) ∨
       (idxBit (index m a) (dOf m a - used - 1) = 1 ∧ dOf m a - used - 1 = 0 ∧
          At70 e m a P (acc ++ [dataRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s)]) v)) := by
  obtain ⟨t1, v1, p1, c1, pc1, rax1⟩ := h.mix_head c rip rcx ul hmx
  obtain ⟨t2, v2, p2, c2, hbit⟩ := h.mix_test c1 pc1 rax1
  rcases hbit with ⟨b0, pc2⟩ | ⟨b1, pc2⟩
  · obtain ⟨t3, v3, n3, p3, n3le, pc3, c3⟩ := h.mix_left hb hP hbig c2 pc2
    exact ⟨_, _, _, (p1.append p2).append p3, by omega, Or.inl ⟨b0, pc3, c3⟩⟩
  obtain ⟨t3, v3, n3, p3, n3le, hr⟩ := h.mix_right hb hP hbig c2 pc2
  rcases hr with ⟨q, a3, inv3⟩ | ⟨q, rfl, a3⟩ | ⟨q, rfl, hd, a3⟩ | ⟨q, rfl, hd, a3⟩
  · exact ⟨_, _, _, (p1.append p2).append p3, by omega, Or.inr (Or.inl ⟨b1, q, a3, inv3⟩)⟩
  · exact ⟨_, _, _, (p1.append p2).append p3, by omega, Or.inr (Or.inr ⟨b1, q,
      ⟨a3.live, a3.df, a3.rip, a3.rsp, a3.rbx, a3.rbp, a3.r15, a3.inv, a3.pass, a3.head,
        fun h1 => absurd h1 (by decide)⟩⟩)⟩
  · obtain ⟨t4, v4, n4, p4, n4le, a4⟩ := h.mix_call hb hd a3
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega, Or.inr (Or.inr ⟨b1, q, a4⟩)⟩
  · obtain ⟨t4, v4, n4, p4, n4le, a4⟩ := h.mix_call_prog hb (hbig rfl) hd a3
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega, Or.inr (Or.inr ⟨b1, q, a4⟩)⟩

end Setup

end Ssz.X86_64.ssz_build_proof
