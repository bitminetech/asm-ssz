import SszProofs.X86_64.ssz_build_proof.Tree3
import SszProofs.Reference.GindexArith

/-! One turn of the tree loop, second part: in pass 1 the sibling range
`((q' xor 1) << (depth − step'), depth − step')` and the arguments of `ssz_subtree_root`
(`sib_args`, offsets 551 to 611), then `tree_turn`: label 36 to label 36 with one more node. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

/-- The sibling range start of a turn. -/
abbrev sibLo (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) (T step q : Nat) : Nat :=
  (qNext m a T step q ^^^ 1) <<< ((refL m a i s).depth - (step + 1))

/-- The depth of a value level is at most 64. -/
theorem depth64 (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) : (refL m a i s).depth ≤ 64 := by
  rw [SubtreeContract.valueLevel_depth, GindexArith.depthFor_eq_treeDepth]
  have hc := MerkleWalkBounds.node_chunks_lt (descriptorAt m a.type) i
  unfold treeDepth
  split
  · omega
  · rename_i hne
    have := (Nat.log2_lt hne).mpr (show _ < 2 ^ 64 by omega)
    omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Pass 1, offsets 551 to 611. -/
theorem sib_args (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray}
    {T step q : Nat} {x : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr1 e m a 1 lv w i s (used0 + step) acc x) (rip : x.rip = pcAt e.link 551)
    (hs : step < T) (hdp : step < (refL m a i s).depth) (hT : T = dOf m a - used0) (qlt : q < 2 ^ step)
    (rax : x.regs.get .rax = nv (qNext m a T step q))
    (w64 : x.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv (qNext m a T step q))
    (w72 : x.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1))
    (w80 : x.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T)
    (w88 : x.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth) :
    ∃ tr v, BPiece e m a x v tr 15 ∧ SameBytes (fun p => x.mem.read p) (fun p => v.mem.read p) lv 80 ∧
      AtS e m a lv w i s (used0 + step) acc (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1)) 611 v ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv (qNext m a T step q) ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1) ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  have dl := h.d_lt
  have d64 := depth64 m a i s
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a88 : x.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c.rsp]; rfl
  have a72 : x.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.rsp]; rfl
  have a32 : x.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a40 : x.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have a104 : x.regs.get .rsp + 0x68 = SP e + BitVec.ofNat 64 104 := by rw [c.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 184) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 551 sibB l_sibB x rip
    (sibB_straight x c.live e.link text (by rw [a32]; exact ta 32 (by omega)) (by rw [a40]; exact ta 40 (by omega)))
    (plain_of _ (by decide)) (by
      rw [sibB_access x c.live, a88, a72, a32, a40, a104]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 88 j (by omega) hj
      · left; exact h.stk 72 j (by omega) hj
      · left; exact h.stk 32 j (by omega) hj
      · left; exact h.stk 40 j (by omega) hj
      · left; exact h.stk 104 j (by omega) hj)
    (fun y hy => by rw [sibB_rsp x c.live y hy, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, r8', rdi', rsi', rdx', rcx', rest⟩ := sibB_facts x c.live
  generalize hs1 : runBlock sibB x = v at p1 l1 rip1 mem1 df1 r8' rdi' rsi' rdx' rcx' rest
  have dpE : x.mem.readSize .q (x.regs.get .rsp + 0x58) - x.mem.readSize .q (x.regs.get .rsp + 0x48) =
      nv ((refL m a i s).depth - (step + 1)) := by
    rw [a88, a72, w88, w72]; exact sub_val _ _ (by omega) (by omega)
  have q2 : qNext m a T step q < 2 ^ (step + 1) :=
    MerkleWalkBounds.q_step_lt _ _ _ qlt (Nat.mod_lt _ (by decide))
  have q64 : qNext m a T step q < 2 ^ 64 := Nat.lt_of_lt_of_le q2 (Nat.pow_le_pow_right (by decide) (by omega))
  have loT : sibLo m a i s T step q < 2 ^ (refL m a i s).depth :=
    MerkleWalkBounds.sib_lo_lt q step _ _ qlt (Nat.mod_lt _ (by decide)) (by omega)
  have lo64 : sibLo m a i s T step q < 2 ^ 64 := Nat.lt_of_lt_of_le loT (Nat.pow_le_pow_right (by decide) d64)
  have loE : (x.regs.get .rax ^^^ 0x1) <<< ((nv ((refL m a i s).depth - (step + 1))).toNat % 64) =
      nv (sibLo m a i s T step q) := by
    have hm : ((refL m a i s).depth - (step + 1)) % 64 = (refL m a i s).depth - (step + 1) :=
      Nat.mod_eq_of_lt (by omega)
    rw [rax, xor1_val _ q64, toNat_ofNat_lt (x := (refL m a i s).depth - (step + 1)) (by omega), hm]
    exact shl_val _ _ (Nat.xor_lt_two_pow q64 (by decide)) lo64
  generalize hM1 : x.mem.writeSize .q (SP e + BitVec.ofNat 64 32) (nv (sibLo m a i s T step q)) = M1
  generalize hM2 : M1.writeSize .q (SP e + BitVec.ofNat 64 40) (nv ((refL m a i s).depth - (step + 1))) = M2
  have mv : v.mem = M2 := by rw [mem1, dpE, loE, a32, hM1, a40, hM2]
  have fw (k : Nat) (hk : k + 8 ≤ 184) (h1 : 48 ≤ k) :
      v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [mv, ← hM2, h.frame_store 40 k (by omega) hk (by omega), ← hM1, h.frame_store 32 k (by omega) hk (by omega)]
  have outW : ∀ p, writable m a p → v.mem.read p = x.mem.read p := fun p wp => by
    have ns := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    rw [mv, ← hM2, h.sp_add 40 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega), ← hM1,
      h.sp_add 32 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have inv1 : Inv e m a v.mem := by
    rw [mv, ← hM2, ← hM1]; exact h.inv_store (h.inv_store c.inv hb 32 (by omega) _) hb 40 (by omega) _
  have bns (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (y + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  have hw (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : v.mem.readSize .q (nv y) = x.mem.readSize .q (nv y) := by
    rw [mv, ← hM2, h.off_store 40 (by omega) _ _ (by omega) (bns y hy), ← hM1,
      h.off_store 32 (by omega) _ _ (by omega) (bns y hy)]
  have g (r : GPR) (n1 : r ≠ .rax) (n2 : r ≠ .rcx) (n3 : r ≠ .rdx) (n4 : r ≠ .r8) (n5 : r ≠ .rdi) (n6 : r ≠ .rsi) :
      v.regs.get r = x.regs.get r := rest r n1 n2 n3 n4 n5 n6
  have rg32 : nv (rgN e) = SP e + BitVec.ofNat 64 32 := (h.sp_add 32 (by omega)).symm
  have rg40 : nv (rgN e + 8) = SP e + BitVec.ofNat 64 40 := by rw [h.sp_add 40 (by omega)]
  have ul := c.usedLt
  have r8E : v.regs.get .r8 = nv (nodeAt m a (used0 + step)) := by
    rw [← mem1] at r8'
    rw [r8', c.rbp, c.r14, show nv (used0 + step + 1) = nv (used0 + step) + 1#64 from BitVec.ofNat_add _ _, mv, ← hM2,
      show x.regs.get .rsp + 0x68 = SP e + BitVec.ofNat 64 104 from a104,
      h.frame_store 40 104 (by omega) (by omega) (by omega), ← hM1,
      h.frame_store 32 104 (by omega) (by omega) (by omega),
      show SP e + BitVec.ofNat 64 104 = SP e + 0x68 from rfl, c.inv.slots.branch]
    exact node_val _ _ _ ul dl (by omega)
  refine ⟨_, v, p1, fun j hj => outW _ (h.scr_w _ (by omega) (by omega)), ⟨l1, by rw [df1]; exact c.df, by rw [rip1, rip, pcOf_next],
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    inv1, by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans (c.head rfl).1, (hw _ ⟨by omega, by omega⟩).trans (c.head rfl).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    ul, c.len rfl,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len rfl]; omega) (c.nodes rfl),
    hbig, by rw [rdi', c.rbx], by rw [rsi', c.r12], by rw [rdx', a32, rg32], by rw [rcx', c.r13],
    r8E, ?_, ?_, lo64, by omega, shl_mod _ _⟩, by rw [fw 64 (by omega) (by omega)]; exact w64,
    by rw [fw 72 (by omega) (by omega)]; exact w72, by rw [fw 80 (by omega) (by omega)]; exact w80,
    by rw [fw 88 (by omega) (by omega)]; exact w88⟩
  · rw [rg32, mv, ← hM2, h.frame_store 40 32 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [rg40, mv, ← hM2, load_store]

/-- **One turn of the tree loop**: label 36 to label 36. -/
theorem tree_turn (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray}
    {T step q : Nat} {u : Cpu} (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At36 e m a P lv w i s used0 acc T step q u) (hs : step < T) (hdp : step < (refL m a i s).depth) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 36 + subS (levelsOf (descriptorAt m a.type) i) ∧
      At36 e m a P lv w i s used0
        (acc ++ [sibRoot m a i s (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))])
        T (step + 1) (qNext m a T step q) v := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have hT := c.hT
  have qlt := c.qlt
  have q2 : qNext m a T step q < 2 ^ (step + 1) :=
    MerkleWalkBounds.q_step_lt _ _ _ qlt (Nat.mod_lt _ (by decide))
  obtain ⟨t1, v1, p1, cv, mv, rip1, rax1⟩ := h.tree_go c hs hdp
  obtain ⟨t2, g, p2, -, cg, ripg, raxg, w64, w72, w80, w88⟩ := h.turn_core hb hbig c hs hdp cv mv rip1 rax1
  obtain ⟨t3, g3, p3, a3, rg3, mm3, e3, _⟩ := h.pass_cmp hP l_passC (cg.at h ripg) cg.pass
  have c3 := cg.same a3.live a3.df rg3 mm3
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_je36 (je36_target e.link) (by decide) a3
  have c4 := c3.same l4 (by rw [fl4]; exact a3.df) rg4 mm4
  rw [e3] at pc4
  have mm : g4.mem = g.mem := by rw [mm4, mm3]
  by_cases qP : P = 0
  · rw [decide_eq_true qP, if_pos rfl] at pc4
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega,
      ⟨c4.cr0 qP _, pc4, by rw [mm]; exact w80, by rw [mm]; exact w88, by rw [mm]; exact w64,
        by rw [mm]; exact w72, hT, by omega, by omega, q2⟩⟩
  rw [decide_eq_false qP, if_neg (by decide)] at pc4
  have q1 : P = 1 := by omega
  subst q1
  obtain ⟨t5, x5, p5, -, as5, x64, x72, x80, x88⟩ := h.sib_args hb (hbig rfl) c4 pc4 hs hdp hT qlt
    (by rw [rg4, rg3]; exact raxg) (by rw [mm]; exact w64) (by rw [mm]; exact w72) (by rw [mm]; exact w80)
    (by rw [mm]; exact w88)
  obtain ⟨t6, f, k, kle, p6, cr6, rip6, _, sm6, -⟩ := h.call_sub hb (d := 0xfffffffffffff838)
    (d' := 0xffffffffffffff75) l_callS2 (callS2_target e.link) l_jmp36 (by decide) x5 as5
  have kl := as5.kLt
  have hn : nodeAt m a (used0 + step) = a.branch + 24 + 32 * (dOf m a - 1 - (used0 + step)) := rfl
  have oLo : a.branch + 24 ≤ nodeAt m a (used0 + step) := by omega
  have oHi : nodeAt m a (used0 + step) + 32 ≤ a.branch + branchSize m a.branch := by
    have hb2 := hbig rfl
    rw [hn]
    have : 32 * (dOf m a - 1 - (used0 + step)) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨t7, g7, p7, a7, rg7, mm7, _⟩ := h.jmp_piece l_jmp36 (jmp36_target e.link) (by decide) (h.Cr_at cr6 rip6)
  have fw (k : Nat) (hk : k + 8 ≤ 184) :
      g7.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x5.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [mm7]; exact h.sub_word hb _ oLo oHi sm6 k hk
  exact ⟨_, _, _, (((((p1.append p2).append p3).append p4).append p5).append p6).append p7, by omega,
    ⟨cr6.same a7.live a7.df (fun g' _ => by rw [rg7]) mm7, a7.rip, by rw [fw 80 (by omega)]; exact x80,
      by rw [fw 88 (by omega)]; exact x88, by rw [fw 64 (by omega)]; exact x64, by rw [fw 72 (by omega)]; exact x72,
      hT, by omega, by omega, q2⟩⟩

end Setup

end Ssz.X86_64.ssz_build_proof
