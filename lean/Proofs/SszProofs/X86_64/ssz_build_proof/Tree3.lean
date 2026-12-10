import SszProofs.X86_64.ssz_build_proof.Tree2

/-! One turn of the tree loop, first part: the loop test passes (`tree_go`, offsets 558 to
585) and `turnB` (`turn_core`, offsets 585 to 627): `step + 1`, `q := 2q + bit` with the bit
`T − (step + 1)` of the index, `used + 1`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

/-- `q` after a turn. -/
abbrev qNext (m : Bytes) (a : Args) (T step q : Nat) : Nat := 2 * q + idxBit (index m a) (T - (step + 1))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 36 when the loop goes on: offsets 558 to 501. -/
theorem tree_go {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray} {T step q TD base : Nat} {u : Cpu}
    (c : At36 e m a P lv w i s used0 acc T step q TD base u) (hs : step < T) (hdp : step < TD) :
    ∃ tr v, BPiece e m a u v tr 5 ∧ Cr e m a P lv w i s (used0 + step) acc v ∧ v.mem = u.mem ∧
      v.rip = pcAt e.link 585 ∧ v.regs.get .rax = nv step := by
  have rr := h.room
  have dl := h.d_lt
  have hd := c.df
  have text := h.inv_text c.cr.inv
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have hT := c.hT
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 558 b558 l_b558 u c.rip
    (cmpT_straight u c.cr.live e.link text) (plain_of _ (by decide)) (by
      rw [cmpT_access u c.cr.live, a72, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 72 j (by omega) hj
      · left; exact h.stk 80 j (by omega) hj)
    (fun x hx => by rw [cmpT_rsp u c.cr.live x hx, c.cr.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, fl1, rax1, rest⟩ := cmpT_facts u c.cr.live
  generalize hs1 : runBlock b558 u = v1 at p1 l1 rip1 mem1 df1 fl1 rax1 rest
  have c1 : Cr e m a P lv w i s (used0 + step) acc v1 := c.cr.same l1 (by rw [df1]; exact c.cr.df)
    (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem1
  have pc1 : v1.rip = pcAt e.link 568 := by rw [rip1, c.rip, pcOf_next]
  have ra1 : v1.regs.get .rax = nv step := by rw [rax1, a72]; exact c.sW
  have ae1 : Cc.ae.eval v1.flags = false := by
    rw [fl1, a72, a80, c.sW, c.tW, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (x := step) (by omega),
      toNat_ofNat_lt (x := T) (by omega)]
    exact decide_eq_false (by omega)
  obtain ⟨t2, v2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j568 (j568_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  rw [ae1, if_neg (by decide)] at pc2
  have c2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  obtain ⟨t3, v3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpR_piece l_b574 (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 88 k (by omega) hk)
  have c3 : Cr e m a P lv w i s (used0 + step) acc v3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have ae3 : Cc.ae.eval v3.flags = false := by
    rw [fl3, ssz_get_generalized_index.ae_sub, rg2, ra1, mm2, mem1, c1.rsp]
    rw [show SP e + (0x58 : Val) = SP e + BitVec.ofNat 64 88 from rfl, c.dW,
      toNat_ofNat_lt (x := step) (by omega), toNat_ofNat_lt hd]
    exact decide_eq_false (by omega)
  obtain ⟨t4, v4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j579 (j579_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  rw [ae3, if_neg (by decide)] at pc4
  have c4 := c3.same l4 (by rw [fl4]; exact c3.df) (fun g _ => by rw [rg4]) mm4
  exact ⟨_, _, ((p1.append p2).append p3).append p4, c4, by rw [mm4, mm3, mm2, mem1], pc4,
    by rw [rg4, rg3, rg2, ra1]⟩

/-- `turnB`, offsets 585 to 543. -/
theorem turn_core (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray}
    {T step q TD base : Nat} {u v : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At36 e m a P lv w i s used0 acc T step q TD base u) (hs : step < T) (hdp : step < TD)
    (cv : Cr e m a P lv w i s (used0 + step) acc v) (mv : v.mem = u.mem) (rip : v.rip = pcAt e.link 585)
    (rax : v.regs.get .rax = nv step) :
    ∃ tr g, BPiece e m a v g tr 11 ∧ SameBytes (fun p => v.mem.read p) (fun p => g.mem.read p) lv 80 ∧ Cr1 e m a P lv w i s (used0 + step) acc g ∧ g.rip = pcAt e.link 627 ∧
      g.regs.get .rax = nv (qNext m a T step q) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv (qNext m a T step q) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv TD ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv base := by
  have rr := h.room
  have dl := h.d_lt
  have il := h.index_lt
  have hT := c.hT
  have text := h.inv_text cv.inv
  have a72 : v.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [cv.rsp]; rfl
  have a80 : v.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [cv.rsp]; rfl
  have a64 : v.regs.get .rsp + 0x40 = SP e + BitVec.ofNat 64 64 := by rw [cv.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 200) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 585 turnB l_turnB v rip
    (turnB_straight v cv.live e.link text (by rw [a72]; exact ta 72 (by omega)) (by rw [a64]; exact ta 64 (by omega)))
    (plain_of _ (by decide)) (by
      rw [turnB_access v cv.live, a72, a80, a64]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 72 j (by omega) hj
      · left; exact h.stk 80 j (by omega) hj
      · left; exact h.stk 64 j (by omega) hj
      · left; exact h.stk 64 j (by omega) hj)
    (fun x hx => by rw [turnB_rsp v cv.live x hx, cv.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rax1, r141, rest⟩ := turnB_facts v cv.live
  generalize hs1 : runBlock turnB v = g at p1 l1 rip1 mem1 df1 rax1 r141 rest
  have x1 : v.regs.get .rax + 1#64 = nv (step + 1) := by rw [rax]; exact (BitVec.ofNat_add step 1).symm
  generalize hM1 : v.mem.writeSize .q (SP e + BitVec.ofNat 64 72) (nv (step + 1)) = M1
  have rT : M1.readSize .q (SP e + BitVec.ofNat 64 80) = nv T := by
    rw [← hM1, h.frame_store 72 80 (by omega) (by omega) (by omega), mv]; exact c.tW
  have rQ : M1.readSize .q (SP e + BitVec.ofNat 64 64) = nv q := by
    rw [← hM1, h.frame_store 72 64 (by omega) (by omega) (by omega), mv]; exact c.qW
  have cT : nv T - nv (step + 1) = nv (T - (step + 1)) := sub_val _ _ (by omega) (by omega)
  have bitE : (v.regs.get .r15 >>> ((nv (T - (step + 1))).toNat % 64)) &&& Size.d.mask &&&
      ((1 : Val) &&& Size.d.mask) &&& Size.d.mask &&& Size.d.mask = nv (idxBit (index m a) (T - (step + 1))) := by
    have hm : (T - (step + 1)) % 64 = T - (step + 1) := Nat.mod_eq_of_lt (by omega)
    rw [and1_val, cv.r15, toNat_ofNat_lt (x := T - (step + 1)) (by omega), hm, BitVec.toNat_ushiftRight,
      toNat_ofNat_lt il]
    rfl
  have qlt : q < 2 ^ step := c.qlt
  have b2 : idxBit (index m a) (T - (step + 1)) < 2 := Nat.mod_lt _ (by decide)
  have q2 : qNext m a T step q < 2 ^ (step + 1) := MerkleWalkBounds.q_step_lt _ _ _ qlt b2
  have q64 : qNext m a T step q < 2 ^ 64 :=
    Nat.lt_of_lt_of_le q2 (Nat.pow_le_pow_right (by decide) (by omega))
  have qE : nv (idxBit (index m a) (T - (step + 1))) + nv q * 2 + 0 = nv (qNext m a T step q) :=
    q_val _ _ q64
  have raxG : g.regs.get .rax = nv (qNext m a T step q) := by
    rw [rax1, x1, a72, hM1, a80, rT, cT, bitE, a64, rQ, qE]
  generalize hM2 : M1.writeSize .q (SP e + BitVec.ofNat 64 64) (nv (qNext m a T step q)) = M2
  have memG : g.mem = M2 := by
    rw [mem1, x1, a72, hM1, a80, rT, cT, bitE, a64, rQ, qE, hM2]
  have cM1 : Cr e m a P lv w i s (used0 + step) acc {v with mem := M1} := by
    rw [← hM1]; exact h.cr_store hb hbig cv 72 (by omega) (by omega) _ cv.live cv.df (fun _ _ => rfl) rfl
  have cM2 : Cr e m a P lv w i s (used0 + step) acc {v with mem := M2} := by
    rw [← hM2]; exact h.cr_store hb hbig cM1 64 (by omega) (by omega) _ cv.live cv.df (fun _ _ => rfl) rfl
  have usl : used0 + step < dOf m a := by omega
  have lvk : ∀ j < 80, g.mem.read (nv (lv + j)) = v.mem.read (nv (lv + j)) := fun j hj => by
    obtain ⟨s256, sfit, _⟩ := h.scr_big hb
    obtain ⟨lo', wq', we'⟩ := st_fit cv.st
    have wj := h.scr_w (lv + j) (by omega) (by omega)
    rw [memG, ← hM2, h.store_w 64 (by omega) _ _ _ wj, ← hM1, h.store_w 72 (by omega) _ _ _ wj]
  refine ⟨_, g, p1, lvk, Cr1.of cM2 l1 (by rw [df1]; exact cv.df)
    (fun r hr n14 => rest r (by unfold CrReg at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all)
      (by unfold CrReg at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all)
      (by unfold CrReg at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all) n14)
    (by rw [r141, cv.r14]; exact (BitVec.ofNat_add _ 1).symm) memG usl,
    by rw [rip1, rip, pcOf_next], raxG, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memG, ← hM2, load_store]
  · rw [memG, ← hM2, h.frame_store 64 72 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [memG, ← hM2, h.frame_store 64 80 (by omega) (by omega) (by omega), rT]
  · rw [memG, ← hM2, h.frame_store 64 88 (by omega) (by omega) (by omega), ← hM1,
      h.frame_store 72 88 (by omega) (by omega) (by omega), mv]; exact c.dW
  · rw [memG, ← hM2, h.frame_store 64 128 (by omega) (by omega) (by omega), ← hM1,
      h.frame_store 72 128 (by omega) (by omega) (by omega), mv]; exact c.bW

end Setup

end Ssz.X86_64.ssz_build_proof
