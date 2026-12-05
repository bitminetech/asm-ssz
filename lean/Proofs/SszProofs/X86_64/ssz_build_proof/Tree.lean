import SszProofs.X86_64.ssz_build_proof.TreeBlocks

/-! The tree loop state at label 36 (offset 482, `At36`), its entry from label 35
(`tree_entry`, offsets 443 to 482) and its exit to label 38 (`tree_exit`, offsets 482 to 621). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

/-- The state at label 36 (offset 482): the level's tree has `T = D − used0` index bits,
`step` turns are taken (`used = used0 + step`), `q` the path so far. -/
structure At36 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used0 : Nat)
    (acc : List ByteArray) (T step q : Nat) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s (used0 + step) acc u
  rip : u.rip = pcAt e.link 482
  tW : u.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T
  dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth
  qW : u.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv q
  sW : u.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv step
  hT : T = dOf m a - used0
  sT : step ≤ T
  sD : step ≤ (refL m a i s).depth
  qlt : q < 2 ^ step

/-- In pass 0 the node list of `Cr` is free. -/
theorem Cr.any0 {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u : Cpu} (h : Cr e m a P lv w i s used acc u) (hP : P = 0) (acc' : List ByteArray) :
    Cr e m a P lv w i s used acc' u :=
  ⟨h.live, h.df, h.rsp, h.rbx, h.rbp, h.r15, h.r12, h.r13, h.r14, h.inv, h.pass, h.head, h.st, h.usedLe,
    fun h1 => absurd (hP.symm.trans h1) (by decide), fun h1 => absurd (hP.symm.trans h1) (by decide)⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A depth word of a `Level` is below 2^64. -/
theorem depth_lt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Cr e m a P lv w i s used acc u) : (refL m a i s).depth < 2 ^ 64 := by
  rw [← (lv_fields c.st).2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

/-- Label 35 to label 36 (offsets 443 to 482). -/
theorem tree_entry (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 443) :
    ∃ tr v, BPiece e m a u v tr 7 ∧ SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80 ∧ At36 e m a P lv w i s used acc (dOf m a - used) 0 0 v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have dl := h.d_lt
  have ul := c.usedLe
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.rsp]; rfl
  have a88 : u.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c.rsp]; rfl
  have a64 : u.regs.get .rsp + 0x40 = SP e + BitVec.ofNat 64 64 := by rw [c.rsp]; rfl
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 184) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 443 treeB l_treeB u rip
    (treeB_straight u c.live e.link text (by rw [a80]; exact ta 80 (by omega)) (by rw [a88]; exact ta 88 (by omega))
      (by rw [a64]; exact ta 64 (by omega)) (by rw [a72]; exact ta 72 (by omega)))
    (plain_of _ (by decide)) (by
      rw [treeB_access u c.live, a80, a88, a64, a72, c.r12]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 80 j (by omega) hj
      · rw [nv_add, show (0x28 : Val).toNat = 40 from rfl, ← BitVec.ofNat_add]
        exact safe_r (Or.inr (h.scr_w _ (by omega) (by omega)))
      · left; exact h.stk 88 j (by omega) hj
      · left; exact h.stk 64 j (by omega) hj
      · left; exact h.stk 72 j (by omega) hj)
    (fun x hx => by rw [treeB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rest⟩ := treeB_facts u c.live
  generalize hs1 : runBlock treeB u = v at p1 l1 rip1 mem1 df1 rest
  have tv : u.regs.get .rbp - u.regs.get .r14 = nv (dOf m a - used) := by
    rw [c.rbp, c.r14]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 80) (nv (dOf m a - used)) = M1
  have dpR : M1.readSize .q (u.regs.get .r12 + 0x28) = nv (refL m a i s).depth := by
    rw [← hM1, c.r12, nv_add, show (0x28 : Val).toNat = 40 from rfl,
      h.off_store 80 (by omega) _ _ (by omega) (fun j hj => h.writable_not_stack (h.scr_w _ (by omega) (by omega))),
      lv_word, (lv_fields c.st).2.2.1]
  have mv : v.mem = ((M1.writeSize .q (SP e + BitVec.ofNat 64 88) (nv (refL m a i s).depth)).writeSize .q
      (SP e + BitVec.ofNat 64 64) 0).writeSize .q (SP e + BitVec.ofNat 64 72) 0 := by
    rw [mem1, a80, tv, hM1, dpR, a88, a64, a72]
  -- `Cr` across the four frame stores
  have c1 : Cr e m a P lv w i s used acc {u with mem := M1} := by
    rw [← hM1]; exact h.cr_store hb hbig c 80 (by omega) (by omega) _ c.live c.df (fun _ _ => rfl) rfl
  generalize hM2 : M1.writeSize .q (SP e + BitVec.ofNat 64 88) (nv (refL m a i s).depth) = M2 at mv
  generalize hM3 : M2.writeSize .q (SP e + BitVec.ofNat 64 64) 0 = M3 at mv
  have c2 : Cr e m a P lv w i s used acc {u with mem := M2} := by
    rw [← hM2]; exact h.cr_store hb hbig c1 88 (by omega) (by omega) _ c.live c.df (fun _ _ => rfl) rfl
  have c3 : Cr e m a P lv w i s used acc {u with mem := M3} := by
    rw [← hM3]; exact h.cr_store hb hbig c2 64 (by omega) (by omega) _ c.live c.df (fun _ _ => rfl) rfl
  have c4 : Cr e m a P lv w i s used acc v :=
    h.cr_store hb hbig c3 72 (by omega) (by omega) _ l1 (by rw [df1]; exact c.df)
      (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mv
  have fs (k x : Nat) (hk : k + 8 ≤ 184) (hx : x + 8 ≤ 184) (hkx : k + 8 ≤ x ∨ x + 8 ≤ k) (M : Mem) (y : Val) :=
    h.frame_store (M := M) k x hk hx hkx y
  have lvk : ∀ j < 80, v.mem.read (nv (lv + j)) = u.mem.read (nv (lv + j)) := fun j hj => by
    have wj := h.scr_w (lv + j) (by omega) (by omega)
    rw [mv, h.store_w 72 (by omega) _ _ _ wj, ← hM3, h.store_w 64 (by omega) _ _ _ wj, ← hM2,
      h.store_w 88 (by omega) _ _ _ wj, ← hM1, h.store_w 80 (by omega) _ _ _ wj]
  refine ⟨_, v, p1, lvk, ⟨by simpa using c4, by rw [rip1, rip, pcOf_next], ?_, ?_, ?_, ?_, rfl, Nat.zero_le _,
    Nat.zero_le _, by simp⟩⟩
  · rw [mv, fs 72 80 (by omega) (by omega) (by omega), ← hM3, fs 64 80 (by omega) (by omega) (by omega), ← hM2,
      fs 88 80 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [mv, fs 72 88 (by omega) (by omega) (by omega), ← hM3, fs 64 88 (by omega) (by omega) (by omega), ← hM2,
      load_store]
  · rw [mv, fs 72 64 (by omega) (by omega) (by omega), ← hM3, load_store]; rfl
  · rw [mv, load_store]; rfl

/-- Label 36 when the loop ends (`step ≥ T` or `step ≥ depth`): on to label 38. -/
theorem tree_exit {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray} {T step q : Nat} {u : Cpu}
    (c : At36 e m a P lv w i s used0 acc T step q u) (hn : ¬(step < T ∧ step < (refL m a i s).depth)) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 5 ∧ At38 e m a P lv w i s (used0 + step) acc q T v := by
  have rr := h.room
  have dl := h.d_lt
  have hd := h.depth_lt c.cr
  have text := h.inv_text c.cr.inv
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have hT := c.hT
  have sT := c.sT
  have qlt : q < 2 ^ 64 := Nat.lt_of_lt_of_le c.qlt (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t1, p1⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 482 cmpT l_cmpT u c.rip
    (cmpT_straight u c.cr.live e.link text) (plain_of _ (by decide)) (by
      rw [cmpT_access u c.cr.live, a72, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 72 j (by omega) hj
      · left; exact h.stk 80 j (by omega) hj)
    (fun x hx => by rw [cmpT_rsp u c.cr.live x hx, c.cr.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, fl1, rax1, rest⟩ := cmpT_facts u c.cr.live
  generalize hs1 : runBlock cmpT u = v1 at p1 l1 rip1 mem1 df1 fl1 rax1 rest
  have c1 : Cr e m a P lv w i s (used0 + step) acc v1 := c.cr.same l1 (by rw [df1]; exact c.cr.df)
    (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem1
  have pc1 : v1.rip = pcAt e.link 492 := by rw [rip1, c.rip, pcOf_next]
  have ae1 : Cc.ae.eval v1.flags = decide (T ≤ step) := by
    rw [fl1, a72, a80, c.sW, c.tW, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (x := step) (by omega),
      toNat_ofNat_lt (x := T) (by omega)]
  obtain ⟨t2, v2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_jae38a (jae38a_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  have c2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  have mk (x : Cpu) (cx : Cr e m a P lv w i s (used0 + step) acc x) (mx : x.mem = u.mem)
      (px : x.rip = pcAt e.link 621) : At38 e m a P lv w i s (used0 + step) acc q T x :=
    ⟨cx, px, by rw [mx]; exact c.qW, by rw [mx]; exact c.tW, by rw [mx]; exact c.dW, qlt, by omega⟩
  rw [ae1] at pc2
  by_cases q1 : T ≤ step
  · rw [decide_eq_true q1, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by show cmpT.length + 1 ≤ 5; decide, mk v2 c2 (by rw [mm2, mem1]) pc2⟩
  rw [decide_eq_false q1, if_neg (by decide)] at pc2
  have hdS : (refL m a i s).depth ≤ step := by omega
  -- cmpD
  obtain ⟨t3, v3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpR_piece l_cmpD (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 88 k (by omega) hk)
  have c3 : Cr e m a P lv w i s (used0 + step) acc v3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have ae3 : Cc.ae.eval v3.flags = true := by
    rw [fl3, ssz_get_generalized_index.ae_sub, rg2, rax1, mm2, mem1, c1.rsp, a72]
    rw [show SP e + (0x58 : Val) = SP e + BitVec.ofNat 64 88 from rfl, c.sW, c.dW,
      toNat_ofNat_lt (x := step) (by omega), toNat_ofNat_lt hd]
    exact decide_eq_true hdS
  obtain ⟨t4, v4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_jae38b (jae38b_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  rw [ae3, if_pos rfl] at pc4
  have c4 := c3.same l4 (by rw [fl4]; exact c3.df) (fun g _ => by rw [rg4]) mm4
  exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by show cmpT.length + 1 + 1 + 1 ≤ 5; decide,
    mk v4 c4 (by rw [mm4, mm3, mm2, mem1]) pc4⟩

end Setup

end Ssz.X86_64.ssz_build_proof
