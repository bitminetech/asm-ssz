import SszProofs.X86_64.ssz_build_proof.TreeBlocks
import SszProofs.Reference.GindexArith

/-! The tree loop state at label 36 (offset 558, `At36`), its entry from label 35
(`tree_entry35`, offsets 497 to 529 or 958; `tree_entry37`, offsets 529 to 558) and its exit to label 38
(`tree_exit`, offsets 558 to 780). The tree has depth `TD` (at `SP + 88`) and starts at leaf `base`
(at `SP + 128`): `base` 0 and `TD` the level depth, or on a spine level `lo` and `d`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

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


/-- The tree of depth `TD` from leaf `base` of a level of depth `depth`: the whole data tree (base 0), or the
tree of spine level `k` (`TD = 2 k`, `base = spineLo k`). -/
def TreeOk (depth base TD : Nat) : Prop :=
  (base = 0 ∧ TD = depth) ∨ (depth = depthSpine ∧ ∃ k, k ≤ 32 ∧ TD = 2 * k ∧ base = spineLo k)

/-- The state at label 37 (offset 529): the tree of depth `TD` from leaf `base`. -/
structure At37 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (base TD : Nat) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s used acc u
  rip : u.rip = pcAt e.link 529
  dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv TD
  bW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv base
  df : TD < 2 ^ 64
  bf : base < 2 ^ 64
  ok : TreeOk (refL m a i s).depth base TD
  tdl : TD ≤ 64

/-- The state at label 59 (offset 958): the first spine level, `lo` 0 at `SP + 128`. -/
structure At59 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s used acc u
  rip : u.rip = pcAt e.link 958
  bW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv 0

/-- The state at label 36 (offset 558): the tree of depth `TD` from leaf `base` has `T = D − used0` index
bits, `step` turns are taken (`used = used0 + step`), `q` the path so far. -/
structure At36 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used0 : Nat)
    (acc : List ByteArray) (T step q TD base : Nat) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s (used0 + step) acc u
  rip : u.rip = pcAt e.link 558
  tW : u.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T
  dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv TD
  bW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv base
  qW : u.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv q
  sW : u.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv step
  hT : T = dOf m a - used0
  sT : step ≤ T
  sD : step ≤ TD
  qlt : q < 2 ^ step
  df : TD < 2 ^ 64
  bf : base < 2 ^ 64
  ok : TreeOk (refL m a i s).depth base TD
  tdl : TD ≤ 64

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


/-- Label 35 (offsets 497 to 529 or 958): `lo` := 0, the depth into `SP + 88`, depth against 64. -/
theorem tree_entry35 (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 497) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 5 ∧ SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80 ∧
      (((refL m a i s).depth ≠ 64 ∧ At37 e m a P lv w i s used acc 0 (refL m a i s).depth v) ∨
       ((refL m a i s).depth = 64 ∧ At59 e m a P lv w i s used acc v)) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have dl := h.d_lt
  have hd := h.depth_lt c
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a128 : u.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c.rsp]; rfl
  have a88 : u.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 200) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 497 b497 l_b497 u rip
    (b497_straight u c.live e.link text (by rw [a128]; exact ta 128 (by omega)) (by rw [a88]; exact ta 88 (by omega)))
    (plain_of _ (by decide)) (by
      rw [b497_access u c.live, a128, a88, c.r12]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 128 j (by omega) hj
      · rw [nv_add, show (0x28 : Val).toNat = 40 from rfl, ← BitVec.ofNat_add]
        exact safe_r (Or.inr (h.scr_w _ (by omega) (by omega)))
      · left; exact h.stk 88 j (by omega) hj)
    (fun x hx => by rw [b497_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rax1, rest⟩ := b497_facts u c.live
  generalize hs1 : runBlock b497 u = v at p1 l1 rip1 mem1 fl1 rax1 rest
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 128) 0 = M1
  have dpR : M1.readSize .q (u.regs.get .r12 + 0x28) = nv (refL m a i s).depth := by
    rw [← hM1, c.r12, nv_add, show (0x28 : Val).toNat = 40 from rfl,
      h.off_store 128 (by omega) _ _ (by omega) (fun j hj => h.writable_not_stack (h.scr_w _ (by omega) (by omega))),
      lv_word, (lv_fields c.st).2.2.1]
  have mv : v.mem = M1.writeSize .q (SP e + BitVec.ofNat 64 88) (nv (refL m a i s).depth) := by
    rw [mem1, a128, a88, hM1, dpR]
  have raxv : v.regs.get .rax = nv (refL m a i s).depth := by rw [rax1, a128, hM1, dpR]
  have c1 : Cr e m a P lv w i s used acc {u with mem := M1} := by
    rw [← hM1]; exact h.cr_store hb hbig c 128 (by omega) (by omega) _ c.live c.df (fun _ _ => rfl) rfl
  have c2 : Cr e m a P lv w i s used acc v :=
    h.cr_store hb hbig c1 88 (by omega) (by omega) _ l1 (by rw [fl1, df_sub]; exact c.df)
      (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mv
  have fs (k x : Nat) (hk : k + 8 ≤ 200) (hx : x + 8 ≤ 200) (hkx : k + 8 ≤ x ∨ x + 8 ≤ k) (M : Mem) (y : Val) :=
    h.frame_store (M := M) k x hk hx hkx y
  have lvk : ∀ j < 80, v.mem.read (nv (lv + j)) = u.mem.read (nv (lv + j)) := fun j hj => by
    have wj := h.scr_w (lv + j) (by omega) (by omega)
    rw [mv, h.store_w 88 (by omega) _ _ _ wj, ← hM1, h.store_w 128 (by omega) _ _ _ wj]
  have dW : v.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth := by
    rw [mv, load_store]
  have bW : v.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv 0 := by
    rw [mv, fs 88 128 (by omega) (by omega) (by omega), ← hM1, load_store]; rfl
  have z : Cc.e.eval v.flags = decide ((refL m a i s).depth = 64) := by
    rw [fl1, a128, hM1, dpR, ssz_get_generalized_index.e_sub]
    exact decide_eq_decide.mpr (h.nv_eq_iff hd (by decide))
  have pc1 : v.rip = pcAt e.link 523 := by rw [rip1, rip, pcOf_next]
  obtain ⟨t2, g, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j523 (j523_target e.link) (by decide) (h.Cr_at c2 pc1)
  have c3 := c2.same l2 (by rw [fl2]; exact c2.df) (fun r _ => by rw [rg2]) mm2
  rw [z] at pc2
  by_cases q : (refL m a i s).depth = 64
  · rw [decide_eq_true q, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by show b497.length + 1 ≤ 5; decide, fun j hj => by rw [mm2]; exact lvk j hj, Or.inr ⟨q, c3, pc2, by rw [mm2]; exact bW⟩⟩
  · rw [decide_eq_false q, if_neg (by decide)] at pc2
    exact ⟨_, _, _, p1.append p2, by show b497.length + 1 ≤ 5; decide, fun j hj => by rw [mm2]; exact lvk j hj, Or.inl ⟨q, c3, pc2, by rw [mm2]; exact dW, by rw [mm2]; exact bW, hd, by norm_num, Or.inl ⟨rfl, rfl⟩, depth64 m a i s⟩⟩

/-- Label 37 (offsets 529 to 558): `T`, `q` and `step` of the tree loop. -/
theorem tree_entry37 (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {base TD : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At37 e m a P lv w i s used acc base TD u) :
    ∃ tr v, BPiece e m a u v tr 5 ∧ SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80 ∧
      At36 e m a P lv w i s used acc (dOf m a - used) 0 0 TD base v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have dl := h.d_lt
  have cr := c.cr
  have ul := cr.usedLe
  have text := h.inv_text cr.inv
  obtain ⟨lo', wq, we⟩ := st_fit cr.st
  have wg := LevelState.work_ge h.entry cr.st
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [cr.rsp]; rfl
  have a64 : u.regs.get .rsp + 0x40 = SP e + BitVec.ofNat 64 64 := by rw [cr.rsp]; rfl
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [cr.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 200) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 529 b529 l_b529 u c.rip
    (b529_straight u cr.live e.link text (by rw [a80]; exact ta 80 (by omega)) (by rw [a64]; exact ta 64 (by omega))
      (by rw [a72]; exact ta 72 (by omega)))
    (plain_of _ (by decide)) (by
      rw [b529_access u cr.live, a80, a64, a72]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 80 j (by omega) hj
      · left; exact h.stk 64 j (by omega) hj
      · left; exact h.stk 72 j (by omega) hj)
    (fun x hx => by rw [b529_rsp u cr.live x hx, cr.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rest⟩ := b529_facts u cr.live
  generalize hs1 : runBlock b529 u = v at p1 l1 rip1 mem1 df1 rest
  have tv : u.regs.get .rbp - u.regs.get .r14 = nv (dOf m a - used) := by
    rw [cr.rbp, cr.r14]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 80) (nv (dOf m a - used)) = M1
  have mv : v.mem = (M1.writeSize .q (SP e + BitVec.ofNat 64 64) 0).writeSize .q (SP e + BitVec.ofNat 64 72) 0 := by
    rw [mem1, a80, tv, hM1, a64, a72]
  have c1 : Cr e m a P lv w i s used acc {u with mem := M1} := by
    rw [← hM1]; exact h.cr_store hb hbig cr 80 (by omega) (by omega) _ cr.live cr.df (fun _ _ => rfl) rfl
  generalize hM2 : M1.writeSize .q (SP e + BitVec.ofNat 64 64) 0 = M2 at mv
  have c2 : Cr e m a P lv w i s used acc {u with mem := M2} := by
    rw [← hM2]; exact h.cr_store hb hbig c1 64 (by omega) (by omega) _ cr.live cr.df (fun _ _ => rfl) rfl
  have c3 : Cr e m a P lv w i s used acc v :=
    h.cr_store hb hbig c2 72 (by omega) (by omega) _ l1 (by rw [df1]; exact cr.df)
      (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mv
  have fs (k x : Nat) (hk : k + 8 ≤ 200) (hx : x + 8 ≤ 200) (hkx : k + 8 ≤ x ∨ x + 8 ≤ k) (M : Mem) (y : Val) :=
    h.frame_store (M := M) k x hk hx hkx y
  have lvk : ∀ j < 80, v.mem.read (nv (lv + j)) = u.mem.read (nv (lv + j)) := fun j hj => by
    have wj := h.scr_w (lv + j) (by omega) (by omega)
    rw [mv, h.store_w 72 (by omega) _ _ _ wj, ← hM2, h.store_w 64 (by omega) _ _ _ wj, ← hM1,
      h.store_w 80 (by omega) _ _ _ wj]
  refine ⟨_, v, p1, lvk, ⟨by simpa using c3, by rw [rip1, c.rip, pcOf_next], ?_, ?_, ?_, ?_, ?_, rfl, Nat.zero_le _,
    Nat.zero_le _, by simp, c.df, c.bf, c.ok, c.tdl⟩⟩
  · rw [mv, fs 72 80 (by omega) (by omega) (by omega), ← hM2, fs 64 80 (by omega) (by omega) (by omega), ← hM1,
      load_store]
  · rw [mv, fs 72 88 (by omega) (by omega) (by omega), ← hM2, fs 64 88 (by omega) (by omega) (by omega), ← hM1,
      fs 80 88 (by omega) (by omega) (by omega)]; exact c.dW
  · rw [mv, fs 72 128 (by omega) (by omega) (by omega), ← hM2, fs 64 128 (by omega) (by omega) (by omega), ← hM1,
      fs 80 128 (by omega) (by omega) (by omega)]; exact c.bW
  · rw [mv, fs 72 64 (by omega) (by omega) (by omega), ← hM2, load_store]; rfl
  · rw [mv, load_store]; rfl


/-- Label 36 when the loop ends (`step ≥ T` or `step ≥ depth`): on to label 38. -/
theorem tree_exit {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray} {T step q : Nat} {u : Cpu}
    (c : At36 e m a P lv w i s used0 acc T step q TD base u) (hn : ¬(step < T ∧ step < TD))
 :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 5 ∧ At38 e m a P lv w i s (used0 + step) acc q T TD base v := by
  have rr := h.room
  have dl := h.d_lt
  have hd := c.df
  have text := h.inv_text c.cr.inv
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have hT := c.hT
  have sT := c.sT
  have qlt : q < 2 ^ 64 := Nat.lt_of_lt_of_le c.qlt (Nat.pow_le_pow_right (by decide) (by omega))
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
  have ae1 : Cc.ae.eval v1.flags = decide (T ≤ step) := by
    rw [fl1, a72, a80, c.sW, c.tW, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (x := step) (by omega),
      toNat_ofNat_lt (x := T) (by omega)]
  obtain ⟨t2, v2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j568 (j568_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  have c2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  have mk (x : Cpu) (cx : Cr e m a P lv w i s (used0 + step) acc x) (mx : x.mem = u.mem)
      (px : x.rip = pcAt e.link 780) : At38 e m a P lv w i s (used0 + step) acc q T TD base x :=
    ⟨cx, px, by rw [mx]; exact c.qW, by rw [mx]; exact c.tW, by rw [mx]; exact c.dW, by rw [mx]; exact c.bW, qlt, by omega, hd, c.bf⟩
  rw [ae1] at pc2
  by_cases q1 : T ≤ step
  · rw [decide_eq_true q1, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by show b558.length + 1 ≤ 5; decide, mk v2 c2 (by rw [mm2, mem1]) pc2⟩
  rw [decide_eq_false q1, if_neg (by decide)] at pc2
  have hdS : TD ≤ step := by omega
  -- b574
  obtain ⟨t3, v3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpR_piece l_b574 (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 88 k (by omega) hk)
  have c3 : Cr e m a P lv w i s (used0 + step) acc v3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have ae3 : Cc.ae.eval v3.flags = true := by
    rw [fl3, ssz_get_generalized_index.ae_sub, rg2, rax1, mm2, mem1, c1.rsp, a72]
    rw [show SP e + (0x58 : Val) = SP e + BitVec.ofNat 64 88 from rfl, c.sW, c.dW,
      toNat_ofNat_lt (x := step) (by omega), toNat_ofNat_lt hd]
    exact decide_eq_true hdS
  obtain ⟨t4, v4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j579 (j579_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  rw [ae3, if_pos rfl] at pc4
  have c4 := c3.same l4 (by rw [fl4]; exact c3.df) (fun g _ => by rw [rg4]) mm4
  exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by show b558.length + 1 + 1 + 1 ≤ 5; decide,
    mk v4 c4 (by rw [mm4, mm3, mm2, mem1]) pc4⟩

end Setup

end Ssz.X86_64.ssz_build_proof
