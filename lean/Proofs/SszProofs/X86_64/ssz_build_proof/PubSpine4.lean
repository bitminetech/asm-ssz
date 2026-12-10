import SszProofs.X86_64.ssz_build_proof.PubSpine3

/-! The spine of `ssz_build_proof` for both runs, part 4: the left turn (`Pr.spine_left`) and the start
of the spine (`Pr.spine_init`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of mixMem)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offsets 1042 to 529 (pass 0) or to 1060 / 1096 (pass 1): the checks of a left turn. -/
theorem sleft_pre_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : Cpu}
    (hP : P ≤ 1) (c : Sp e m a P lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1042)
    (hlt : lw < (refL m a i s).count) :
    ∃ tr v n, BPiece e m a u v tr n ∧ v.mem = u.mem ∧ PT e u v tr n [⟨false, SP e + 0x38, 8⟩] [] ∧
      ((P = 0 ∧ n = 1 + 1 ∧ ∀ acc', At37 e m a P lv w i s (used + 1) acc' lo d v) ∨
       (P = 1 ∧ n = 1 + 1 + 1 + 1 ∧ d < 64 ∧ v.rip = pcAt e.link 1096 ∧ Sp e m a 1 lv w i s used acc lw lo d v) ∨
       (P = 1 ∧ n = 1 + 1 + 1 + 1 ∧ ¬ d < 64 ∧ v.rip = pcAt e.link 1060 ∧ Sp e m a 1 lv w i s used acc lw lo d v)) := by
  obtain ⟨hlo, k, hk32, hdk, hlok⟩ := c.rel1 hlt
  obtain ⟨t1, g1, p1, a1, rg1, mm1, fl1e, fl1n⟩ := h.pass_cmp hP l_b1042 (h.Sp_at c rip) c.pass
  have X1 := h.pass_pt l_b1042 (h.Sp_at c rip) p1
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j1048 (j1048_target e.link) (by decide) a1
  have X2 := h.jcc_pt l_j1048 a1 p2
  have c2 : Sp e m a P lv w i s used acc lw lo d g2 :=
    c.same l2 (by rw [fl2]; exact a1.df) (by rw [rg2, rg1]) (by rw [mm2, mm1])
  rw [fl1e] at pc2
  have dW2 : g2.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d := c2.dW
  have bW2 : g2.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lo := by rw [c2.loW, hlo]
  have XX : PT e u g2 _ 2 [⟨false, SP e + 0x38, 8⟩] [] := (X1.append X2).congr rfl rfl (by simp) (by simp)
  by_cases hP0 : P = 0
  · rw [decide_eq_true hP0, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by rw [mm2, mm1], XX, Or.inl ⟨hP0, rfl, fun acc' =>
      mk37 (c2.cr acc' (fun h1 => absurd (hP0.symm.trans h1) (by decide))
        (fun h1 => absurd (hP0.symm.trans h1) (by decide))) pc2 dW2 bW2 ⟨k, hk32, hdk, hlok⟩ c.hd⟩⟩
  have hP1 : P = 1 := by omega
  subst hP1
  rw [decide_eq_false hP0, if_neg (by decide)] at pc2
  obtain ⟨t3, g3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpRI_piece l_b1054' (h.Sp_at c2 pc2)
  have a3 : At e 1058 g3 := ⟨l3, by rw [mm3]; exact h.inv_text c2.inv, by rw [fl3, df_sub]; exact c2.df, pc3,
    by rw [rg3]; exact c2.rsp, by rw [mm3]; exact c2.inv.saved⟩
  have X3 := h.pt1 l_b1054' p3 (h.Sp_at c2 pc2).rip (h.Sp_at c2 pc2).live (h.Sp_at c2 pc2).text rfl rfl (A := [])
    (by simp [accessOf_binRegImm])
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j1058 (j1058_target e.link) (by decide) a3
  have X4 := h.jcc_pt l_j1058 a3 p4
  have c4 : Sp e m a 1 lv w i s used acc lw lo d g4 :=
    c2.same l4 (by rw [fl4, fl3, df_sub]; exact c2.df) (by rw [rg4, rg3]) (by rw [mm4, mm3])
  have bz : Cc.b.eval g3.flags = decide (d < 64) := by
    rw [fl3, ssz_get_generalized_index.b_sub, c2.rcx, toNat_ofNat_lt c2.df']
    rfl
  rw [bz] at pc4
  have XX4 : PT e u g4 _ (1 + 1 + 1 + 1) [⟨false, SP e + 0x38, 8⟩] [] :=
    (((X1.append X2).append X3).append X4).congr rfl rfl (by simp) (by simp)
  have m4 : g4.mem = u.mem := by rw [mm4, mm3, mm2, mm1]
  by_cases hd : d < 64
  · rw [decide_eq_true hd, if_pos rfl] at pc4
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, m4, XX4, Or.inr (Or.inl ⟨rfl, rfl, hd, pc4, c4⟩)⟩
  · rw [decide_eq_false hd, if_neg (by decide)] at pc4
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, m4, XX4, Or.inr (Or.inr ⟨rfl, rfl, hd, pc4, c4⟩)⟩

theorem left_args_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a 1 lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1096)
    (hlo : lw = lo) (hk : ∃ k, k ≤ 31 ∧ d = 2 * k ∧ lo = spineLo k) :
    ∃ tr v, BPiece e m a u v tr 8 ∧ LvK lv u v ∧
      AtP e m a lv w i s used acc (lo + 2 ^ d) (d + 2) 1132 v ∧
      (∀ k, k + 8 ≤ 200 → 48 ≤ k → v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k)) ∧
      PT e u v tr 8 [⟨false, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 32, 8⟩,
        ⟨true, SP e + BitVec.ofNat 64 40, 8⟩] [] := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨k, hk31, hdk, hlok⟩ := hk
  have rr := h.room
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a20 : u.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1096 b1096 l_b1096 u rip
    (leftB_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [leftB_access u c.live, a20, a28, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 128 j (by omega) hj
      · left; exact h.stk 32 j (by omega) hj
      · left; exact h.stk 40 j (by omega) hj)
    (fun x hx => by rw [leftB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  have X1 := h.blk_pt l_b1096 p1 rip (leftB_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))) (plain_of _ (by decide))
    (A := [⟨false, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 32, 8⟩, ⟨true, SP e + BitVec.ofNat 64 40, 8⟩])
    (by rw [leftB_access u c.live, a20, a28, a80])
  obtain ⟨l1, rip1, mem1, df1, rdi', rsi', rdx', rcx', rest⟩ := leftB_facts u c.live
  generalize hs1 : runBlock b1096 u = v at p1 X1 l1 rip1 mem1 df1 rdi' rsi' rdx' rcx' rest
  have g (r : GPR) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) : v.regs.get r = u.regs.get r :=
    rest r n1 n2 n3 n4
  have dlt : d < 64 := by omega
  have p2d : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) dlt
  have sp1 : spineLo (k + 1) = lo + 2 ^ d := by
    rw [spineLo_succ, ← hlok, hdk, pow_two_mul]
  have lo1 : lo + 2 ^ d < 2 ^ 64 := by rw [← sp1]; exact spineLo_lt64 _ (by omega)
  have lw64 : lw < 2 ^ 64 := c.lf
  have valX : u.regs.get .rdx + u.mem.readSize .q (u.regs.get .rsp + 0x80) = nv (lo + 2 ^ d) := by
    rw [c.rdx, one_shl_val d dlt, a80, c.loW, hlo, ← BitVec.ofNat_add, Nat.add_comm]
  have valY : u.regs.get .rcx + 2 = nv (d + 2) := by
    rw [c.rcx]; exact (BitVec.ofNat_add d 2).symm
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 32) (nv (lo + 2 ^ d)) = M1
  have mv : v.mem = M1.writeSize .q (SP e + BitVec.ofNat 64 40) (nv (d + 2)) := by
    rw [mem1, a20, a28, valX, valY, hM1]
  have outW : ∀ p, writable m a p → v.mem.read p = u.mem.read p := fun p wp => by
    have ns := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    rw [mv, h.sp_add 40 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega), ← hM1, h.sp_add 32 (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
  have inv1 : Inv e m a v.mem := by
    rw [mv, ← hM1]; exact h.inv_store (h.inv_store c.inv hb 32 (by omega) _) hb 40 (by omega) _
  have fw (k : Nat) (hk : k + 8 ≤ 200) (h1 : k + 8 ≤ 32 ∨ 48 ≤ k) :
      v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [mv, h.frame_store 40 k (by omega) hk (by omega), ← hM1, h.frame_store 32 k (by omega) hk (by omega)]
  have bns (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (y + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  have hw (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : v.mem.readSize .q (nv y) = u.mem.readSize .q (nv y) := by
    rw [mv, h.off_store 40 (by omega) _ _ (by omega) (bns y hy), ← hM1, h.off_store 32 (by omega) _ _ (by omega) (bns y hy)]
  have rg32 : nv (rgN e) = SP e + BitVec.ofNat 64 32 := (h.sp_add 32 (by omega)).symm
  have rg40 : nv (rgN e + 8) = SP e + BitVec.ofNat 64 40 := by
    rw [h.sp_add 40 (by omega)]
  have ge (r : GPR) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) :
      v.regs.get r = u.regs.get r := g r n1 n2 n3 n4
  have dp64 : d + 2 ≤ 64 := by omega
  have sps : Ssz.Contract.L0.SpineStart (lo + 2 ^ d) (d + 2) := ⟨k + 1, by omega, by omega, by rw [← sp1]⟩
  have hdp := c.hd
  refine ⟨_, v, p1, fun j hj => outW _ (h.scr_w _ (by omega) (by omega)), ⟨⟨l1, by rw [df1]; exact c.df, by rw [rip1, rip, pcOf_next],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    inv1, by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans (c.head rfl).1, (hw _ ⟨by omega, by omega⟩).trans (c.head rfl).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    c.usedLt, c.len rfl,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len rfl]; have := c.usedLt; omega) (c.nodes rfl),
    hbig, by rw [rdi', c.rbx], by rw [rsi', c.r12], by rw [rdx', a20, rg32], by rw [rcx', c.r13],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide), c.r8], ?_, ?_, lo1, by rw [hdp]; unfold depthSpine; exact dp64,
    Or.inr ⟨hdp, k + 1, by omega, by omega, by omega,
      by rw [show d + 2 = 2 * (k + 1) by omega, pow_two_mul, spineLo_succ (k + 1)]; omega,
      by rw [sp1, Nat.sub_self]; simp⟩⟩, hdp, sps⟩, fun k hk h1 => fw k hk (Or.inr h1), X1.congr rfl (rfl : b1096.length = 8) rfl rfl⟩
  · rw [rg32, mv, h.frame_store 40 32 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [rg40, mv, load_store]


theorem left_zero_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a 1 lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1060) :
    ∃ tr v, BPiece e m a u v tr 4 ∧ v.rip = pcAt e.link 1091 ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [zeroNode]) v ∧
      (∀ k, k + 8 ≤ 200 → v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k)) ∧
      LvK lv u v ∧
      PT e u v tr 4 [⟨true, nv (nodeAt m a used) + 0, 8⟩, ⟨true, nv (nodeAt m a used) + 8, 8⟩,
        ⟨true, nv (nodeAt m a used) + 0x10, 8⟩, ⟨true, nv (nodeAt m a used) + 0x18, 8⟩] [] := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  have text := h.inv_text c.inv
  have ul := c.usedLt
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  generalize hA : nodeAt m a used = A
  have hn : A = a.branch + 24 + 32 * (dOf m a - 1 - used) := by rw [← hA]
  have oLo : a.branch + 24 ≤ A := by omega
  have oHi : A + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - used) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have r8v : u.regs.get .r8 = nv A := by rw [c.r8, hA]
  have wB : ∀ t < 32, writable m a (nv (A + t)) := fun t ht =>
    Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  have ta (o : Nat) (ho : o + 8 ≤ 32) : TextApart e.link (nv A + BitVec.ofNat 64 o) := by
    rw [← BitVec.ofNat_add]
    exact h.textApart_writable _ (by omega) (fun t ht => by rw [Nat.add_assoc]; exact wB _ (by omega))
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1060 b1060 l_b1060 u rip
    (zeroB_straight u c.live e.link text (by rw [r8v]; exact ta 0 (by omega)) (by rw [r8v]; exact ta 8 (by omega))
      (by rw [r8v]; exact ta 16 (by omega)) (by rw [r8v]; exact ta 24 (by omega)))
    (plain_of _ (by decide)) (by
      rw [zeroB_access u c.live, r8v]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · rw [add0, ← BitVec.ofNat_add]; exact safe_w (wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 8 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 16 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 24 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega)))
    (fun x hx => by rw [zeroB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  have X1 := h.blk_pt l_b1060 p1 rip
    (zeroB_straight u c.live e.link text (by rw [r8v]; exact ta 0 (by omega)) (by rw [r8v]; exact ta 8 (by omega))
      (by rw [r8v]; exact ta 16 (by omega)) (by rw [r8v]; exact ta 24 (by omega)))
    (plain_of _ (by decide))
    (A := [⟨true, nv A + 0, 8⟩, ⟨true, nv A + 8, 8⟩,
      ⟨true, nv A + 0x10, 8⟩, ⟨true, nv A + 0x18, 8⟩])
    (by rw [zeroB_access u c.live, r8v])
  obtain ⟨l1, rip1, mem1, fl1, rg1⟩ := zeroB_facts u c.live
  generalize hs1 : runBlock b1060 u = v at p1 X1 l1 rip1 mem1 fl1 rg1
  have mv : v.mem = mixMem u.mem A 0 := by
    rw [mem1, r8v, add0, ofNat_add_lit, ofNat_add_lit, ofNat_add_lit]
    rfl
  have sm : SameOff (fun p => Within A 32 p) u.mem v.mem := by rw [mv]; exact mix_same _ _ _ (by omega)
  have smS : SameOff (SubMod e m a A) u.mem v.mem := sm.mono (fun p q => Or.inr (Or.inl q))
  have root : rootAt (fun p => v.mem.read p) A = zeroNode := by
    rw [mv, ssz_level_root.mixMem_root _ _ _ (by omega) (by decide), mixinBytes_zero]
  have offA : ∀ x n, a.scratch ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) x n := fun x n lo hi t ht =>
    sm _ (fun q => by
      have q' : Within A 32 (nv (x + t)) := q
      unfold Within at q'; rw [toNat_ofNat_lt (by omega)] at q'
      unfold Apart at apBS; omega)
  have g (r : GPR) : v.regs.get r = u.regs.get r := by rw [rg1]
  refine ⟨_, v, p1, by rw [rip1, rip, pcOf_next], ⟨l1, by rw [fl1]; exact c.df,
    by rw [g]; exact c.rsp, by rw [g]; exact c.rbx, by rw [g]; exact c.rbp, by rw [g]; exact c.r15,
    by rw [g]; exact c.r12, by rw [g]; exact c.r13, by rw [g]; exact c.r14, h.inv_sub hb A oLo oHi c.inv smS,
    by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sub_word hb A oLo oHi smS 56 (by omega)]; exact c.pass,
    fun _ => ⟨(h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).1,
      (h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).2⟩,
    state_same c.st (offA lv 80 (by omega) (by omega)) (offA w 8 (by omega) (by omega)),
    by omega, fun _ => by simp [c.len rfl],
    fun _ => h.sub_written hb ul hbig (by rw [hA]; exact smS) (c.len rfl) (c.nodes rfl) _ (by rw [hA]; exact root)⟩,
    fun k hk => h.sub_word hb A oLo oHi smS k hk, LvK.of_sb (offA lv 80 (by omega) (by omega)),
    X1.congr rfl (rfl : b1060.length = 4) rfl rfl⟩


/-- Label 59 (offset 958) as an exact piece. -/
theorem spine_init_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At59 e m a P lv w i s used acc u) (hd : (refL m a i s).depth = depthSpine) :
    ∃ tr v, BPiece e m a u v tr 1 ∧ SpIn e m a P lv w i s used acc 0 0 0 v ∧ LvK lv u v ∧
      PT e u v tr 1 [⟨true, SP e + BitVec.ofNat 64 88, 8⟩] [] := by
  obtain ⟨t1, g, p1, l1, pc1, mem1, fl1, rg1⟩ := h.stI_piece (disp := 0x58) (imm := 0) (o := 88) rfl (by omega) l_b958'
    (h.Cr_at c.cr c.rip)
  have X1 := h.pt1 l_b958' p1 c.rip c.cr.live (h.Cr_at c.cr c.rip).text rfl rfl (A := [⟨true, SP e + BitVec.ofNat 64 88, 8⟩])
    (by rw [accessOf_storeImm, c.cr.rsp]; rfl)
  have cr1 : Cr e m a P lv w i s used acc g :=
    h.cr_fstore hb hbig c.cr l1 (by rw [fl1]; exact c.cr.df) (fun g' _ => by rw [rg1]) 88 (Or.inl (by omega))
      (Or.inl (by omega)) _ mem1
  obtain ⟨i1, o1, f1, b1, e1⟩ := h.fstore hb c.cr.inv 88 (Or.inl (by omega)) 0
  exact ⟨_, g, p1, ⟨cr1, pc1, by rw [mem1, f1 128 (by omega) (by omega)]; exact c.bW,
    by rw [mem1, e1]; rfl, hd, by decide, by decide, Or.inl ⟨rfl, 0, by omega, rfl, by simp [spineLo]⟩⟩,
    h.lvK_store hb c.cr 88 (Or.inl (by omega)) 0 mem1, X1⟩

end Setup


section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- **The left turn of a spine** in both runs, offsets 1042 to 529. -/
theorem Pr.spine_left (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {lw lo d : Nat} {u₁ u₂ : Cpu} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (lvb : LvB lv u₁ u₂) (c₁ : Sp e₁ m₁ a P lv w i s used acc₁ lw lo d u₁)
    (c₂ : Sp e₂ m₂ a P lv w i s used acc₂ lw lo d u₂) (rip₁ : u₁.rip = pcAt e₁.link 1042)
    (rip₂ : u₂.rip = pcAt e₂.link 1042) (hlt : lw < (refL m₁ a i s).count) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      At37 e₁ m₁ a P lv w i s (used + 1)
        (acc₁ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (lo + 2 ^ d) (d + 2)]) lo d v₁ ∧
      At37 e₂ m₂ a P lv w i s (used + 1)
        (acc₂ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (lo + 2 ^ d) (d + 2)]) lo d v₂ := by
  have rl := pr.refL_same sa
  have hlt₂ : lw < (refL m₂ a i s).count := by rw [rl]; exact hlt
  obtain ⟨hlo, k, hk32, hdk, hlok⟩ := c₁.rel1 hlt
  obtain ⟨t₁, g₁, n₁, p₁, mm₁, X₁, k₁⟩ := pr.h₁.sleft_pre_pt hP c₁ rip₁ hlt
  obtain ⟨t₂, g₂, n₂, p₂, mm₂, X₂, k₂⟩ := pr.h₂.sleft_pre_pt hP c₂ rip₂ hlt₂
  have lv1 : LvB lv g₁ g₂ := lvb.keep (LvK.of_mem mm₁) (LvK.of_mem mm₂)
  rcases k₁ with ⟨q₁, N₁, s₁⟩ | ⟨q₁, N₁, hd₁, r₁, s₁⟩ | ⟨q₁, N₁, hd₁, r₁, s₁⟩ <;>
    rcases k₂ with ⟨q₂, N₂, s₂⟩ | ⟨q₂, N₂, hd₂, r₂, s₂⟩ | ⟨q₂, N₂, hd₂, r₂, s₂⟩
  all_goals first | (exfalso; omega) | skip
  · exact ⟨g₁, g₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl (N₂.trans N₁.symm) (by rw [pr.sp_eq]) rfl), lv1, s₁ _, s₂ _⟩
  · have T1 := BTwo.of_pt (m₁ := m₁) (m₂ := m₂) (a := a) pr.E X₁
      (X₂.congr rfl (N₂.trans N₁.symm) (by rw [pr.sp_eq]) rfl)
    subst q₁
    have hb1 := hbig₁ rfl
    have hb2 := hbig₂ rfl
    have hk31 : k ≤ 31 := by omega
    obtain ⟨tA₁, vA₁, pA₁, KA₁, aA₁, fwA₁, XA₁⟩ := pr.h₁.left_args_pt hb₁ hb1 s₁ r₁ hlo ⟨k, hk31, hdk, hlok⟩
    obtain ⟨tA₂, vA₂, pA₂, KA₂, aA₂, fwA₂, XA₂⟩ := pr.h₂.left_args_pt hb₂ hb2 s₂ r₂ hlo ⟨k, hk31, hdk, hlok⟩
    have T2 := BTwo.of_pt (m₁ := m₁) (m₂ := m₂) (a := a) pr.E XA₁ (XA₂.congr rfl rfl (by rw [pr.sp_eq]) rfl)
    have lv2 := lv1.keep KA₁ KA₂
    obtain ⟨f₁, f₂, T3, cr₁, cr₂, rp₁, rp₂, sm₁, sm₂, lv3⟩ := pr.call_prog hb₁ hb₂ (d := 0xfffffffffffff68f)
      (d' := 0xfffffffffffffd9b) l_c1132 c1132_target l_j1137 (by decide) sa lv2 aA₁ aA₂
    obtain ⟨j₁, j₂, T4, d₁, d₂, rj₁, rj₂, mj₁, mj₂⟩ := pr.jmp_cr l_j1137 j1137_target (by decide) cr₁ cr₂ rp₁ rp₂
    have fwf₁ : ∀ k', k' + 8 ≤ 200 → 48 ≤ k' → j₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k') =
        g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k') := fun k' hk' h' => by
      rw [pr.h₁.fw_sub hb₁ hb1 aA₁.at_.kLt sm₁ mj₁ k' hk', fwA₁ k' hk' h']
    have fwf₂ : ∀ k', k' + 8 ≤ 200 → 48 ≤ k' → j₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k') =
        g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k') := fun k' hk' h' => by
      rw [pr.h₂.fw_sub hb₂ hb2 aA₂.at_.kLt (by rw [pr.nodeAt_same]; exact sm₂) mj₂ k' hk', fwA₂ k' hk' h']
    exact ⟨j₁, j₂, ((T1.append T2).append T3).append T4, lv3.keep (LvK.of_mem mj₁) (LvK.of_mem mj₂),
      mk37 d₁ rj₁ (by rw [fwf₁ 88 (by omega) (by omega)]; exact s₁.dW)
        (by rw [fwf₁ 128 (by omega) (by omega), s₁.loW, hlo]) ⟨k, hk32, hdk, hlok⟩ c₁.hd,
      mk37 d₂ rj₂ (by rw [fwf₂ 88 (by omega) (by omega)]; exact s₂.dW)
        (by rw [fwf₂ 128 (by omega) (by omega), s₂.loW, hlo]) ⟨k, hk32, hdk, hlok⟩ c₂.hd⟩
  · have T1 := BTwo.of_pt (m₁ := m₁) (m₂ := m₂) (a := a) pr.E X₁
      (X₂.congr rfl (N₂.trans N₁.symm) (by rw [pr.sp_eq]) rfl)
    subst q₁
    have hb1 := hbig₁ rfl
    have hb2 := hbig₂ rfl
    have d64 : d = 64 := by omega
    have cl := count_lt64 c₁.st
    obtain ⟨tZ₁, vZ₁, pZ₁, rZ₁, cZ₁, fwZ₁, KZ₁, XZ₁⟩ := pr.h₁.left_zero_pt hb₁ hb1 s₁ r₁
    obtain ⟨tZ₂, vZ₂, pZ₂, rZ₂, cZ₂, fwZ₂, KZ₂, XZ₂⟩ := pr.h₂.left_zero_pt hb₂ hb2 s₂ r₂
    rw [pr.nodeAt_same] at XZ₂
    have T2 := BTwo.of_pt (m₁ := m₁) (m₂ := m₂) (a := a) pr.E XZ₁ XZ₂
    have lv2 := lv1.keep KZ₁ KZ₂
    obtain ⟨j₁, j₂, T3, d₁, d₂, rj₁, rj₂, mj₁, mj₂⟩ := pr.jmp_cr l_j1091 j1091_target (by decide) cZ₁ cZ₂ rZ₁ rZ₂
    have zr : proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (lo + 2 ^ d) (d + 2) = zeroNode := by
      rw [d64]; exact spineRoot_zero _ _ _ _ cl
    rw [zr]
    exact ⟨j₁, j₂, (T1.append T2).append T3, lv2.keep (LvK.of_mem mj₁) (LvK.of_mem mj₂),
      mk37 d₁ rj₁ (by rw [mj₁, fwZ₁ 88 (by omega)]; exact s₁.dW) (by rw [mj₁, fwZ₁ 128 (by omega), s₁.loW, hlo])
        ⟨k, hk32, hdk, hlok⟩ c₁.hd,
      mk37 d₂ rj₂ (by rw [mj₂, fwZ₂ 88 (by omega)]; exact s₂.dW) (by rw [mj₂, fwZ₂ 128 (by omega), s₂.loW, hlo])
        ⟨k, hk32, hdk, hlok⟩ c₂.hd⟩

/-- Label 59 in both runs. -/
theorem Pr.spine_init (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (lvb : LvB lv u₁ u₂) (c₁ : At59 e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : At59 e₂ m₂ a P lv w i s used acc₂ u₂)
    (hd : (refL m₁ a i s).depth = depthSpine) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      SpIn e₁ m₁ a P lv w i s used acc₁ 0 0 0 v₁ ∧ SpIn e₂ m₂ a P lv w i s used acc₂ 0 0 0 v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, p₁, s₁, K₁, X₁⟩ := pr.h₁.spine_init_pt hb₁ hbig₁ c₁ hd
  obtain ⟨t₂, v₂, p₂, s₂, K₂, X₂⟩ := pr.h₂.spine_init_pt hb₂ hbig₂ c₂ (by rw [rl]; exact hd)
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), lvb.keep K₁ K₂, s₁, s₂⟩

end

end Ssz.X86_64.ssz_build_proof
