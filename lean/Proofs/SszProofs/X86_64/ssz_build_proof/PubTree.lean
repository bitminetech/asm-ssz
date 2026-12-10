import SszProofs.X86_64.ssz_build_proof.PubMix

/-! The tree loop of `ssz_build_proof` for both runs, the parts without a callee call: label 35 to
label 36 (`tree_entry_pt`, `Pr.tree_entry`) and label 36 to label 38 (`tree_exit_pt`,
`Pr.tree_exit`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The accesses of `treeB`. -/
def treeAcc (e : Env) (lv : Nat) : List DataAccess :=
  [⟨true, SP e + 0x50, 8⟩, ⟨false, nv lv + 0x28, 8⟩, ⟨true, SP e + 0x58, 8⟩, ⟨true, SP e + 0x40, 8⟩,
    ⟨true, SP e + 0x48, 8⟩]

/-- Accesses of `b497`. -/
def accEntry (e : Env) (lv : Nat) : List DataAccess :=
  [⟨true, SP e + 0x80, 8⟩, ⟨false, nv lv + 0x28, 8⟩, ⟨true, SP e + 0x58, 8⟩]

/-- Label 35 (offsets 497 to 529 or 958) as an exact piece. -/
theorem tree_entry35_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 497) :
    ∃ tr v, PT e u v tr 5 (accEntry e lv) [] ∧ LvK lv u v ∧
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
  obtain ⟨t1, X1⟩ := pt_block e 497 b497 l_b497 u rip
    (b497_straight u c.live e.link text (by rw [a128]; exact ta 128 (by omega)) (by rw [a88]; exact ta 88 (by omega)))
    (plain_of _ (by decide))
  obtain ⟨l1, rip1, mem1, fl1, rax1, rest⟩ := b497_facts u c.live
  generalize hs1 : runBlock b497 u = v at X1 l1 rip1 mem1 fl1 rax1 rest
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 128) 0 = M1
  have dpR : M1.readSize .q (u.regs.get .r12 + 0x28) = nv (refL m a i s).depth := by
    rw [← hM1, c.r12, nv_add, show (0x28 : Val).toNat = 40 from rfl,
      h.off_store 128 (by omega) _ _ (by omega) (fun j hj => h.writable_not_stack (h.scr_w _ (by omega) (by omega))),
      lv_word, (lv_fields c.st).2.2.1]
  have mv : v.mem = M1.writeSize .q (SP e + BitVec.ofNat 64 88) (nv (refL m a i s).depth) := by
    rw [mem1, a128, a88, hM1, dpR]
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
  have Q2 := h.jcc_pt l_j523 (h.Cr_at c2 pc1) p2
  have c3 := c2.same l2 (by rw [fl2]; exact c2.df) (fun r _ => by rw [rg2]) mm2
  have qq : PT e u g _ 5 (accEntry e lv) [] := (X1.congr rfl (rfl : b497.length = 4) (by
    rw [b497_access u c.live, c.rsp, c.r12]) rfl).append Q2 |>.congr rfl rfl (by simp only [List.append_nil]; rfl) rfl
  have kk : LvK lv u g := (fun j hj => by rw [mm2]; exact lvk j hj)
  rw [z] at pc2
  by_cases q : (refL m a i s).depth = 64
  · rw [decide_eq_true q, if_pos rfl] at pc2
    exact ⟨_, g, qq, kk, Or.inr ⟨q, c3, pc2, by rw [mm2]; exact bW⟩⟩
  · rw [decide_eq_false q, if_neg (by decide)] at pc2
    exact ⟨_, g, qq, kk, Or.inl ⟨q, c3, pc2, by rw [mm2]; exact dW, by rw [mm2]; exact bW, hd, by norm_num, Or.inl ⟨rfl, rfl⟩, depth64 m a i s⟩⟩

/-- Accesses of `b529`. -/
def accEntry37 (e : Env) : List DataAccess :=
  [⟨true, SP e + 0x50, 8⟩, ⟨true, SP e + 0x40, 8⟩, ⟨true, SP e + 0x48, 8⟩]

/-- Label 37 (offsets 529 to 558) as an exact piece. -/
theorem tree_entry37_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray}
    {base TD : Nat} {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At37 e m a P lv w i s used acc base TD u) :
    ∃ tr v, At36 e m a P lv w i s used acc (dOf m a - used) 0 0 TD base v ∧
      PT e u v tr 5 (accEntry37 e) [] ∧ LvK lv u v := by
  obtain ⟨tr, v, p, kb, a36⟩ := h.tree_entry37 hb hbig c
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have text := h.inv_text c.cr.inv
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have a64 : u.regs.get .rsp + 0x40 = SP e + BitVec.ofNat 64 64 := by rw [c.cr.rsp]; rfl
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 200) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t, X⟩ := pt_block e 529 b529 l_b529 u c.rip
    (b529_straight u c.cr.live e.link text (by rw [a80]; exact ta 80 (by omega)) (by rw [a64]; exact ta 64 (by omega))
      (by rw [a72]; exact ta 72 (by omega)))
    (plain_of _ (by decide))
  have q := p.pt (X.congr rfl (rfl : b529.length = 5) rfl rfl)
  refine ⟨tr, v, a36, q.congr rfl rfl ?_ rfl, LvK.of_sb kb⟩
  rw [b529_access u c.cr.live, c.cr.rsp]
  rfl

/-- Steps of label 36 when the loop ends. -/
abbrev nTX (T step : Nat) : Nat := if T ≤ step then 3 else 5

/-- Accesses of label 36 when the loop ends. -/
def accTX (e : Env) (T step : Nat) : List DataAccess :=
  ⟨false, SP e + 0x48, 8⟩ :: ⟨false, SP e + 0x50, 8⟩ :: (if T ≤ step then [] else [⟨false, SP e + 0x58, 8⟩])

/-- Label 36 when the loop ends, as an exact piece (copy of `tree_exit` with exact lengths). -/
theorem tree_exit_pt {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray} {T step q TD base : Nat} {u : Cpu}
    (c : At36 e m a P lv w i s used0 acc T step q TD base u) (hn : ¬(step < T ∧ step < TD)) :
    ∃ tr v, At38 e m a P lv w i s (used0 + step) acc q T TD base v ∧ PT e u v tr (nTX T step) (accTX e T step) [] ∧
      LvK lv u v := by
  have rr := h.room
  have dl := h.d_lt
  have hd := c.df
  have text := h.inv_text c.cr.inv
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have hT := c.hT
  have sT := c.sT
  have qlt : q < 2 ^ 64 := Nat.lt_of_lt_of_le c.qlt (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t1, X1⟩ := pt_block e 558 b558 l_b558 u c.rip (cmpT_straight u c.cr.live e.link text)
    (plain_of _ (by decide))
  obtain ⟨l1, rip1, mem1, df1, fl1, rax1, rest⟩ := cmpT_facts u c.cr.live
  generalize hs1 : runBlock b558 u = v1 at X1 l1 rip1 mem1 df1 fl1 rax1 rest
  have c1 : Cr e m a P lv w i s (used0 + step) acc v1 := c.cr.same l1 (by rw [df1]; exact c.cr.df)
    (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem1
  have pc1 : v1.rip = pcAt e.link 568 := by rw [rip1, c.rip, pcOf_next]
  have ae1 : Cc.ae.eval v1.flags = decide (T ≤ step) := by
    rw [fl1, a72, a80, c.sW, c.tW, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (x := step) (by omega),
      toNat_ofNat_lt (x := T) (by omega)]
  obtain ⟨t2, v2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j568 (j568_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  have Q2 := h.jcc_pt l_j568 (h.Cr_at c1 pc1) p2
  have c2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  have mk (x : Cpu) (cx : Cr e m a P lv w i s (used0 + step) acc x) (mx : x.mem = u.mem)
      (px : x.rip = pcAt e.link 780) : At38 e m a P lv w i s (used0 + step) acc q T TD base x :=
    ⟨cx, px, by rw [mx]; exact c.qW, by rw [mx]; exact c.tW, by rw [mx]; exact c.dW, by rw [mx]; exact c.bW, qlt, by omega, hd, c.bf⟩
  have A1 : accessList (observe u b558) = [⟨false, SP e + 0x48, 8⟩, ⟨false, SP e + 0x50, 8⟩] := by
    rw [cmpT_access u c.cr.live, c.cr.rsp]
  rw [ae1] at pc2
  by_cases q1 : T ≤ step
  · rw [decide_eq_true q1, if_pos rfl] at pc2
    refine ⟨t1 ++ t2, v2, mk v2 c2 (by rw [mm2, mem1]) pc2, ?_⟩
    rw [show nTX T step = 3 from if_pos q1]
    refine ⟨(X1.append Q2).congr rfl rfl ?_ rfl, LvK.of_mem (by rw [mm2, mem1])⟩
    simp [accTX, q1, A1]
  rw [decide_eq_false q1, if_neg (by decide)] at pc2
  have hdS : TD ≤ step := by omega
  obtain ⟨t3, v3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpR_piece l_b574 (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 88 k (by omega) hk)
  have Q3 : PT e v2 v3 t3 1 [⟨false, SP e + 0x58, 8⟩] [] := h.pt1 l_b574 p3 pc2 l2 (h.Cr_at c2 pc2).text rfl rfl
    (by simp only [b574, ssz_subtree_root.accessOf_cmpRM]; rw [c2.rsp])
  have c3 : Cr e m a P lv w i s (used0 + step) acc v3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have ae3 : Cc.ae.eval v3.flags = true := by
    rw [fl3, ssz_get_generalized_index.ae_sub, rg2, rax1, mm2, mem1, c1.rsp, a72]
    rw [show SP e + (0x58 : Val) = SP e + BitVec.ofNat 64 88 from rfl, c.sW, c.dW,
      toNat_ofNat_lt (x := step) (by omega), toNat_ofNat_lt hd]
    exact decide_eq_true hdS
  obtain ⟨t4, v4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j579 (j579_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  have Q4 := h.jcc_pt l_j579 (h.Cr_at c3 pc3) p4
  rw [ae3, if_pos rfl] at pc4
  have c4 := c3.same l4 (by rw [fl4]; exact c3.df) (fun g _ => by rw [rg4]) mm4
  refine ⟨((t1 ++ t2) ++ t3) ++ t4, v4, mk v4 c4 (by rw [mm4, mm3, mm2, mem1]) pc4, ?_⟩
  rw [show nTX T step = 5 from if_neg q1]
  refine ⟨(((X1.append Q2).append Q3).append Q4).congr rfl rfl ?_ rfl, LvK.of_mem (by rw [mm4, mm3, mm2, mem1])⟩
  simp [accTX, q1, A1]

/-- Accesses of label 36 when the loop goes on. -/
def accTG (e : Env) : List DataAccess :=
  [⟨false, SP e + 0x48, 8⟩, ⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩]

/-- Label 36 when the loop goes on (offsets 558 to 585) as an exact piece. -/
theorem tree_go_pt {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray} {T step q TD base : Nat} {u : Cpu}
    (c : At36 e m a P lv w i s used0 acc T step q TD base u) (hs : step < T) (hdp : step < TD) :
    ∃ v, Cr e m a P lv w i s (used0 + step) acc v ∧ v.mem = u.mem ∧ v.rip = pcAt e.link 585 ∧
      v.regs.get .rax = nv step ∧ ∃ tr, PT e u v tr 5 (accTG e) [] := by
  obtain ⟨tr, v, p, cv, mv, rp, rax⟩ := h.tree_go c hs hdp
  have rr := h.room
  have dl := h.d_lt
  have hd := c.df
  have text := h.inv_text c.cr.inv
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have hT := c.hT
  obtain ⟨t1, X1⟩ := pt_block e 558 b558 l_b558 u c.rip (cmpT_straight u c.cr.live e.link text)
    (plain_of _ (by decide))
  obtain ⟨l1, rip1, mem1, df1, fl1, rax1, rest⟩ := cmpT_facts u c.cr.live
  generalize hs1 : runBlock b558 u = v1 at X1 l1 rip1 mem1 df1 fl1 rax1 rest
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
  have Q2 := h.jcc_pt l_j568 (h.Cr_at c1 pc1) p2
  rw [ae1, if_neg (by decide)] at pc2
  have c2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  obtain ⟨t3, v3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpR_piece l_b574 (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 88 k (by omega) hk)
  have Q3 : PT e v2 v3 t3 1 [⟨false, SP e + 0x58, 8⟩] [] := h.pt1 l_b574 p3 pc2 l2 (h.Cr_at c2 pc2).text rfl rfl
    (by simp only [b574, ssz_subtree_root.accessOf_cmpRM]; rw [c2.rsp])
  have c3 : Cr e m a P lv w i s (used0 + step) acc v3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have ae3 : Cc.ae.eval v3.flags = false := by
    rw [fl3, ssz_get_generalized_index.ae_sub, rg2, ra1, mm2, mem1, c1.rsp]
    rw [show SP e + (0x58 : Val) = SP e + BitVec.ofNat 64 88 from rfl, c.dW,
      toNat_ofNat_lt (x := step) (by omega), toNat_ofNat_lt hd]
    exact decide_eq_false (by omega)
  obtain ⟨t4, v4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j579 (j579_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  have Q4 := h.jcc_pt l_j579 (h.Cr_at c3 pc3) p4
  have qq : PT e u v4 _ 5 (accTG e) [] := (((X1.append Q2).append Q3).append Q4).congr rfl rfl (by
    rw [cmpT_access u c.cr.live, c.cr.rsp]; simp [accTG]) (by simp)
  exact ⟨v, cv, mv, rp, rax, _, p.pt qq⟩

/-- Accesses of `turnB`. -/
def accTC (e : Env) : List DataAccess :=
  [⟨true, SP e + 0x48, 8⟩, ⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x40, 8⟩, ⟨true, SP e + 0x40, 8⟩]

/-- `turnB` (offsets 585 to 627) as an exact piece. -/
theorem turn_core_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray}
    {T step q TD base : Nat} {u v : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At36 e m a P lv w i s used0 acc T step q TD base u) (hs : step < T) (hdp : step < TD)
    (cv : Cr e m a P lv w i s (used0 + step) acc v) (mv : v.mem = u.mem) (rip : v.rip = pcAt e.link 585)
    (rax : v.regs.get .rax = nv step) :
    ∃ tr g, BPiece e m a v g tr 11 ∧ Cr1 e m a P lv w i s (used0 + step) acc g ∧ g.rip = pcAt e.link 627 ∧
      g.regs.get .rax = nv (qNext m a T step q) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv (qNext m a T step q) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv TD ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv base ∧ PT e v g tr 11 (accTC e) [] ∧
      LvK lv v g := by
  obtain ⟨tr, g, p, kb, r⟩ := h.turn_core hb hbig c hs hdp cv mv rip rax
  have rr := h.room
  have text := h.inv_text cv.inv
  have a72 : v.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [cv.rsp]; rfl
  have a64 : v.regs.get .rsp + 0x40 = SP e + BitVec.ofNat 64 64 := by rw [cv.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 200) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t, X⟩ := pt_block e 585 turnB l_turnB v rip
    (turnB_straight v cv.live e.link text (by rw [a72]; exact ta 72 (by omega)) (by rw [a64]; exact ta 64 (by omega)))
    (plain_of _ (by decide))
  have q := p.pt (X.congr rfl (rfl : turnB.length = 11) rfl rfl)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := r
  refine ⟨tr, g, p, r1, r2, r3, r4, r5, r6, r7, r8, q.congr rfl rfl ?_ rfl, LvK.of_sb kb⟩
  rw [turnB_access v cv.live, cv.rsp]
  rfl

/-- `cmp $0, 0x38(%rsp); je` at 627 and 633 of a turn as an exact piece. -/
theorem turn_cond_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {g : Cpu} (hP : P ≤ 1)
    (cg : Cr1 e m a P lv w i s used acc g) (rip : g.rip = pcAt e.link 627) :
    ∃ x tr, Cr1 e m a P lv w i s used acc x ∧ x.mem = g.mem ∧ x.regs = g.regs ∧
      x.rip = pcAt e.link (if P = 0 then 558 else 635) ∧ PT e g x tr 2 [⟨false, SP e + 0x38, 8⟩] [] := by
  obtain ⟨t3, g3, p3, a3, rg3, mm3, e3, _⟩ := h.pass_cmp hP l_passC (cg.at h rip) cg.pass
  have q3 := h.pass_pt l_passC (cg.at h rip) p3
  have c3 := cg.same a3.live a3.df rg3 mm3
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j633 (j633_target e.link) (by decide) a3
  have q4 := h.jcc_pt l_j633 a3 p4
  have c4 := c3.same l4 (by rw [fl4]; exact a3.df) rg4 mm4
  rw [e3] at pc4
  have qq : PT e g g4 _ 2 [⟨false, SP e + 0x38, 8⟩] [] := (q3.append q4).congr rfl rfl (by simp) (by simp)
  by_cases qP : P = 0
  · rw [decide_eq_true qP, if_pos rfl] at pc4
    exact ⟨g4, _, c4, by rw [mm4, mm3], by rw [rg4, rg3], by rw [if_pos qP]; exact pc4, qq⟩
  · rw [decide_eq_false qP, if_neg (by decide)] at pc4
    exact ⟨g4, _, c4, by rw [mm4, mm3], by rw [rg4, rg3], by rw [if_neg qP]; exact pc4, qq⟩

/-- Accesses of `b635`. -/
def accAdd (e : Env) : List DataAccess :=
  [⟨false, SP e + 0x58, 8⟩, ⟨false, SP e + 0x48, 8⟩, ⟨false, SP e + 0x80, 8⟩]

/-- Offsets 635 to 662 (the carry test): the first leaf of the sibling range and the jump on carry. -/
theorem sib_pre_pt {lv w i : Nat} {s : SlotRef} {used0 step q' TD base : Nat} {acc : List ByteArray} {g4 : Cpu}
    (c4 : Cr1 e m a 1 lv w i s (used0 + step) acc g4) (rip : g4.rip = pcAt e.link 635)
    (w72 : g4.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1))
    (w88 : g4.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv TD)
    (w128 : g4.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv base)
    (rax : g4.regs.get .rax = nv q') (q2 : q' < 2 ^ (step + 1)) (hs : step + 1 ≤ TD) (tdl : TD ≤ 64)
    (bf : base < 2 ^ 64) :
    ∃ v tr, Cr1 e m a 1 lv w i s (used0 + step) acc v ∧ v.mem = g4.mem ∧
      v.regs.get .rcx = nv (TD - (step + 1)) ∧ PT e g4 v tr 6 (accAdd e) [] ∧ LvK lv g4 v ∧
      ((2 ^ 64 ≤ (q' ^^^ 1) <<< (TD - (step + 1)) + base ∧ v.rip = pcAt e.link 715) ∨
       ((q' ^^^ 1) <<< (TD - (step + 1)) + base < 2 ^ 64 ∧ v.rip = pcAt e.link 662 ∧
        v.regs.get .rax = nv (base + (q' ^^^ 1) <<< (TD - (step + 1))))) := by
  have rr := h.room
  have dl := h.d_lt
  have text4 := h.inv_text c4.inv
  have a88 : g4.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c4.rsp]; rfl
  have a72 : g4.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c4.rsp]; rfl
  have a128 : g4.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c4.rsp]; rfl
  obtain ⟨t5, X5⟩ := pt_block e 635 b635 l_b635 g4 rip (addB_straight g4 c4.live e.link text4)
    (plain_of _ (by decide))
  obtain ⟨l5, rip5, mem5, df5, cf5, rax5, rcx5, rest5⟩ := addB_facts g4 c4.live
  generalize hs5 : runBlock b635 g4 = v5 at X5 l5 rip5 mem5 df5 cf5 rax5 rcx5 rest5
  have c5 : Cr1 e m a 1 lv w i s (used0 + step) acc v5 :=
    c4.sameR l5 (by rw [df5]; exact c4.df) (fun r hr => rest5 r (by unfold CrReg at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold CrReg at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem5
  have dp63 : TD - (step + 1) < 64 := by omega
  have dpE : g4.mem.readSize .q (g4.regs.get .rsp + 0x58) - g4.mem.readSize .q (g4.regs.get .rsp + 0x48) =
      nv (TD - (step + 1)) := by
    rw [a88, a72, w88, w72]; exact sub_val _ _ (by omega) (by omega)
  have q64 : q' < 2 ^ 64 := Nat.lt_of_lt_of_le q2 (Nat.pow_le_pow_right (by decide) (by omega))
  have yq : q' ^^^ 1 < 2 ^ (step + 1) :=
    Nat.xor_lt_two_pow (n := step + 1) q2 (show 1 < 2 ^ (step + 1) by
      calc 1 < 2 := by decide
        _ ≤ 2 ^ (step + 1) := Nat.le_self_pow (by omega) 2)
  have rel64 : (q' ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc (q' ^^^ 1) * 2 ^ (TD - (step + 1)) < 2 ^ (step + 1) * 2 ^ (TD - (step + 1)) :=
          Nat.mul_lt_mul_of_pos_right yq (by positivity)
      _ = 2 ^ TD := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) tdl
  have l1E : (g4.regs.get .rax ^^^ 0x1) <<< ((g4.mem.readSize .q (g4.regs.get .rsp + 0x58) -
      g4.mem.readSize .q (g4.regs.get .rsp + 0x48)).toNat % 64) = nv ((q' ^^^ 1) <<< (TD - (step + 1))) := by
    rw [dpE, toNat_ofNat_lt (x := TD - (step + 1)) (by omega), Nat.mod_eq_of_lt dp63, rax, xor1_val _ q64]
    exact shl_val _ _ (Nat.xor_lt_two_pow q64 (by decide)) rel64
  have wE : g4.mem.readSize .q (g4.regs.get .rsp + 0x80) = nv base := by rw [a128]; exact w128
  have raxE : v5.regs.get .rax = nv ((q' ^^^ 1) <<< (TD - (step + 1))) + nv base := by
    rw [rax5, l1E, wE]
  have rcxE : v5.regs.get .rcx = nv (TD - (step + 1)) := by rw [rcx5, dpE]
  have cfE : v5.flags.cf = decide (2 ^ 64 ≤ (q' ^^^ 1) <<< (TD - (step + 1)) + base) := by
    rw [cf5, l1E, wE, addCF_nv rel64 bf]
  have pc5 : v5.rip = pcAt e.link 660 := by rw [rip5, rip, pcOf_next]
  obtain ⟨t6, g6, p6, l6, pc6, rg6, mm6, fl6⟩ := h.jcc_piece l_j660 (j660_target e.link) (by decide) (c5.at h pc5)
  have Q6 := h.jcc_pt l_j660 (c5.at h pc5) p6
  have c6 := c5.same l6 (by rw [fl6]; exact c5.df) rg6 mm6
  have z : Cc.b.eval v5.flags = decide (2 ^ 64 ≤ (q' ^^^ 1) <<< (TD - (step + 1)) + base) := by
    show v5.flags.cf = _
    exact cfE
  rw [z] at pc6
  have qq : PT e g4 g6 _ 6 (accAdd e) [] := (X5.congr rfl (rfl : b635.length = 5) (by
    rw [addB_access g4 c4.live, c4.rsp]) rfl).append Q6 |>.congr rfl rfl (by simp only [List.append_nil]; rfl) rfl
  have kk : LvK lv g4 g6 := LvK.of_mem (by rw [mm6, mem5])
  have rc6 : g6.regs.get .rcx = nv (TD - (step + 1)) := by rw [rg6, rcxE]
  by_cases cy : 2 ^ 64 ≤ (q' ^^^ 1) <<< (TD - (step + 1)) + base
  · rw [decide_eq_true cy, if_pos rfl] at pc6
    exact ⟨g6, _, c6, by rw [mm6, mem5], rc6, qq, kk, Or.inl ⟨cy, pc6⟩⟩
  · rw [decide_eq_false cy, if_neg (by decide)] at pc6
    refine ⟨g6, _, c6, by rw [mm6, mem5], rc6, qq, kk, Or.inr ⟨by omega, pc6, ?_⟩⟩
    rw [rg6, raxE, ← BitVec.ofNat_add, Nat.add_comm]

/-- Accesses of `b662`. -/
def accArgs (e : Env) : List DataAccess :=
  [⟨true, SP e + 0x20, 8⟩, ⟨true, SP e + 0x28, 8⟩, ⟨false, SP e + 0x68, 8⟩]

/-- Pass 1, offsets 662 to 705 as an exact piece. -/
theorem sib_args_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used0 step lo dp : Nat} {acc : List ByteArray}
    {x : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr1 e m a 1 lv w i s (used0 + step) acc x) (rip : x.rip = pcAt e.link 662)
    (rax : x.regs.get .rax = nv lo) (rcx : x.regs.get .rcx = nv dp) (lo64 : lo < 2 ^ 64)
    (dpLe : dp ≤ (refL m a i s).depth) (al : Ssz.Contract.L0.RangeStart (refL m a i s).depth lo dp) :
    ∃ tr v, BPiece e m a x v tr 11 ∧ LvK lv x v ∧
      AtS e m a lv w i s (used0 + step) acc lo dp 705 v ∧
      (∀ k, 48 ≤ k → k + 8 ≤ 200 →
        v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x.mem.readSize .q (SP e + BitVec.ofNat 64 k)) ∧
      PT e x v tr 11 (accArgs e) [] := by
  obtain ⟨tr, v, p, kb, r, fw⟩ := h.sib_args hb hbig c rip rax rcx lo64 dpLe al
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have text := h.inv_text c.inv
  have a32 : x.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a40 : x.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 200) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t, X⟩ := pt_block e 662 b662 l_b662 x rip
    (argsB_straight x c.live e.link text (by rw [a32]; exact ta 32 (by omega)) (by rw [a40]; exact ta 40 (by omega)))
    (plain_of _ (by decide))
  have q := p.pt (X.congr rfl (rfl : b662.length = 11) rfl rfl)
  refine ⟨tr, v, p, LvK.of_sb kb, r, fw, q.congr rfl rfl ?_ rfl⟩
  rw [argsB_access x c.live, c.rsp]
  rfl

/-- Accesses of the zero copy at 715 to 775. -/
def accZ (e : Env) (sc A B : Nat) : List DataAccess :=
  [⟨false, SP e + BitVec.ofNat 64 104, 8⟩, ⟨false, nv (sc + 136), 8⟩, ⟨false, nv B + 0, 8⟩, ⟨false, nv B + 8, 8⟩,
    ⟨false, nv B + 0x10, 8⟩, ⟨false, nv B + 0x18, 8⟩, ⟨true, nv A + 0, 8⟩, ⟨true, nv A + 8, 8⟩,
    ⟨true, nv A + 0x10, 8⟩, ⟨true, nv A + 0x18, 8⟩]

/-- Offsets 715 to 775 as an exact piece: the zero root of depth `dp` into node `used0 + step`. -/
theorem sib_zero_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used0 step dp : Nat} {acc : List ByteArray}
    {x : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr1 e m a 1 lv w i s (used0 + step) acc x) (rip : x.rip = pcAt e.link 715)
    (rcx : x.regs.get .rcx = nv dp) (d64 : dp ≤ 64) :
    ∃ tr v, BPiece e m a x v tr 16 ∧ LvK lv x v ∧
      Cr e m a 1 lv w i s (used0 + step + 1) (acc ++ [EthLib.Serialization.Ssz.zeroSubtree dp]) v ∧
      v.rip = pcAt e.link 775 ∧
      (∀ k, k + 8 ≤ 200 →
        v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x.mem.readSize .q (SP e + BitVec.ofNat 64 k)) ∧
      PT e x v tr 16 (accZ e a.scratch (nodeAt m a (used0 + step))
        (e.link.base.toNat + zeroHashesOffset + 32 * dp)) [] := by
  obtain ⟨tr, v, p, kb, r, rp, fw⟩ := h.sib_zero hb hbig c rip rcx d64
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  have dl := h.d_lt
  have ul := c.usedLt
  have text := h.inv_text c.inv
  have a104 : x.regs.get .rsp + 0x68 = SP e + BitVec.ofNat 64 104 := by rw [c.rsp]; rfl
  have zaddr : x.regs.get .rbx + 0x28 = nv (a.scratch + 136) := by
    rw [c.rbx, show (0x28 : Val) = nv 40 from rfl, nv_add, toNat_ofNat_lt (by omega)]
  obtain ⟨t1, X1⟩ := pt_block e 715 zPre l_zPre x rip (zPre_straight x c.live e.link text) (plain_of _ (by decide))
  obtain ⟨l1, rip1, mem1, df1, rsi1, rcx1, rdx1, rest1⟩ := zPre_facts x c.live
  generalize hs1 : runBlock zPre x = x1 at X1 l1 rip1 mem1 df1 rsi1 rcx1 rdx1 rest1
  generalize hA : nodeAt m a (used0 + step) = A
  have hn : A = a.branch + 24 + 32 * (dOf m a - 1 - (used0 + step)) := by rw [← hA]
  have oLo : a.branch + 24 ≤ A := by omega
  have wB : ∀ t < 32, writable m a (nv (A + t)) := fun t ht =>
    Or.inl (by
      unfold Within; rw [toNat_ofNat_lt (by omega)]
      have : 32 * (dOf m a - 1 - (used0 + step)) + 32 ≤ 32 * dOf m a := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega)
  set Z := e.link.base.toNat + zeroHashesOffset with hZ
  have zfit : Z + 32 * 65 ≤ 2 ^ 64 := by
    have := ssz_hash_tree_root.zero_end
    have := h.adm.valid.text
    omega
  have rsiE : x1.regs.get .rsi = nv A := by
    rw [rsi1, c.rbp, c.r14, show nv (used0 + step + 1) = nv (used0 + step) + 1#64 from BitVec.ofNat_add _ _, a104,
      show SP e + BitVec.ofNat 64 104 = SP e + 0x68 from rfl, c.inv.slots.branch, ← hA]
    exact node_val _ _ _ ul dl (by omega)
  have rdxE : x1.regs.get .rdx = nv (Z + 32 * dp) := by
    rw [rdx1, zaddr, c.inv.ctx.zero, rcx, ssz_level_leaf.shl5 _ (by omega), ← BitVec.ofNat_add]
  have t1' : TextLoaded e.link x1.mem := by rw [mem1]; exact text
  have ns : (GPR.rdx ≠ GPR.r8 ∧ GPR.rdx ≠ GPR.r9 ∧ GPR.rdx ≠ GPR.r10 ∧ GPR.rdx ≠ GPR.r11) := by decide
  have nd : (GPR.rsi ≠ GPR.r8 ∧ GPR.rsi ≠ GPR.r9 ∧ GPR.rsi ≠ GPR.r10 ∧ GPR.rsi ≠ GPR.r11) := by decide
  have ta (o : Nat) (ho : o + 8 ≤ 32) : TextApart e.link (nv A + BitVec.ofNat 64 o) := by
    rw [← BitVec.ofNat_add]
    exact h.textApart_writable _ (by omega) (fun t ht => by rw [Nat.add_assoc]; exact wB _ (by omega))
  have ta4 : ∀ k, k < 4 → TextApart e.link (nv (A + 8 * k)) := fun k hk => by
    have := ta (8 * k) (by omega)
    rwa [← BitVec.ofNat_add] at this
  have pc1 : x1.rip = pcAt e.link 745 := by rw [rip1, rip, pcOf_next]
  obtain ⟨t2, X2⟩ := pt_block e 745 (Ssz.X86_64.ssz_subtree_root.copy32 .rdx .rsi 3) l_zCopy x1 pc1
    (Ssz.X86_64.ssz_subtree_root.copy_straight x1 l1 .rdx .rsi 3 A rsiE ns nd e.link t1' ta4)
    (Ssz.X86_64.ssz_subtree_root.copy_plain _ _ _)
  have X := X1.append X2
  have q := p.pt (X.congr rfl (by rfl) (by
    rw [zPre_access x c.live, Ssz.X86_64.ssz_subtree_root.copy_access x1 l1 .rdx .rsi 3 A (Z + 32 * dp) rdxE rsiE ns nd,
      a104, zaddr]) rfl)
  exact ⟨tr, v, p, LvK.of_sb kb, r, rp, fw, q⟩

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- Label 36 to label 38 in both runs (the loop ends the same way in both). -/
theorem Pr.tree_exit {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc₁ acc₂ : List ByteArray} {T step q TD base : Nat}
    {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q TD base u₁) (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q TD base u₂)
    (hn : ¬(step < T ∧ step < TD)) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ At38 e₁ m₁ a P lv w i s (used0 + step) acc₁ q T TD base v₁ ∧
      At38 e₂ m₂ a P lv w i s (used0 + step) acc₂ q T TD base v₂ ∧ LvK lv u₁ v₁ ∧ LvK lv u₂ v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, a₁, X₁, k₁⟩ := pr.h₁.tree_exit_pt c₁ hn
  obtain ⟨t₂, v₂, a₂, X₂, k₂⟩ := pr.h₂.tree_exit_pt c₂ hn
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accTX; rw [pr.sp_eq]) rfl), a₁, a₂, k₁, k₂⟩

/-- Label 36 when the loop goes on, offsets 558 to 585, in both runs. -/
theorem Pr.tree_go {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc₁ acc₂ : List ByteArray} {T step q TD base : Nat}
    {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q TD base u₁) (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q TD base u₂)
    (hs : step < T) (hdp : step < TD) :
    ∃ v₁ v₂, Cr e₁ m₁ a P lv w i s (used0 + step) acc₁ v₁ ∧
      Cr e₂ m₂ a P lv w i s (used0 + step) acc₂ v₂ ∧ v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧
      v₁.rip = pcAt e₁.link 585 ∧ v₂.rip = pcAt e₂.link 585 ∧ v₁.regs.get .rax = nv step ∧
      v₂.regs.get .rax = nv step ∧ BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨v₁, c₁', m₁', r₁, x₁, t₁, X₁⟩ := pr.h₁.tree_go_pt c₁ hs hdp
  obtain ⟨v₂, c₂', m₂', r₂, x₂, t₂, X₂⟩ := pr.h₂.tree_go_pt c₂ hs hdp
  exact ⟨v₁, v₂, c₁', c₂', m₁', m₂', r₁, r₂, x₁, x₂,
    BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accTG; rw [pr.sp_eq]) rfl)⟩

/-- `turnB` in both runs. -/
theorem Pr.turn_core (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc₁ acc₂ : List ByteArray} {T step q TD base : Nat} {u₁ u₂ v₁ v₂ : Cpu}
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q TD base u₁) (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q TD base u₂)
    (hs : step < T) (hdp : step < TD)
    (cv₁ : Cr e₁ m₁ a P lv w i s (used0 + step) acc₁ v₁) (cv₂ : Cr e₂ m₂ a P lv w i s (used0 + step) acc₂ v₂)
    (mv₁ : v₁.mem = u₁.mem) (mv₂ : v₂.mem = u₂.mem) (rip₁ : v₁.rip = pcAt e₁.link 585)
    (rip₂ : v₂.rip = pcAt e₂.link 585) (rax₁ : v₁.regs.get .rax = nv step) (rax₂ : v₂.regs.get .rax = nv step) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a v₁ g₁ v₂ g₂ ∧ Cr1 e₁ m₁ a P lv w i s (used0 + step) acc₁ g₁ ∧
      Cr1 e₂ m₂ a P lv w i s (used0 + step) acc₂ g₂ ∧ g₁.rip = pcAt e₁.link 627 ∧ g₂.rip = pcAt e₂.link 627 ∧
      g₁.regs.get .rax = nv (qNext m₁ a T step q) ∧ g₂.regs.get .rax = nv (qNext m₁ a T step q) ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q) ∧
      g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q) ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 72) = nv (step + 1) ∧
      g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 72) = nv (step + 1) ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 80) = nv T ∧ g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 80) = nv T ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 88) = nv TD ∧
      g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 88) = nv TD ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 128) = nv base ∧ g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 128) = nv base ∧
      LvK lv v₁ g₁ ∧ LvK lv v₂ g₂ := by
  have rl := pr.refL_same sa
  have qn : qNext m₂ a T step q = qNext m₁ a T step q := by unfold qNext; rw [pr.index_same]
  obtain ⟨t₁, g₁, p₁, k₁, r₁, x₁, w64₁, w72₁, w80₁, w88₁, w128₁, X₁, K₁⟩ := pr.h₁.turn_core_pt hb₁ hbig₁ c₁ hs hdp cv₁ mv₁ rip₁ rax₁
  obtain ⟨t₂, g₂, p₂, k₂, r₂, x₂, w64₂, w72₂, w80₂, w88₂, w128₂, X₂, K₂⟩ :=
    pr.h₂.turn_core_pt hb₂ hbig₂ c₂ hs hdp cv₂ mv₂ rip₂ rax₂
  rw [qn] at x₂ w64₂
  exact ⟨g₁, g₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accTC; rw [pr.sp_eq]) rfl), k₁, k₂, r₁, r₂,
    x₁, x₂, w64₁, w64₂, w72₁, w72₂, w80₁, w80₂, w88₁, w88₂, w128₁, w128₂, K₁, K₂⟩

/-- `cmp $0, 0x38(%rsp); je` of a turn in both runs. -/
theorem Pr.turn_cond {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {g₁ g₂ : Cpu}
    (hP : P ≤ 1) (c₁ : Cr1 e₁ m₁ a P lv w i s used acc₁ g₁) (c₂ : Cr1 e₂ m₂ a P lv w i s used acc₂ g₂)
    (rip₁ : g₁.rip = pcAt e₁.link 627) (rip₂ : g₂.rip = pcAt e₂.link 627) :
    ∃ x₁ x₂, BTwo e₁ e₂ m₁ m₂ a g₁ x₁ g₂ x₂ ∧ Cr1 e₁ m₁ a P lv w i s used acc₁ x₁ ∧
      Cr1 e₂ m₂ a P lv w i s used acc₂ x₂ ∧ x₁.mem = g₁.mem ∧ x₂.mem = g₂.mem ∧ x₁.regs = g₁.regs ∧
      x₂.regs = g₂.regs ∧ x₁.rip = pcAt e₁.link (if P = 0 then 558 else 635) ∧
      x₂.rip = pcAt e₂.link (if P = 0 then 558 else 635) := by
  obtain ⟨x₁, t₁, k₁, m₁', g₁', r₁, X₁⟩ := pr.h₁.turn_cond_pt hP c₁ rip₁
  obtain ⟨x₂, t₂, k₂, m₂', g₂', r₂, X₂⟩ := pr.h₂.turn_cond_pt hP c₂ rip₂
  exact ⟨x₁, x₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), k₁, k₂, m₁', m₂', g₁', g₂', r₁, r₂⟩

/-- Label 35 in both runs. -/
theorem Pr.tree_entry35 (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (rip₁ : u₁.rip = pcAt e₁.link 497) (rip₂ : u₂.rip = pcAt e₂.link 497) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvK lv u₁ v₁ ∧ LvK lv u₂ v₂ ∧
      (((refL m₁ a i s).depth ≠ 64 ∧ At37 e₁ m₁ a P lv w i s used acc₁ 0 (refL m₁ a i s).depth v₁ ∧
          At37 e₂ m₂ a P lv w i s used acc₂ 0 (refL m₁ a i s).depth v₂) ∨
       ((refL m₁ a i s).depth = 64 ∧ At59 e₁ m₁ a P lv w i s used acc₁ v₁ ∧ At59 e₂ m₂ a P lv w i s used acc₂ v₂)) := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, X₁, k₁, o₁⟩ := pr.h₁.tree_entry35_pt hb₁ hbig₁ c₁ rip₁
  obtain ⟨t₂, v₂, X₂, k₂, o₂⟩ := pr.h₂.tree_entry35_pt hb₂ hbig₂ c₂ rip₂
  rw [rl] at o₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accEntry; rw [pr.sp_eq]) rfl), k₁, k₂, ?_⟩
  rcases o₁ with ⟨d₁, a₁⟩ | ⟨d₁, a₁⟩ <;> rcases o₂ with ⟨d₂, a₂⟩ | ⟨d₂, a₂⟩
  · exact Or.inl ⟨d₁, a₁, a₂⟩
  · exact absurd d₂ d₁
  · exact absurd d₁ d₂
  · exact Or.inr ⟨d₁, a₁, a₂⟩

/-- Label 37 in both runs. -/
theorem Pr.tree_entry37 (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {base TD : Nat} {u₁ u₂ : Cpu}
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : At37 e₁ m₁ a P lv w i s used acc₁ base TD u₁) (c₂ : At37 e₂ m₂ a P lv w i s used acc₂ base TD u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ At36 e₁ m₁ a P lv w i s used acc₁ (dOf m₁ a - used) 0 0 TD base v₁ ∧
      At36 e₂ m₂ a P lv w i s used acc₂ (dOf m₂ a - used) 0 0 TD base v₂ ∧ LvK lv u₁ v₁ ∧ LvK lv u₂ v₂ := by
  obtain ⟨t₁, v₁, a₁, X₁, k₁⟩ := pr.h₁.tree_entry37_pt hb₁ hbig₁ c₁
  obtain ⟨t₂, v₂, a₂, X₂, k₂⟩ := pr.h₂.tree_entry37_pt hb₂ hbig₂ c₂
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accEntry37; rw [pr.sp_eq]) rfl), a₁, a₂, k₁, k₂⟩

/-- Offsets 635 to 662 in both runs. -/
theorem Pr.sib_pre {lv w i : Nat} {s : SlotRef} {used0 step q' TD base : Nat} {acc₁ acc₂ : List ByteArray}
    {g₁ g₂ : Cpu} (c₁ : Cr1 e₁ m₁ a 1 lv w i s (used0 + step) acc₁ g₁)
    (c₂ : Cr1 e₂ m₂ a 1 lv w i s (used0 + step) acc₂ g₂)
    (rip₁ : g₁.rip = pcAt e₁.link 635) (rip₂ : g₂.rip = pcAt e₂.link 635)
    (w72₁ : g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 72) = nv (step + 1))
    (w72₂ : g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 72) = nv (step + 1))
    (w88₁ : g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 88) = nv TD)
    (w88₂ : g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 88) = nv TD)
    (w128₁ : g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 128) = nv base)
    (w128₂ : g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 128) = nv base)
    (rax₁ : g₁.regs.get .rax = nv q') (rax₂ : g₂.regs.get .rax = nv q') (q2 : q' < 2 ^ (step + 1))
    (hs : step + 1 ≤ TD) (tdl : TD ≤ 64) (bf : base < 2 ^ 64) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a g₁ v₁ g₂ v₂ ∧ Cr1 e₁ m₁ a 1 lv w i s (used0 + step) acc₁ v₁ ∧
      Cr1 e₂ m₂ a 1 lv w i s (used0 + step) acc₂ v₂ ∧ v₁.mem = g₁.mem ∧ v₂.mem = g₂.mem ∧
      v₁.regs.get .rcx = nv (TD - (step + 1)) ∧ v₂.regs.get .rcx = nv (TD - (step + 1)) ∧
      LvK lv g₁ v₁ ∧ LvK lv g₂ v₂ ∧
      ((2 ^ 64 ≤ (q' ^^^ 1) <<< (TD - (step + 1)) + base ∧ v₁.rip = pcAt e₁.link 715 ∧ v₂.rip = pcAt e₂.link 715) ∨
       ((q' ^^^ 1) <<< (TD - (step + 1)) + base < 2 ^ 64 ∧ v₁.rip = pcAt e₁.link 662 ∧ v₂.rip = pcAt e₂.link 662 ∧
        v₁.regs.get .rax = nv (base + (q' ^^^ 1) <<< (TD - (step + 1))) ∧
        v₂.regs.get .rax = nv (base + (q' ^^^ 1) <<< (TD - (step + 1))))) := by
  obtain ⟨v₁, t₁, d₁, m₁', r₁, X₁, k₁, o₁⟩ := pr.h₁.sib_pre_pt c₁ rip₁ w72₁ w88₁ w128₁ rax₁ q2 hs tdl bf
  obtain ⟨v₂, t₂, d₂, m₂', r₂, X₂, k₂, o₂⟩ := pr.h₂.sib_pre_pt c₂ rip₂ w72₂ w88₂ w128₂ rax₂ q2 hs tdl bf
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accAdd; rw [pr.sp_eq]) rfl), d₁, d₂, m₁', m₂',
    r₁, r₂, k₁, k₂, ?_⟩
  rcases o₁ with ⟨y₁, p₁⟩ | ⟨y₁, p₁, x₁⟩ <;> rcases o₂ with ⟨y₂, p₂⟩ | ⟨y₂, p₂, x₂⟩
  · exact Or.inl ⟨y₁, p₁, p₂⟩
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨y₁, p₁, p₂, x₁, x₂⟩

/-- Offsets 662 to 705 in both runs. -/
theorem Pr.sib_args (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used0 step lo dp : Nat}
    {acc₁ acc₂ : List ByteArray} {x₁ x₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) (hbig₂ : 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : Cr1 e₁ m₁ a 1 lv w i s (used0 + step) acc₁ x₁) (c₂ : Cr1 e₂ m₂ a 1 lv w i s (used0 + step) acc₂ x₂)
    (rip₁ : x₁.rip = pcAt e₁.link 662) (rip₂ : x₂.rip = pcAt e₂.link 662)
    (rax₁ : x₁.regs.get .rax = nv lo) (rax₂ : x₂.regs.get .rax = nv lo)
    (rcx₁ : x₁.regs.get .rcx = nv dp) (rcx₂ : x₂.regs.get .rcx = nv dp) (lo64 : lo < 2 ^ 64)
    (dpLe : dp ≤ (refL m₁ a i s).depth) (al : Ssz.Contract.L0.RangeStart (refL m₁ a i s).depth lo dp) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a x₁ v₁ x₂ v₂ ∧ AtS e₁ m₁ a lv w i s (used0 + step) acc₁ lo dp 705 v₁ ∧
      AtS e₂ m₂ a lv w i s (used0 + step) acc₂ lo dp 705 v₂ ∧ LvK lv x₁ v₁ ∧ LvK lv x₂ v₂ ∧
      (∀ k, 48 ≤ k → k + 8 ≤ 200 →
        v₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k) = x₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k)) ∧
      (∀ k, 48 ≤ k → k + 8 ≤ 200 →
        v₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k) = x₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k)) := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, p₁, k₁, a₁, f₁, X₁⟩ := pr.h₁.sib_args_pt hb₁ hbig₁ c₁ rip₁ rax₁ rcx₁ lo64 dpLe al
  obtain ⟨t₂, v₂, p₂, k₂, a₂, f₂, X₂⟩ := pr.h₂.sib_args_pt hb₂ hbig₂ c₂ rip₂ rax₂ rcx₂ lo64 (by rw [rl]; exact dpLe)
    (by rw [rl]; exact al)
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accArgs; rw [pr.sp_eq]) rfl), a₁, a₂, k₁, k₂, f₁, f₂⟩

/-- Offsets 715 to 775 in both runs. -/
theorem Pr.sib_zero (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used0 step dp : Nat}
    {acc₁ acc₂ : List ByteArray} {x₁ x₂ : Cpu}
    (hbig₁ : 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) (hbig₂ : 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : Cr1 e₁ m₁ a 1 lv w i s (used0 + step) acc₁ x₁) (c₂ : Cr1 e₂ m₂ a 1 lv w i s (used0 + step) acc₂ x₂)
    (rip₁ : x₁.rip = pcAt e₁.link 715) (rip₂ : x₂.rip = pcAt e₂.link 715)
    (rcx₁ : x₁.regs.get .rcx = nv dp) (rcx₂ : x₂.regs.get .rcx = nv dp) (d64 : dp ≤ 64) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a x₁ v₁ x₂ v₂ ∧
      Cr e₁ m₁ a 1 lv w i s (used0 + step + 1) (acc₁ ++ [EthLib.Serialization.Ssz.zeroSubtree dp]) v₁ ∧
      Cr e₂ m₂ a 1 lv w i s (used0 + step + 1) (acc₂ ++ [EthLib.Serialization.Ssz.zeroSubtree dp]) v₂ ∧
      v₁.rip = pcAt e₁.link 775 ∧ v₂.rip = pcAt e₂.link 775 ∧ LvK lv x₁ v₁ ∧ LvK lv x₂ v₂ ∧
      (∀ k, k + 8 ≤ 200 →
        v₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k) = x₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k)) ∧
      (∀ k, k + 8 ≤ 200 →
        v₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k) = x₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k)) := by
  obtain ⟨t₁, v₁, p₁, k₁, r₁, q₁, f₁, X₁⟩ := pr.h₁.sib_zero_pt hb₁ hbig₁ c₁ rip₁ rcx₁ d64
  obtain ⟨t₂, v₂, p₂, k₂, r₂, q₂, f₂, X₂⟩ := pr.h₂.sib_zero_pt hb₂ hbig₂ c₂ rip₂ rcx₂ d64
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by
    unfold Setup.accZ; rw [pr.sp_eq, pr.nodeAt_same, pr.E.link]) rfl), r₁, r₂, q₁, q₂, k₁, k₂, f₁, f₂⟩

end

end Ssz.X86_64.ssz_build_proof
