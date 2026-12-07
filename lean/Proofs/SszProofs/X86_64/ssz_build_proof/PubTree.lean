import SszProofs.X86_64.ssz_build_proof.PubSubLv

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

/-- Label 35 to label 36 as an exact piece. -/
theorem tree_entry_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 443) :
    ∃ tr v, BPiece e m a u v tr 7 ∧ At36 e m a P lv w i s used acc (dOf m a - used) 0 0 v ∧
      PT e u v tr 7 (treeAcc e lv) [] ∧ LvK lv u v := by
  obtain ⟨tr, v, p, kb, a36⟩ := h.tree_entry hb hbig c rip
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have text := h.inv_text c.inv
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.rsp]; rfl
  have a88 : u.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c.rsp]; rfl
  have a64 : u.regs.get .rsp + 0x40 = SP e + BitVec.ofNat 64 64 := by rw [c.rsp]; rfl
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 184) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t, X⟩ := pt_block e 443 treeB l_treeB u rip
    (treeB_straight u c.live e.link text (by rw [a80]; exact ta 80 (by omega)) (by rw [a88]; exact ta 88 (by omega))
      (by rw [a64]; exact ta 64 (by omega)) (by rw [a72]; exact ta 72 (by omega)))
    (plain_of _ (by decide))
  have q := p.pt (X.congr rfl (rfl : treeB.length = 7) rfl rfl)
  refine ⟨tr, v, p, a36, q.congr rfl rfl ?_ rfl, LvK.of_sb kb⟩
  rw [treeB_access u c.live, c.rsp, c.r12]
  rfl

/-- Steps of label 36 when the loop ends. -/
abbrev nTX (T step : Nat) : Nat := if T ≤ step then 3 else 5

/-- Accesses of label 36 when the loop ends. -/
def accTX (e : Env) (T step : Nat) : List DataAccess :=
  ⟨false, SP e + 0x48, 8⟩ :: ⟨false, SP e + 0x50, 8⟩ :: (if T ≤ step then [] else [⟨false, SP e + 0x58, 8⟩])

/-- Label 36 when the loop ends, as an exact piece (copy of `tree_exit` with exact lengths). -/
theorem tree_exit_pt {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray} {T step q : Nat} {u : Cpu}
    (c : At36 e m a P lv w i s used0 acc T step q u) (hn : ¬(step < T ∧ step < (refL m a i s).depth)) :
    ∃ tr v, At38 e m a P lv w i s (used0 + step) acc q T v ∧ PT e u v tr (nTX T step) (accTX e T step) [] ∧
      LvK lv u v := by
  have rr := h.room
  have dl := h.d_lt
  have hd := h.depth_lt c.cr
  have text := h.inv_text c.cr.inv
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have hT := c.hT
  have sT := c.sT
  have qlt : q < 2 ^ 64 := Nat.lt_of_lt_of_le c.qlt (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t1, X1⟩ := pt_block e 482 cmpT l_cmpT u c.rip (cmpT_straight u c.cr.live e.link text)
    (plain_of _ (by decide))
  obtain ⟨l1, rip1, mem1, df1, fl1, rax1, rest⟩ := cmpT_facts u c.cr.live
  generalize hs1 : runBlock cmpT u = v1 at X1 l1 rip1 mem1 df1 fl1 rax1 rest
  have c1 : Cr e m a P lv w i s (used0 + step) acc v1 := c.cr.same l1 (by rw [df1]; exact c.cr.df)
    (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem1
  have pc1 : v1.rip = pcAt e.link 492 := by rw [rip1, c.rip, pcOf_next]
  have ae1 : Cc.ae.eval v1.flags = decide (T ≤ step) := by
    rw [fl1, a72, a80, c.sW, c.tW, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (x := step) (by omega),
      toNat_ofNat_lt (x := T) (by omega)]
  obtain ⟨t2, v2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_jae38a (jae38a_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  have Q2 := h.jcc_pt l_jae38a (h.Cr_at c1 pc1) p2
  have c2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  have mk (x : Cpu) (cx : Cr e m a P lv w i s (used0 + step) acc x) (mx : x.mem = u.mem)
      (px : x.rip = pcAt e.link 621) : At38 e m a P lv w i s (used0 + step) acc q T x :=
    ⟨cx, px, by rw [mx]; exact c.qW, by rw [mx]; exact c.tW, by rw [mx]; exact c.dW, qlt, by omega⟩
  have A1 : accessList (observe u cmpT) = [⟨false, SP e + 0x48, 8⟩, ⟨false, SP e + 0x50, 8⟩] := by
    rw [cmpT_access u c.cr.live, c.cr.rsp]
  rw [ae1] at pc2
  by_cases q1 : T ≤ step
  · rw [decide_eq_true q1, if_pos rfl] at pc2
    refine ⟨t1 ++ t2, v2, mk v2 c2 (by rw [mm2, mem1]) pc2, ?_⟩
    rw [show nTX T step = 3 from if_pos q1]
    refine ⟨(X1.append Q2).congr rfl rfl ?_ rfl, LvK.of_mem (by rw [mm2, mem1])⟩
    simp [accTX, q1, A1]
  rw [decide_eq_false q1, if_neg (by decide)] at pc2
  have hdS : (refL m a i s).depth ≤ step := by omega
  obtain ⟨t3, v3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpR_piece l_cmpD (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 88 k (by omega) hk)
  have Q3 : PT e v2 v3 t3 1 [⟨false, SP e + 0x58, 8⟩] [] := h.pt1 l_cmpD p3 pc2 l2 (h.Cr_at c2 pc2).text rfl rfl
    (by simp only [cmpD, ssz_subtree_root.accessOf_cmpRM]; rw [c2.rsp])
  have c3 : Cr e m a P lv w i s (used0 + step) acc v3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have ae3 : Cc.ae.eval v3.flags = true := by
    rw [fl3, ssz_get_generalized_index.ae_sub, rg2, rax1, mm2, mem1, c1.rsp, a72]
    rw [show SP e + (0x58 : Val) = SP e + BitVec.ofNat 64 88 from rfl, c.sW, c.dW,
      toNat_ofNat_lt (x := step) (by omega), toNat_ofNat_lt hd]
    exact decide_eq_true hdS
  obtain ⟨t4, v4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_jae38b (jae38b_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  have Q4 := h.jcc_pt l_jae38b (h.Cr_at c3 pc3) p4
  rw [ae3, if_pos rfl] at pc4
  have c4 := c3.same l4 (by rw [fl4]; exact c3.df) (fun g _ => by rw [rg4]) mm4
  refine ⟨((t1 ++ t2) ++ t3) ++ t4, v4, mk v4 c4 (by rw [mm4, mm3, mm2, mem1]) pc4, ?_⟩
  rw [show nTX T step = 5 from if_neg q1]
  refine ⟨(((X1.append Q2).append Q3).append Q4).congr rfl rfl ?_ rfl, LvK.of_mem (by rw [mm4, mm3, mm2, mem1])⟩
  simp [accTX, q1, A1]

/-- Accesses of label 36 when the loop goes on. -/
def accTG (e : Env) : List DataAccess :=
  [⟨false, SP e + 0x48, 8⟩, ⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩]

/-- Label 36 when the loop goes on (offsets 482 to 501) as an exact piece. -/
theorem tree_go_pt {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray} {T step q : Nat} {u : Cpu}
    (c : At36 e m a P lv w i s used0 acc T step q u) (hs : step < T) (hdp : step < (refL m a i s).depth) :
    ∃ v, Cr e m a P lv w i s (used0 + step) acc v ∧ v.mem = u.mem ∧ v.rip = pcAt e.link 501 ∧
      v.regs.get .rax = nv step ∧ ∃ tr, PT e u v tr 5 (accTG e) [] := by
  obtain ⟨tr, v, p, cv, mv, rp, rax⟩ := h.tree_go c hs hdp
  have rr := h.room
  have dl := h.d_lt
  have hd := h.depth_lt c.cr
  have text := h.inv_text c.cr.inv
  have a72 : u.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c.cr.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x50 = SP e + BitVec.ofNat 64 80 := by rw [c.cr.rsp]; rfl
  have hT := c.hT
  obtain ⟨t1, X1⟩ := pt_block e 482 cmpT l_cmpT u c.rip (cmpT_straight u c.cr.live e.link text)
    (plain_of _ (by decide))
  obtain ⟨l1, rip1, mem1, df1, fl1, rax1, rest⟩ := cmpT_facts u c.cr.live
  generalize hs1 : runBlock cmpT u = v1 at X1 l1 rip1 mem1 df1 fl1 rax1 rest
  have c1 : Cr e m a P lv w i s (used0 + step) acc v1 := c.cr.same l1 (by rw [df1]; exact c.cr.df)
    (fun g hg => rest g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem1
  have pc1 : v1.rip = pcAt e.link 492 := by rw [rip1, c.rip, pcOf_next]
  have ra1 : v1.regs.get .rax = nv step := by rw [rax1, a72]; exact c.sW
  have ae1 : Cc.ae.eval v1.flags = false := by
    rw [fl1, a72, a80, c.sW, c.tW, ssz_get_generalized_index.ae_sub, toNat_ofNat_lt (x := step) (by omega),
      toNat_ofNat_lt (x := T) (by omega)]
    exact decide_eq_false (by omega)
  obtain ⟨t2, v2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_jae38a (jae38a_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  have Q2 := h.jcc_pt l_jae38a (h.Cr_at c1 pc1) p2
  rw [ae1, if_neg (by decide)] at pc2
  have c2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  obtain ⟨t3, v3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpR_piece l_cmpD (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 88 k (by omega) hk)
  have Q3 : PT e v2 v3 t3 1 [⟨false, SP e + 0x58, 8⟩] [] := h.pt1 l_cmpD p3 pc2 l2 (h.Cr_at c2 pc2).text rfl rfl
    (by simp only [cmpD, ssz_subtree_root.accessOf_cmpRM]; rw [c2.rsp])
  have c3 : Cr e m a P lv w i s (used0 + step) acc v3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have ae3 : Cc.ae.eval v3.flags = false := by
    rw [fl3, ssz_get_generalized_index.ae_sub, rg2, ra1, mm2, mem1, c1.rsp]
    rw [show SP e + (0x58 : Val) = SP e + BitVec.ofNat 64 88 from rfl, c.dW,
      toNat_ofNat_lt (x := step) (by omega), toNat_ofNat_lt hd]
    exact decide_eq_false (by omega)
  obtain ⟨t4, v4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_jae38b (jae38b_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  have Q4 := h.jcc_pt l_jae38b (h.Cr_at c3 pc3) p4
  have qq : PT e u v4 _ 5 (accTG e) [] := (((X1.append Q2).append Q3).append Q4).congr rfl rfl (by
    rw [cmpT_access u c.cr.live, c.cr.rsp]; simp [accTG]) (by simp)
  exact ⟨v, cv, mv, rp, rax, _, p.pt qq⟩

/-- Accesses of `turnB`. -/
def accTC (e : Env) : List DataAccess :=
  [⟨true, SP e + 0x48, 8⟩, ⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x40, 8⟩, ⟨true, SP e + 0x40, 8⟩]

/-- `turnB` (offsets 501 to 543) as an exact piece. -/
theorem turn_core_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray}
    {T step q : Nat} {u v : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At36 e m a P lv w i s used0 acc T step q u) (hs : step < T) (hdp : step < (refL m a i s).depth)
    (cv : Cr e m a P lv w i s (used0 + step) acc v) (mv : v.mem = u.mem) (rip : v.rip = pcAt e.link 501)
    (rax : v.regs.get .rax = nv step) :
    ∃ tr g, BPiece e m a v g tr 11 ∧ Cr1 e m a P lv w i s (used0 + step) acc g ∧ g.rip = pcAt e.link 543 ∧
      g.regs.get .rax = nv (qNext m a T step q) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv (qNext m a T step q) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1) ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T ∧
      g.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth ∧ PT e v g tr 11 (accTC e) [] ∧
      LvK lv v g := by
  obtain ⟨tr, g, p, kb, r⟩ := h.turn_core hb hbig c hs hdp cv mv rip rax
  have rr := h.room
  have text := h.inv_text cv.inv
  have a72 : v.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [cv.rsp]; rfl
  have a64 : v.regs.get .rsp + 0x40 = SP e + BitVec.ofNat 64 64 := by rw [cv.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 184) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t, X⟩ := pt_block e 501 turnB l_turnB v rip
    (turnB_straight v cv.live e.link text (by rw [a72]; exact ta 72 (by omega)) (by rw [a64]; exact ta 64 (by omega)))
    (plain_of _ (by decide))
  have q := p.pt (X.congr rfl (rfl : turnB.length = 11) rfl rfl)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := r
  refine ⟨tr, g, p, r1, r2, r3, r4, r5, r6, r7, q.congr rfl rfl ?_ rfl, LvK.of_sb kb⟩
  rw [turnB_access v cv.live, cv.rsp]
  rfl

/-- `cmp $0, 0x38(%rsp); je` at 543 and 549 of a turn as an exact piece. -/
theorem turn_cond_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {g : Cpu} (hP : P ≤ 1)
    (cg : Cr1 e m a P lv w i s used acc g) (rip : g.rip = pcAt e.link 543) :
    ∃ x tr, Cr1 e m a P lv w i s used acc x ∧ x.mem = g.mem ∧ x.regs = g.regs ∧
      x.rip = pcAt e.link (if P = 0 then 482 else 551) ∧ PT e g x tr 2 [⟨false, SP e + 0x38, 8⟩] [] := by
  obtain ⟨t3, g3, p3, a3, rg3, mm3, e3, _⟩ := h.pass_cmp hP l_passC (cg.at h rip) cg.pass
  have q3 := h.pass_pt l_passC (cg.at h rip) p3
  have c3 := cg.same a3.live a3.df rg3 mm3
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_je36 (je36_target e.link) (by decide) a3
  have q4 := h.jcc_pt l_je36 a3 p4
  have c4 := c3.same l4 (by rw [fl4]; exact a3.df) rg4 mm4
  rw [e3] at pc4
  have qq : PT e g g4 _ 2 [⟨false, SP e + 0x38, 8⟩] [] := (q3.append q4).congr rfl rfl (by simp) (by simp)
  by_cases qP : P = 0
  · rw [decide_eq_true qP, if_pos rfl] at pc4
    exact ⟨g4, _, c4, by rw [mm4, mm3], by rw [rg4, rg3], by rw [if_pos qP]; exact pc4, qq⟩
  · rw [decide_eq_false qP, if_neg (by decide)] at pc4
    exact ⟨g4, _, c4, by rw [mm4, mm3], by rw [rg4, rg3], by rw [if_neg qP]; exact pc4, qq⟩

/-- Accesses of `sibB`. -/
def accSib (e : Env) : List DataAccess :=
  [⟨false, SP e + 0x58, 8⟩, ⟨false, SP e + 0x48, 8⟩, ⟨true, SP e + 0x20, 8⟩, ⟨true, SP e + 0x28, 8⟩,
    ⟨false, SP e + 0x68, 8⟩]

/-- Pass 1, offsets 551 to 611 as an exact piece. -/
theorem sib_args_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray}
    {T step q : Nat} {x : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr1 e m a 1 lv w i s (used0 + step) acc x) (rip : x.rip = pcAt e.link 551)
    (hs : step < T) (hdp : step < (refL m a i s).depth) (hT : T = dOf m a - used0) (qlt : q < 2 ^ step)
    (rax : x.regs.get .rax = nv (qNext m a T step q))
    (w64 : x.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv (qNext m a T step q))
    (w72 : x.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1))
    (w80 : x.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T)
    (w88 : x.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth) :
    ∃ tr v, BPiece e m a x v tr 15 ∧
      AtS e m a lv w i s (used0 + step) acc (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1)) 611 v ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv (qNext m a T step q) ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 72) = nv (step + 1) ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T ∧
      v.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth ∧ PT e x v tr 15 (accSib e) [] ∧
      LvK lv x v := by
  obtain ⟨tr, v, p, kb, r⟩ := h.sib_args hb hbig c rip hs hdp hT qlt rax w64 w72 w80 w88
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have text := h.inv_text c.inv
  have a32 : x.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a40 : x.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 184) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t, X⟩ := pt_block e 551 sibB l_sibB x rip
    (sibB_straight x c.live e.link text (by rw [a32]; exact ta 32 (by omega)) (by rw [a40]; exact ta 40 (by omega)))
    (plain_of _ (by decide))
  have q := p.pt (X.congr rfl (rfl : sibB.length = 15) rfl rfl)
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  refine ⟨tr, v, p, r1, r2, r3, r4, r5, q.congr rfl rfl ?_ rfl, LvK.of_sb kb⟩
  rw [sibB_access x c.live, c.rsp]
  rfl

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- Label 35 to label 36 in both runs. -/
theorem Pr.tree_entry (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (rip₁ : u₁.rip = pcAt e₁.link 443) (rip₂ : u₂.rip = pcAt e₂.link 443) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ At36 e₁ m₁ a P lv w i s used acc₁ (dOf m₁ a - used) 0 0 v₁ ∧
      At36 e₂ m₂ a P lv w i s used acc₂ (dOf m₂ a - used) 0 0 v₂ ∧ LvK lv u₁ v₁ ∧ LvK lv u₂ v₂ := by
  obtain ⟨t₁, v₁, p₁, a₁, X₁, k₁⟩ := pr.h₁.tree_entry_pt hb₁ hbig₁ c₁ rip₁
  obtain ⟨t₂, v₂, p₂, a₂, X₂, k₂⟩ := pr.h₂.tree_entry_pt hb₂ hbig₂ c₂ rip₂
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.treeAcc; rw [pr.sp_eq]) rfl), a₁, a₂, k₁, k₂⟩

/-- Label 36 to label 38 in both runs (the loop ends the same way in both). -/
theorem Pr.tree_exit {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc₁ acc₂ : List ByteArray} {T step q : Nat}
    {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q u₁) (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q u₂)
    (hn : ¬(step < T ∧ step < (refL m₁ a i s).depth)) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ At38 e₁ m₁ a P lv w i s (used0 + step) acc₁ q T v₁ ∧
      At38 e₂ m₂ a P lv w i s (used0 + step) acc₂ q T v₂ ∧ LvK lv u₁ v₁ ∧ LvK lv u₂ v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, a₁, X₁, k₁⟩ := pr.h₁.tree_exit_pt c₁ hn
  obtain ⟨t₂, v₂, a₂, X₂, k₂⟩ := pr.h₂.tree_exit_pt c₂ (by rw [rl]; exact hn)
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accTX; rw [pr.sp_eq]) rfl), a₁, a₂, k₁, k₂⟩

/-- Label 36 when the loop goes on, offsets 482 to 501, in both runs. -/
theorem Pr.tree_go {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc₁ acc₂ : List ByteArray} {T step q : Nat}
    {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q u₁) (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q u₂)
    (hs : step < T) (hdp : step < (refL m₁ a i s).depth) :
    ∃ v₁ v₂, Cr e₁ m₁ a P lv w i s (used0 + step) acc₁ v₁ ∧
      Cr e₂ m₂ a P lv w i s (used0 + step) acc₂ v₂ ∧ v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧
      v₁.rip = pcAt e₁.link 501 ∧ v₂.rip = pcAt e₂.link 501 ∧ v₁.regs.get .rax = nv step ∧
      v₂.regs.get .rax = nv step ∧ BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨v₁, c₁', m₁', r₁, x₁, t₁, X₁⟩ := pr.h₁.tree_go_pt c₁ hs hdp
  obtain ⟨v₂, c₂', m₂', r₂, x₂, t₂, X₂⟩ := pr.h₂.tree_go_pt c₂ hs (by rw [rl]; exact hdp)
  exact ⟨v₁, v₂, c₁', c₂', m₁', m₂', r₁, r₂, x₁, x₂,
    BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accTG; rw [pr.sp_eq]) rfl)⟩

/-- `turnB` in both runs. -/
theorem Pr.turn_core (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc₁ acc₂ : List ByteArray} {T step q : Nat} {u₁ u₂ v₁ v₂ : Cpu}
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q u₁) (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q u₂)
    (hs : step < T) (hdp : step < (refL m₁ a i s).depth)
    (cv₁ : Cr e₁ m₁ a P lv w i s (used0 + step) acc₁ v₁) (cv₂ : Cr e₂ m₂ a P lv w i s (used0 + step) acc₂ v₂)
    (mv₁ : v₁.mem = u₁.mem) (mv₂ : v₂.mem = u₂.mem) (rip₁ : v₁.rip = pcAt e₁.link 501)
    (rip₂ : v₂.rip = pcAt e₂.link 501) (rax₁ : v₁.regs.get .rax = nv step) (rax₂ : v₂.regs.get .rax = nv step) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a v₁ g₁ v₂ g₂ ∧ Cr1 e₁ m₁ a P lv w i s (used0 + step) acc₁ g₁ ∧
      Cr1 e₂ m₂ a P lv w i s (used0 + step) acc₂ g₂ ∧ g₁.rip = pcAt e₁.link 543 ∧ g₂.rip = pcAt e₂.link 543 ∧
      g₁.regs.get .rax = nv (qNext m₁ a T step q) ∧ g₂.regs.get .rax = nv (qNext m₁ a T step q) ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q) ∧
      g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q) ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 72) = nv (step + 1) ∧
      g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 72) = nv (step + 1) ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 80) = nv T ∧ g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 80) = nv T ∧
      g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 88) = nv (refL m₁ a i s).depth ∧
      g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 88) = nv (refL m₁ a i s).depth ∧ LvK lv v₁ g₁ ∧ LvK lv v₂ g₂ := by
  have rl := pr.refL_same sa
  have qn : qNext m₂ a T step q = qNext m₁ a T step q := by unfold qNext; rw [pr.index_same]
  obtain ⟨t₁, g₁, p₁, k₁, r₁, x₁, w64₁, w72₁, w80₁, w88₁, X₁, K₁⟩ := pr.h₁.turn_core_pt hb₁ hbig₁ c₁ hs hdp cv₁ mv₁ rip₁ rax₁
  obtain ⟨t₂, g₂, p₂, k₂, r₂, x₂, w64₂, w72₂, w80₂, w88₂, X₂, K₂⟩ :=
    pr.h₂.turn_core_pt hb₂ hbig₂ c₂ hs (by rw [rl]; exact hdp) cv₂ mv₂ rip₂ rax₂
  rw [qn] at x₂ w64₂
  rw [rl] at w88₂
  exact ⟨g₁, g₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accTC; rw [pr.sp_eq]) rfl), k₁, k₂, r₁, r₂,
    x₁, x₂, w64₁, w64₂, w72₁, w72₂, w80₁, w80₂, w88₁, w88₂, K₁, K₂⟩

/-- `cmp $0, 0x38(%rsp); je` of a turn in both runs. -/
theorem Pr.turn_cond {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {g₁ g₂ : Cpu}
    (hP : P ≤ 1) (c₁ : Cr1 e₁ m₁ a P lv w i s used acc₁ g₁) (c₂ : Cr1 e₂ m₂ a P lv w i s used acc₂ g₂)
    (rip₁ : g₁.rip = pcAt e₁.link 543) (rip₂ : g₂.rip = pcAt e₂.link 543) :
    ∃ x₁ x₂, BTwo e₁ e₂ m₁ m₂ a g₁ x₁ g₂ x₂ ∧ Cr1 e₁ m₁ a P lv w i s used acc₁ x₁ ∧
      Cr1 e₂ m₂ a P lv w i s used acc₂ x₂ ∧ x₁.mem = g₁.mem ∧ x₂.mem = g₂.mem ∧ x₁.regs = g₁.regs ∧
      x₂.regs = g₂.regs ∧ x₁.rip = pcAt e₁.link (if P = 0 then 482 else 551) ∧
      x₂.rip = pcAt e₂.link (if P = 0 then 482 else 551) := by
  obtain ⟨x₁, t₁, k₁, m₁', g₁', r₁, X₁⟩ := pr.h₁.turn_cond_pt hP c₁ rip₁
  obtain ⟨x₂, t₂, k₂, m₂', g₂', r₂, X₂⟩ := pr.h₂.turn_cond_pt hP c₂ rip₂
  exact ⟨x₁, x₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), k₁, k₂, m₁', m₂', g₁', g₂', r₁, r₂⟩

/-- Pass 1, offsets 551 to 611, in both runs. -/
theorem Pr.sib_args (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc₁ acc₂ : List ByteArray} {T step q : Nat} {x₁ x₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) (hbig₂ : 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : Cr1 e₁ m₁ a 1 lv w i s (used0 + step) acc₁ x₁) (c₂ : Cr1 e₂ m₂ a 1 lv w i s (used0 + step) acc₂ x₂)
    (rip₁ : x₁.rip = pcAt e₁.link 551) (rip₂ : x₂.rip = pcAt e₂.link 551)
    (hs : step < T) (hdp : step < (refL m₁ a i s).depth) (hT : T = dOf m₁ a - used0) (qlt : q < 2 ^ step)
    (rax₁ : x₁.regs.get .rax = nv (qNext m₁ a T step q)) (rax₂ : x₂.regs.get .rax = nv (qNext m₁ a T step q))
    (w64₁ : x₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q))
    (w64₂ : x₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q))
    (w72₁ : x₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 72) = nv (step + 1))
    (w72₂ : x₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 72) = nv (step + 1))
    (w80₁ : x₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 80) = nv T)
    (w80₂ : x₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 80) = nv T)
    (w88₁ : x₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 88) = nv (refL m₁ a i s).depth)
    (w88₂ : x₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 88) = nv (refL m₁ a i s).depth) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a x₁ v₁ x₂ v₂ ∧
      AtS e₁ m₁ a lv w i s (used0 + step) acc₁ (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1)) 611 v₁ ∧
      AtS e₂ m₂ a lv w i s (used0 + step) acc₂ (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1)) 611 v₂ ∧
      v₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q) ∧
      v₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 64) = nv (qNext m₁ a T step q) ∧
      v₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 72) = nv (step + 1) ∧
      v₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 72) = nv (step + 1) ∧
      v₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 80) = nv T ∧ v₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 80) = nv T ∧
      v₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 88) = nv (refL m₁ a i s).depth ∧
      v₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 88) = nv (refL m₁ a i s).depth ∧ LvK lv x₁ v₁ ∧ LvK lv x₂ v₂ := by
  have rl := pr.refL_same sa
  have dd := pr.dOf_same
  have ii := pr.index_same
  have qn : qNext m₂ a T step q = qNext m₁ a T step q := by unfold qNext; rw [ii]
  have sl : sibLo m₂ a i s T step q = sibLo m₁ a i s T step q := by unfold sibLo; rw [qn, rl]
  obtain ⟨t₁, v₁, p₁, k₁, r64₁, r72₁, r80₁, r88₁, X₁, K₁⟩ :=
    pr.h₁.sib_args_pt hb₁ hbig₁ c₁ rip₁ hs hdp hT qlt rax₁ w64₁ w72₁ w80₁ w88₁
  obtain ⟨t₂, v₂, p₂, k₂, r64₂, r72₂, r80₂, r88₂, X₂, K₂⟩ := pr.h₂.sib_args_pt hb₂ hbig₂ c₂ rip₂ hs (by rw [rl]; exact hdp)
    (by rw [dd]; exact hT) qlt (by rw [qn]; exact rax₂) (by rw [qn]; exact w64₂) w72₂ w80₂ (by rw [rl]; exact w88₂)
  rw [qn, sl, rl] at *
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.accSib; rw [pr.sp_eq]) rfl), k₁, k₂, r64₁, r64₂,
    r72₁, r72₂, r80₁, r80₂, r88₁, r88₂, K₁, K₂⟩

end

end Ssz.X86_64.ssz_build_proof
