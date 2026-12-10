import SszProofs.X86_64.ssz_build_proof.PubSpine1
import SszProofs.X86_64.ssz_build_proof.PubLoop

/-! The spine of `ssz_build_proof` for both runs, part 2: the right turn (`Pr.spine_right`). -/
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

/-- Offsets 1142 to 1150/1200: the pass check of a right turn. -/
theorem sright_pre_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : Cpu}
    (hP : P ≤ 1) (c : Sp e m a P lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1142)
    (hlt : lw < (refL m a i s).count) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ v.mem = u.mem ∧
      PT e u v tr 2 [⟨false, SP e + 0x38, 8⟩] [] ∧
      ((P = 0 ∧ v.rip = pcAt e.link 1200 ∧ ∀ acc', Sn e m a P lv w i s (used + 1) acc' lw lo d v) ∨
       (P = 1 ∧ v.rip = pcAt e.link 1150 ∧ Sp e m a P lv w i s used acc lw lo d v)) := by
  obtain ⟨t1, g1, p1, a1, rg1, mm1, fl1e, fl1n⟩ := h.pass_cmp hP l_b1142 (h.Sp_at c rip) c.pass
  have X1 := h.pass_pt l_b1142 (h.Sp_at c rip) p1
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j1148 (j1148_target e.link) (by decide) a1
  have X2 := h.jcc_pt l_j1148 a1 p2
  have c2 : Sp e m a P lv w i s used acc lw lo d g2 :=
    c.same l2 (by rw [fl2]; exact a1.df) (by rw [rg2, rg1]) (by rw [mm2, mm1])
  rw [fl1e] at pc2
  have XX : PT e u g2 _ 2 [⟨false, SP e + 0x38, 8⟩] [] := (X1.append X2).congr rfl rfl (by simp) (by simp)
  by_cases hP0 : P = 0
  · rw [decide_eq_true hP0, if_pos rfl] at pc2
    exact ⟨_, _, p1.append p2, by rw [mm2, mm1], XX, Or.inl ⟨hP0, pc2, fun acc' =>
      c2.toSn hlt acc' (fun h1 => absurd (hP0.symm.trans h1) (by decide))
        (fun h1 => absurd (hP0.symm.trans h1) (by decide))⟩⟩
  have hP1 : P = 1 := by omega
  rw [decide_eq_false hP0, if_neg (by decide)] at pc2
  exact ⟨_, _, p1.append p2, by rw [mm2, mm1], XX, Or.inr ⟨hP1, pc2, c2⟩⟩

theorem sright_args_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a 1 lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1150)
    (hlo : lw = lo) (hk : ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = spineLo k) :
    ∃ tr v, BPiece e m a u v tr 7 ∧ AtS e m a lv w i s used acc lo d 1182 v ∧
      (∀ k, k + 8 ≤ 200 → 48 ≤ k → v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k)) ∧
      LvK lv u v ∧
      PT e u v tr 7 [⟨false, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 32, 8⟩,
        ⟨true, SP e + BitVec.ofNat 64 40, 8⟩] [] := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨k, hk32, hdk, hlok⟩ := hk
  have rr := h.room
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a20 : u.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1150 b1150 l_b1150 u rip
    (rightB2_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [rightB2_access u c.live, a20, a28, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 128 j (by omega) hj
      · left; exact h.stk 32 j (by omega) hj
      · left; exact h.stk 40 j (by omega) hj)
    (fun x hx => by rw [rightB2_rsp u c.live x hx, c.rsp]; exact h.dsp)
  have X1 := h.blk_pt l_b1150 p1 rip (rightB2_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))) (plain_of _ (by decide))
    (A := [⟨false, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 32, 8⟩, ⟨true, SP e + BitVec.ofNat 64 40, 8⟩])
    (by rw [rightB2_access u c.live, a20, a28, a80])
  obtain ⟨l1, rip1, mem1, fl1, rdi', rsi', rdx', rcx', rest⟩ := rightB2_facts u c.live
  generalize hs1 : runBlock b1150 u = v at p1 X1 l1 rip1 mem1 fl1 rdi' rsi' rdx' rcx' rest
  have g (r : GPR) (n0 : r ≠ .rax) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) :
      v.regs.get r = u.regs.get r := rest r n0 n1 n2 n3 n4
  have dle : d ≤ 64 := by omega
  have sp1 : spineLo (k + 1) = lo + 2 ^ d := by
    rw [spineLo_succ, ← hlok, hdk, pow_two_mul]
  have lo1 : lo < 2 ^ 64 := by rw [hlok]; exact spineLo_lt64 k hk32
  have valX : u.mem.readSize .q (u.regs.get .rsp + 0x80) = nv lo := by rw [a80, c.loW, hlo]
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 32) (nv lo) = M1
  have mv : v.mem = M1.writeSize .q (SP e + BitVec.ofNat 64 40) (nv d) := by
    rw [mem1, a20, a28, valX, c.rcx, hM1]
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
  have hdp := c.hd
  have ge (r : GPR) (n0 : r ≠ .rax) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) :
      v.regs.get r = u.regs.get r := g r n0 n1 n2 n3 n4
  refine ⟨_, v, p1, ⟨l1, by rw [fl1]; exact c.df, by rw [rip1, rip, pcOf_next],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    inv1, by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans (c.head rfl).1, (hw _ ⟨by omega, by omega⟩).trans (c.head rfl).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    c.usedLt, c.len rfl,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len rfl]; have := c.usedLt; omega) (c.nodes rfl),
    hbig, by rw [rdi', c.rbx], by rw [rsi', c.r12], by rw [rdx', a20, rg32], by rw [rcx', c.r13],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide), c.r8], ?_, ?_, lo1,
    by rw [hdp]; unfold depthSpine; exact dle,
    Or.inr ⟨hdp, k, hk32, by omega, by omega, by omega, by rw [← hlok]; simp⟩⟩,
    fun k hk h1 => fw k hk (Or.inr h1), (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))), X1.congr rfl (rfl : b1150.length = 7) rfl rfl⟩
  · rw [rg32, mv, h.frame_store 40 32 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [rg40, mv, load_store]


/-- Offsets 1187 to 1200: `rcx := d`, `rdx := 2 ^ d` after the call. -/
theorem sredo_pt {lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lw lo d : Nat} {f : Cpu}
    (cr : Cr e m a 1 lv w i s k acc f) (rip : f.rip = pcAt e.link 1187) (text : TextLoaded e.link f.mem)
    (w88 : f.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d)
    (w128 : f.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw)
    (hd : (refL m a i s).depth = depthSpine) (lf : lw < 2 ^ 64) (df : d < 2 ^ 64)
    (rel1 : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = spineLo k) :
    ∃ tr v, BPiece e m a f v tr 3 ∧ Sn e m a 1 lv w i s k acc lw lo d v ∧ v.rip = pcAt e.link 1200 ∧ v.mem = f.mem ∧
      PT e f v tr 3 [⟨false, SP e + BitVec.ofNat 64 88, 8⟩] [] := by
  obtain ⟨t7, p7⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1187 b1187 l_b1187 f
    rip (redoB_straight f cr.live e.link text) (plain_of _ (by decide)) (by
      rw [redoB_access f cr.live, cr.rsp]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj ⊢
      left; exact h.stk 88 j (by omega) hj)
    (fun x hx => by rw [redoB_rsp f cr.live x hx, cr.rsp]; exact h.dsp)
  have X7 := h.blk_pt l_b1187 p7 rip (redoB_straight f cr.live e.link text) (plain_of _ (by decide))
    (A := [⟨false, SP e + BitVec.ofNat 64 88, 8⟩]) (by rw [redoB_access f cr.live, cr.rsp]; rfl)
  obtain ⟨l7, rip7, mem7, fl7, rcx7, rdx7, rest7⟩ := redoB_facts f cr.live
  generalize hs7 : runBlock b1187 f = v at p7 X7 l7 rip7 mem7 fl7 rcx7 rdx7 rest7
  have r88 : f.mem.readSize .q (f.regs.get .rsp + 0x58) = nv d := by
    rw [cr.rsp, show (0x58 : Val) = BitVec.ofNat 64 88 from rfl]; exact w88
  exact ⟨_, v, p7, ⟨cr.same l7 (by rw [fl7]; exact cr.df)
      (fun g' hg => rest7 g' (by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem7,
    by rw [rcx7, r88], by rw [rdx7, r88, toNat_ofNat_lt df], by rw [mem7]; exact w128, by rw [mem7]; exact w88,
    hd, lf, df, rel1⟩, by rw [rip7, rip, pcOf_next], mem7, X7.congr rfl (rfl : b1187.length = 3) rfl rfl⟩

end Setup


section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- **The right turn of a spine** in both runs, offsets 1142 to 1200. -/
theorem Pr.spine_right (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {lw lo d : Nat} {u₁ u₂ : Cpu} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (lvb : LvB lv u₁ u₂) (c₁ : Sp e₁ m₁ a P lv w i s used acc₁ lw lo d u₁)
    (c₂ : Sp e₂ m₂ a P lv w i s used acc₂ lw lo d u₂) (rip₁ : u₁.rip = pcAt e₁.link 1142)
    (rip₂ : u₂.rip = pcAt e₂.link 1142) (hlt : lw < (refL m₁ a i s).count) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      Sn e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [sibRoot m₁ a i s lo d]) lw lo d v₁ ∧
      Sn e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [sibRoot m₁ a i s lo d]) lw lo d v₂ ∧
      v₁.rip = pcAt e₁.link 1200 ∧ v₂.rip = pcAt e₂.link 1200 := by
  have rl := pr.refL_same sa
  have hlt₂ : lw < (refL m₂ a i s).count := by rw [rl]; exact hlt
  obtain ⟨t₁, g₁, p₁, mm₁, X₁, k₁⟩ := pr.h₁.sright_pre_pt hP c₁ rip₁ hlt
  obtain ⟨t₂, g₂, p₂, mm₂, X₂, k₂⟩ := pr.h₂.sright_pre_pt hP c₂ rip₂ hlt₂
  have T1 := BTwo.of_pt (m₁ := m₁) (m₂ := m₂) (a := a) pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl)
  have lv1 : LvB lv g₁ g₂ := lvb.keep (LvK.of_mem mm₁) (LvK.of_mem mm₂)
  rcases k₁ with ⟨q₁, r₁, s₁⟩ | ⟨q₁, r₁, s₁⟩ <;> rcases k₂ with ⟨q₂, r₂, s₂⟩ | ⟨q₂, r₂, s₂⟩
  · exact ⟨g₁, g₂, T1, lv1, s₁ _, s₂ _, r₁, r₂⟩
  · exfalso; omega
  · exfalso; omega
  subst q₁
  have hb1 := hbig₁ rfl
  have hb2 := hbig₂ rfl
  obtain ⟨hlo, k, hk32, hdk, hlok⟩ := c₁.rel1 hlt
  obtain ⟨tA₁, vA₁, pA₁, aA₁, fwA₁, KA₁, XA₁⟩ := pr.h₁.sright_args_pt hb₁ hb1 s₁ r₁ hlo ⟨k, hk32, hdk, hlok⟩
  obtain ⟨tA₂, vA₂, pA₂, aA₂, fwA₂, KA₂, XA₂⟩ := pr.h₂.sright_args_pt hb₂ hb2 s₂ r₂ hlo ⟨k, hk32, hdk, hlok⟩
  have T2 := BTwo.of_pt (m₁ := m₁) (m₂ := m₂) (a := a) pr.E XA₁ (XA₂.congr rfl rfl (by rw [pr.sp_eq]) rfl)
  have lv2 := lv1.keep KA₁ KA₂
  obtain ⟨f₁, f₂, T3, cr₁, cr₂, rp₁, rp₂, sm₁, sm₂, lv3⟩ := pr.call_sub hb₁ hb₂ (d := 0xfffffffffffff40d) l_c1182
    c1182_target ⟨_, l_b1187a, rfl⟩ (by decide) sa lv2 aA₁ aA₂
  have w88₁ : f₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 88) = nv d := by
    rw [pr.h₁.fw_sub hb₁ hb1 aA₁.kLt sm₁ rfl 88 (by omega), fwA₁ 88 (by omega) (by omega)]; exact s₁.dW
  have w128₁ : f₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 128) = nv lw := by
    rw [pr.h₁.fw_sub hb₁ hb1 aA₁.kLt sm₁ rfl 128 (by omega), fwA₁ 128 (by omega) (by omega)]; exact s₁.loW
  have w88₂ : f₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 88) = nv d := by
    rw [pr.h₂.fw_sub hb₂ hb2 aA₂.kLt (by rw [pr.nodeAt_same]; exact sm₂) rfl 88 (by omega), fwA₂ 88 (by omega) (by omega)]
    exact s₂.dW
  have w128₂ : f₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 128) = nv lw := by
    rw [pr.h₂.fw_sub hb₂ hb2 aA₂.kLt (by rw [pr.nodeAt_same]; exact sm₂) rfl 128 (by omega), fwA₂ 128 (by omega) (by omega)]
    exact s₂.loW
  obtain ⟨tR₁, vR₁, pR₁, sn₁, rr₁, mR₁, XR₁⟩ := pr.h₁.sredo_pt cr₁ rp₁ (pr.h₁.inv_text cr₁.inv) w88₁ w128₁ c₁.hd c₁.lf
    c₁.df' (c₁.rel1 hlt)
  obtain ⟨tR₂, vR₂, pR₂, sn₂, rr₂, mR₂, XR₂⟩ := pr.h₂.sredo_pt cr₂ rp₂ (pr.h₂.inv_text cr₂.inv) w88₂ w128₂ c₂.hd c₂.lf
    c₂.df' (c₂.rel1 hlt₂)
  have T4 := BTwo.of_pt (m₁ := m₁) (m₂ := m₂) (a := a) pr.E XR₁ (XR₂.congr rfl rfl (by rw [pr.sp_eq]) rfl)
  exact ⟨vR₁, vR₂, ((T1.append T2).append T3).append T4, lv3.keep (LvK.of_mem mR₁) (LvK.of_mem mR₂), sn₁, sn₂, rr₁, rr₂⟩

end

end Ssz.X86_64.ssz_build_proof
