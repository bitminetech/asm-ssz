import SszProofs.X86_64.ssz_build_proof.PubSpine2

/-! The spine of `ssz_build_proof` for both runs, part 3: the step to the next level (`Pr.spine_next`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of mixMem)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A store of a word to the frame keeps the `Level` bytes. -/
theorem lvK_store (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Cr e m a P lv w i s used acc u) (o : Nat) (ho : o + 8 ≤ 96 ∨ (128 ≤ o ∧ o + 8 ≤ 152)) (x : Val)
    {v : Cpu} (hm : v.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 o) x) :
    ∀ j < 80, v.mem.read (nv (lv + j)) = u.mem.read (nv (lv + j)) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have f1 := (h.fstore hb c.inv o ho x).2.1
  intro j hj
  rw [hm]; exact f1 _ (h.scr_w _ (by omega) (by omega))

theorem spine_tail_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lw' lo' d : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s k acc u) (rip : u.rip = pcAt e.link 1226)
    (hcx : u.regs.get .rcx = nv d) (hd : d + 2 < 2 ^ 64)
    (loW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw')
    (hd' : (refL m a i s).depth = depthSpine) (lf : lw' < 2 ^ 64)
    (rel : SpRel (refL m a i s).count lw' lo' (d + 2)) :
    ∃ tr v, BPiece e m a u v tr 3 ∧ SpIn e m a P lv w i s k acc lw' lo' (d + 2) v ∧ LvK lv u v ∧
      PT e u v tr 3 [⟨true, SP e + BitVec.ofNat 64 88, 8⟩] [] := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have text := h.inv_text c.inv
  have a58 : u.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1226 b1226 l_b1226 u rip
    (spNext_straight u c.live e.link text (by rw [a58, h.sp_add 88 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [spNext_access u c.live, a58]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj ⊢
      left; exact h.stk 88 j (by omega) hj)
    (fun x hx => by rw [spNext_rsp u c.live x hx, c.rsp]; exact h.dsp)
  have X1 := h.blk_pt l_b1226 p1 rip (spNext_straight u c.live e.link text (by rw [a58, h.sp_add 88 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (A := [⟨true, SP e + BitVec.ofNat 64 88, 8⟩]) (by rw [spNext_access u c.live, a58])
  obtain ⟨l1, rip1, mem1, fl1, rcx1, rest1⟩ := spNext_facts u c.live
  generalize hs1 : runBlock b1226 u = v at p1 X1 l1 rip1 mem1 fl1 rcx1 rest1
  have hm : v.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 88) (nv (d + 2)) := by
    rw [mem1, a58, hcx]; congr 1; exact (BitVec.ofNat_add d 2).symm
  have crv : Cr e m a P lv w i s k acc v :=
    h.cr_fstore hb hbig c l1 (by rw [fl1]; exact c.df)
      (fun g hg => rest1 g (by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) 88 (Or.inl (by omega))
      (Or.inl (by omega)) _ hm
  obtain ⟨i1, o1, f1, b1, e1⟩ := h.fstore hb c.inv 88 (Or.inl (by omega)) (nv (d + 2))
  obtain ⟨t2, g2, p2, a2, rg2, mm2, -⟩ := h.jmp_piece l_j1235 (j1235_target e.link) (by decide)
    (h.Cr_at crv (by rw [rip1, rip, pcOf_next]))
  have w128 : v.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw' := by
    rw [hm, f1 128 (by omega) (by omega)]; exact loW
  have w88 : v.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (d + 2) := by rw [hm]; exact e1
  have X2 := h.jmp_pt l_j1235 (h.Cr_at crv (by rw [rip1, rip, pcOf_next])) p2
  exact ⟨_, g2, p1.append p2,
    ⟨crv.same a2.live a2.df (fun g' _ => by rw [rg2]) mm2, a2.rip, by rw [mm2]; exact w128, by rw [mm2]; exact w88,
      hd', lf, hd, rel⟩, fun j hj => by rw [mm2]; exact (h.lvK_store hb c 88 (Or.inl (by omega)) _ hm) j hj,
    ((X1.append X2).congr rfl (rfl : b1226.length + 1 = 3) (by simp) (by simp))⟩


theorem spine_next_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sn e m a P lv w i s k acc lw lo d u) (rip : u.rip = pcAt e.link 1200) :
    ∃ tr v n, BPiece e m a u v tr n ∧
      SpIn e m a P lv w i s k acc (if d < 64 then lo + 2 ^ d else 2 ^ 64 - 1) (lo + 2 ^ d) (d + 2) v ∧ LvK lv u v ∧
      ((d < 64 ∧ n = b1200.length + 1 + 3 ∧
          PT e u v tr n [⟨false, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 128, 8⟩,
            ⟨true, SP e + BitVec.ofNat 64 88, 8⟩] []) ∨
       (¬ d < 64 ∧ n = b1200.length + 1 + 1 + 3 ∧
          PT e u v tr n [⟨false, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 128, 8⟩,
            ⟨true, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 88, 8⟩] [])) := by
  obtain ⟨hlo, kk, hk32, hdk, hlok⟩ := c.rel1
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have cl := count_lt64 c.cr.st
  have text := h.inv_text c.cr.inv
  have a80 : u.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c.cr.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1200 b1200 l_b1200 u rip
    (spAdd_straight u c.cr.live e.link text (by rw [a80, h.sp_add 128 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [spAdd_access u c.cr.live, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢ <;> (left; exact h.stk 128 j (by omega) hj))
    (fun x hx => by rw [spAdd_rsp u c.cr.live x hx, c.cr.rsp]; exact h.dsp)
  have X1 := h.blk_pt l_b1200 p1 rip (spAdd_straight u c.cr.live e.link text (by rw [a80, h.sp_add 128 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (A := [⟨false, SP e + BitVec.ofNat 64 128, 8⟩, ⟨true, SP e + BitVec.ofNat 64 128, 8⟩])
    (by rw [spAdd_access u c.cr.live, a80])
  obtain ⟨l1, rip1, mem1, fl1, rg1⟩ := spAdd_facts u c.cr.live
  generalize hs1 : runBlock b1200 u = g1 at p1 X1 l1 rip1 mem1 fl1 rg1
  have hm : g1.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 128)
      (u.mem.readSize .q (SP e + BitVec.ofNat 64 128) + u.regs.get .rdx) := by rw [mem1, a80]
  have cr1 : Cr e m a P lv w i s k acc g1 :=
    h.cr_fstore hb hbig c.cr l1 (by rw [fl1, df_sub, df_add]; exact c.cr.df) (fun g _ => by rw [rg1]) 128
      (Or.inr ⟨by omega, by omega⟩) (Or.inl (by omega)) _ hm
  obtain ⟨i1, o1, f1, b1, e1⟩ := h.fstore hb c.cr.inv 128 (Or.inr ⟨by omega, by omega⟩)
    (u.mem.readSize .q (SP e + BitVec.ofNat 64 128) + u.regs.get .rdx)
  have w1 : g1.mem.readSize .q (SP e + BitVec.ofNat 64 128) =
      nv lw + (1#64 <<< (d % 64)) := by rw [hm, e1, c.loW, c.rdx]
  have f88 : g1.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d := by
    rw [hm, f1 88 (by omega) (by omega)]; exact c.dW
  have bz : Cc.b.eval g1.flags = decide (d < 64) := by
    rw [fl1, ssz_get_generalized_index.b_sub, c.rcx, toNat_ofNat_lt c.df]; rfl
  have a1 : At e (1200 + 12) g1 := h.Cr_at cr1 (by rw [rip1, rip, pcOf_next])
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j1212 (j1212_target e.link) (by decide) a1
  have X2 := h.jcc_pt l_j1212 a1 p2
  have cr2 : Cr e m a P lv w i s k acc g2 := cr1.same l2 (by rw [fl2]; exact cr1.df) (fun g _ => by rw [rg2]) mm2
  have K12 : ∀ j < 80, g2.mem.read (nv (lv + j)) = u.mem.read (nv (lv + j)) := fun j hj => by
    rw [mm2]; exact (h.lvK_store hb c.cr 128 (Or.inr ⟨by omega, by omega⟩) _ hm) j hj
  rw [bz] at pc2
  have rcx2 : g2.regs.get .rcx = nv d := by rw [rg2, rg1]; exact c.rcx
  have w2 : g2.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw + (1#64 <<< (d % 64)) := by rw [mm2]; exact w1
  have hdl : d ≤ 64 := by omega
  by_cases hd : d < 64
  · rw [decide_eq_true hd, if_pos rfl] at pc2
    have sp1 : spineLo (kk + 1) = lo + 2 ^ d := by
      rw [spineLo_succ, ← hlok, hdk, pow_two_mul]
    have lo1 : lo + 2 ^ d < 2 ^ 64 := by rw [← sp1]; exact spineLo_lt64 _ (by omega)
    obtain ⟨t3, v, p3, sp, K3, X3⟩ := h.spine_tail_pt hb hbig cr2 pc2 rcx2 (by omega) (lw' := lo + 2 ^ d) (lo' := lo + 2 ^ d)
      (by rw [w2, one_shl_val d hd, hlo, ← BitVec.ofNat_add, Nat.add_comm]) c.hd lo1
      (Or.inl ⟨rfl, kk + 1, by omega, by omega, sp1.symm⟩)
    rw [if_pos hd]
    exact ⟨_, v, _, (p1.append p2).append p3, sp, fun j hj => (K3 j hj).trans (K12 j hj),
      Or.inl ⟨hd, rfl, ((X1.append X2).append X3).congr rfl rfl (by simp) (by simp)⟩⟩
  · rw [decide_eq_false hd, if_neg (by decide)] at pc2
    have d64 : d = 64 := by omega
    have a2 : At e 1214 g2 := h.Cr_at cr2 (by rw [pc2])
    obtain ⟨t3, g3, p3, l3, pc3, mem3, fl3, rg3⟩ := h.stI_piece (disp := 0x80) (imm := 0xffffffffffffffff) (o := 128) rfl
      (by omega) l_b1214' a2
    have X3 := h.pt1 l_b1214' p3 a2.rip a2.live a2.text rfl rfl (A := [⟨true, SP e + BitVec.ofNat 64 128, 8⟩])
      (by rw [accessOf_storeImm, cr2.rsp]; rfl)
    have cr3 : Cr e m a P lv w i s k acc g3 :=
      h.cr_fstore hb hbig cr2 l3 (by rw [fl3]; exact cr2.df) (fun g _ => by rw [rg3]) 128
        (Or.inr ⟨by omega, by omega⟩) (Or.inl (by omega)) _ mem3
    obtain ⟨i3, o3, f3, b3, e3⟩ := h.fstore hb cr2.inv 128 (Or.inr ⟨by omega, by omega⟩) 0xffffffffffffffff
    obtain ⟨t4, v, p4, sp, K4, X4⟩ := h.spine_tail_pt hb hbig cr3 (by rw [pc3]) (by rw [rg3]; exact rcx2) (by omega)
      (lw' := 2 ^ 64 - 1) (lo' := lo + 2 ^ d)
      (by rw [mem3, e3]; rfl) c.hd (by omega)
      (Or.inr ⟨rfl, by rw [d64]; omega⟩)
    rw [if_neg hd]
    have K23 : ∀ j < 80, g3.mem.read (nv (lv + j)) = g2.mem.read (nv (lv + j)) :=
      h.lvK_store hb cr2 128 (Or.inr ⟨by omega, by omega⟩) _ mem3
    exact ⟨_, v, _, ((p1.append p2).append p3).append p4, sp,
      fun j hj => ((K4 j hj).trans (K23 j hj)).trans (K12 j hj),
      Or.inr ⟨hd, rfl, (((X1.append X2).append X3).append X4).congr rfl rfl (by simp) (by simp)⟩⟩


end Setup


section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The step to the next level of a spine, in both runs. -/
theorem Pr.spine_next (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {k : Nat}
    {acc₁ acc₂ : List ByteArray} {lw lo d : Nat} {u₁ u₂ : Cpu}
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (lvb : LvB lv u₁ u₂)
    (c₁ : Sn e₁ m₁ a P lv w i s k acc₁ lw lo d u₁) (c₂ : Sn e₂ m₂ a P lv w i s k acc₂ lw lo d u₂)
    (rip₁ : u₁.rip = pcAt e₁.link 1200) (rip₂ : u₂.rip = pcAt e₂.link 1200) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      SpIn e₁ m₁ a P lv w i s k acc₁ (if d < 64 then lo + 2 ^ d else 2 ^ 64 - 1) (lo + 2 ^ d) (d + 2) v₁ ∧
      SpIn e₂ m₂ a P lv w i s k acc₂ (if d < 64 then lo + 2 ^ d else 2 ^ 64 - 1) (lo + 2 ^ d) (d + 2) v₂ := by
  obtain ⟨t₁, v₁, n₁, p₁, s₁, K₁, k₁⟩ := pr.h₁.spine_next_pt hb₁ hbig₁ c₁ rip₁
  obtain ⟨t₂, v₂, n₂, p₂, s₂, K₂, k₂⟩ := pr.h₂.spine_next_pt hb₂ hbig₂ c₂ rip₂
  have lv' : LvB lv v₁ v₂ := lvb.keep K₁ K₂
  rcases k₁ with ⟨q₁, N₁, X₁⟩ | ⟨q₁, N₁, X₁⟩ <;> rcases k₂ with ⟨q₂, N₂, X₂⟩ | ⟨q₂, N₂, X₂⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl (N₂.trans N₁.symm) (by rw [pr.sp_eq]) rfl), lv', s₁, s₂⟩
  · exact absurd q₁ q₂
  · exact absurd q₂ q₁
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl (N₂.trans N₁.symm) (by rw [pr.sp_eq]) rfl), lv', s₁, s₂⟩

end

end Ssz.X86_64.ssz_build_proof
