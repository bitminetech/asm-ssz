import SszProofs.RISCV64.ssz_hash_tree_root.Ctx

/-! `ssz_hash_tree_root`: the run from 0x161e to the `jal` of `ssz_value_level` at 0x1684
(`ctxRun`). -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.VL2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A byte of the slot words is a stack byte. -/
theorem slot_stack (adm : Adm b e m a) (hb : 128 ≤ b) {k : Nat} (hk : k + 8 ≤ 32) {ad : Addr}
    (had : ad = sp1 e + ofN k) {i : Nat} (hi : i < 8) : Machine.stack b e (ad + ofN i) := by
  subst had
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  apply ssz_level_root.stack_below (128 - k - i) (by omega) (by omega) big
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

theorem slotW_stack (adm : Adm b e m a) (hb : 128 ≤ b) : ∀ w ∈ slotW e m a, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  intro w hw i hi
  simp only [slotW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact slot_stack adm hb (k := 0) (by omega) rfl hi
  · exact slot_stack adm hb (k := 8) (by omega) rfl hi
  · exact slot_stack adm hb (k := 16) (by omega) rfl hi

/-- Every store before the first call is a stack byte or a SETUP_CTX byte. -/
theorem w1_in (adm : Adm b e m a) (hb : 128 ≤ b) (hF : a.scratch + 144 ≤ 2 ^ 64) :
    ∀ w ∈ W1 e m a, ∀ i < 8, Machine.stack b e (w.1 + ofN i) ∨ InScr a (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [W1, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · exact Or.inl (enter_stack hb big w hw i hi)
  · exact Or.inr (scrW_in hF e.base w hw i hi)
  · exact Or.inl (slotW_stack adm hb w hw i hi)

/-- The view after SETUP_CTX's first part. -/
def viewC1 (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.root), (21, ofN a.scratch), (10, ofN a.type),
    (18, ofN (nd m a)), (9, ofN (a.scratch + 96))]

set_option maxRecDepth 100000 in
theorem ctxA (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x161e (enterWrites e.cpu) (viewC m a e) 0x1636
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewC1 m a e) A 7 := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have eS := enter_stack (e := e) (by omega) big
  obtain ⟨l1, c1, v1, q1'⟩ := ldOk adm (rd_desc hv (k := 8) (by omega) rfl)
    (desc_away ent adm (by omega) (rd_desc hv (k := 8) (by omega) rfl) (desc_in hv (k := 8) (by omega) rfl)
      (fun w hw i hi => Or.inl (eS w hw i hi)))
    (ad := ofN a.type + 0x8) (by addrEqH)
  have hW2 : ∀ w ∈ enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a))], ∀ i < 8,
      Machine.stack b e (w.1 + ofN i) ∨ InScr a (w.1 + ofN i) := by
    intro w hw i hi
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact Or.inl (eS w hw i hi)
    · exact Or.inr (inScr_of (by omega) (j := 96) (by omega) (by omega) (by addrEqH) hi)
  obtain ⟨l2, c2, v2, q2'⟩ := ldOk adm (rd_desc hv (k := 24) (by omega) rfl)
    (desc_away ent adm (by omega) (rd_desc hv (k := 24) (by omega) rfl) (desc_in hv (k := 24) (by omega) rfl) hW2)
    (ad := ofN a.type + 0x18) (by addrEqH)
  obtain ⟨s1a, s1c, s1q⟩ := st_scr ent adm (by omega) (j := 96) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x0) (by addrEqH)
  obtain ⟨s2a, s2c, s2q⟩ := st_scr ent adm (by omega) (j := 104) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x8) (by addrEqH)
  have C0 : RQ Tr e.base e.cpu (Q b e m a) 0x161e (enterWrites e.cpu) (viewC m a e) 0x161e (enterWrites e.cpu)
      (viewC m a e) [] 0 := ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((((((C0.trans (q1 hf (addiRv at_3e (by imgH) (by decide) rfl (by decide) (v := ofN a.scratch) rfl
      (val := ofN (a.scratch + 96)) (by addrEqH)))).trans
    (q2 hf (load at_42 (by imgH) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hf (addRv at_46 (by imgH) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + nOff m a))
      (by unfold nOff; addrEqH)))).trans
    (q2 hf (store at_48 (by imgH) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hf (load at_4c (by imgH) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q1 hf (addRv at_50 (by imgH) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + fOff m a))
      (by unfold fOff; addrEqH)))).trans
    (q2 hf (store at_52 (by imgH) (by decide) rfl rfl s2a s2c) s2q))
  refine ⟨_, RQ.congrW (RQ.weaken C (by unfold viewC1; wkr)) ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The view after SETUP_CTX. -/
def viewC2 (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.root), (21, ofN a.scratch), (18, ofN (nd m a)),
    (9, ofN (a.scratch + 96))]

set_option maxRecDepth 100000 in
theorem ctxB (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x1636
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewC1 m a e) 0x1668
      (enterWrites e.cpu ++ scrW e.base m a) (viewC2 m a e) A 13 := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  obtain ⟨s3a, s3c, s3q⟩ := st_scr ent adm (by omega) (j := 112) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x10) (by addrEqH)
  obtain ⟨s4a, s4c, s4q⟩ := st_scr ent adm (by omega) (j := 120) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x18) (by addrEqH)
  obtain ⟨s5a, s5c, s5q⟩ := st_scr ent adm (by omega) (j := 128) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x20) (by addrEqH)
  obtain ⟨s6a, s6c, s6q⟩ := st_scr ent adm (by omega) (j := 8) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 8) + 0x0) (by addrEqH)
  obtain ⟨s7a, s7c, s7q⟩ := st_scr ent adm (by omega) (j := 16) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 8) + 0x8) (by addrEqH)
  obtain ⟨s8a, s8c, s8q⟩ := st_scr ent adm (by omega) (j := 24) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 8) + 0x10) (by addrEqH)
  obtain ⟨s9a, s9c, s9q⟩ := st_scr ent adm (by omega) (j := 136) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x28) (by addrEqH)
  have C0 : RQ Tr e.base e.cpu (Q b e m a) 0x1636
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewC1 m a e) 0x1636
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewC1 m a e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C1 := ((((C0.trans (q2 hf (storeZ at_56 (by imgH) (by decide) rfl s3a s3c) s3q)).trans
    (q2 hf (storeZ at_5a (by imgH) (by decide) rfl s4a s4c) s4q)).trans
    (q1 hf (addiRv at_5e (by imgH) (by decide) rfl (by decide) rfl (val := ofN (a.scratch + 8)) (by addrEqH)))).trans
    (q2 hf (store at_62 (by imgH) (by decide) rfl rfl s5a s5c) s5q))
  have C1w := RQ.weaken C1 (R2 := regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.root),
    (21, ofN a.scratch), (18, ofN (nd m a)), (9, ofN (a.scratch + 96)), (5, ofN (a.scratch + 8))]) (by wkr)
  have C := (((((((((C1w.trans (q1 hf (liR at_66 (by imgH) (by decide) rfl (by decide)))).trans
    (q2 hf (store at_6a (by imgH) (by decide) rfl rfl s6a s6c) s6q)).trans
    (q1 hf (liR at_6e (by imgH) (by decide) rfl (by decide)))).trans
    (q2 hf (store at_70 (by imgH) (by decide) rfl rfl s7a s7c) s7q)).trans
    (q1 hf (liR at_74 (by imgH) (by decide) rfl (by decide)))).trans
    (q2 hf (store at_78 (by imgH) (by decide) rfl rfl s8a s8c) s8q)).trans
    (q1 hf (auipcR at_7c (by imgH) (by decide) rfl (by decide)))).trans
    (q1 hf (addiR at_80 (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_84 (by imgH) (by decide) rfl rfl s9a s9c) s9q))
  refine ⟨_, RQ.congrW (RQ.weaken C (by unfold viewC2; wkr)) ?_⟩
  simp only [scrW, zv, List.append_assoc, List.cons_append, List.nil_append]

end

end Ssz.RISCV64.ssz_hash_tree_root
