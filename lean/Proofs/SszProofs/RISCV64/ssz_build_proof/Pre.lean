import SszProofs.RISCV64.ssz_build_proof.Base

/-! `ssz_build_proof` from its entry to the scratch check (offsets 0x1880 to 0x18ca): ENTER 96
(a 192-byte frame), the argument moves, the index load, ROOT_NODE, the two index tests, the
loads of the scratch size and of the root node's `scratch`, and the branch `bltu`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The entry view. -/
def view0 (a : Args) (c : CPU) : Regs :=
  regsOf [(0, 0), (2, c.reg 2), (9, c.reg 9), (18, c.reg 18), (19, c.reg 19), (20, c.reg 20), (21, c.reg 21),
    (22, c.reg 22), (23, c.reg 23), (24, c.reg 24), (25, c.reg 25), (26, c.reg 26),
    (10, ofN a.type), (11, ofN a.value), (12, ofN a.gindex), (13, ofN a.scratch), (14, ofN a.branch)]

theorem listed_enter : ∀ k, k < 11 → localAt (0x1880 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (192 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_2
  | 1, _ => exact at_4
  | 2, _ => exact at_6
  | 3, _ => exact at_8
  | 4, _ => exact at_a
  | 5, _ => exact at_c
  | 6, _ => exact at_e
  | 7, _ => exact at_10
  | 8, _ => exact at_12
  | 9, _ => exact at_14
  | 10, _ => exact at_16

theorem hsv0 (a : Args) (c0 : CPU) : ∀ s : CPU, (∀ x, Tr x = false → s.reg x = c0.reg x) →
    (∀ x v, view0 a c0 x = some v → s.reg x = v) → ∀ k, k < 11 → s.reg (savedReg k) = c0.reg (savedReg k) := by
  intro s fr kn k hk
  match k, hk with
  | 0, _ => exact fr 1 rfl
  | 1, _ => exact kn 9 _ rfl
  | 2, _ => exact kn 18 _ rfl
  | 3, _ => exact kn 19 _ rfl
  | 4, _ => exact kn 20 _ rfl
  | 5, _ => exact kn 21 _ rfl
  | 6, _ => exact kn 22 _ rfl
  | 7, _ => exact kn 23 _ rfl
  | 8, _ => exact kn 24 _ rfl
  | 9, _ => exact kn 25 _ rfl
  | 10, _ => exact kn 26 _ rfl

/-- The entry state is the start of `pre`. -/
theorem st0 {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) :
    St Tr e.base e.cpu 0x1880 [] (view0 a e.cpu) e.cpu := by
  have F := facts ent adm
  refine ⟨adm.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22),
      (23, e.cpu.reg 23), (24, e.cpu.reg 24), (25, e.cpu.reg 25), (26, e.cpu.reg 26),
      (10, ofN a.type), (11, ofN a.value), (12, ofN a.gindex), (13, ofN a.scratch), (14, ofN a.branch)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩,
      ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
      ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩, ⟨by decide, by rw [← F.r14]; rfl⟩⟩) x v hx
  simpa using this

/-- The view after ROOT_NODE (offset 0x18b8). -/
def viewH (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)),
    (10, ofN a.type), (18, ofN (nd m a)), (23, ofN (nd m a))]

/-- The view at the scratch check (offset 0x18ca). -/
def viewC (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)),
    (10, ofN a.type), (18, ofN (nd m a)), (23, ofN (nd m a)), (5, ofN (scr m a)), (6, ofN (nScr m a))]

theorem ndv {m : Bytes} {a : Args} :
    BitVec.ofNat 64 ((ofN (rootI m a)).toNat * (0x48 : Addr).toNat) + ofN (a.type + nOff m a) = ofN (nd m a) := by
  rw [show (ofN (rootI m a)).toNat = rootI m a from toNat_of (u64_lt m _)]
  unfold nd
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (0x48 : Addr).toNat = 72 := rfl
  rw [this]
  omega

set_option maxRecDepth 100000 in
/-- ENTER to the first index test. -/
theorem pre {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x1880 [] (view0 a e.cpu) 0x18b8 (enterWrites e.cpu) (viewH m a e) A 23 := by
  have F := facts ent adm
  have hv := ent.1.1
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (ssz_level_root.stack_below j h0 (by omega) big rfl)).2
  have E : RQ Tr e.base e.cpu (Q b e m a) 0x1880 [] (view0 a e.cpu) 0x1898 (enterWrites e.cpu)
      (Function.update (view0 a e.cpu) 2 (some (e.cpu.reg 2 + -(ofN 192)))) (enterAcc e.base 0x1880 (e.cpu.reg 2)) 12 := by
    refine ⟨enterRun (F := 192) (hsv0 a e.cpu) rfl rfl (by imgB) (by decide) (by decide) (by decide) (by omega) F.spA
      at_0 listed_enter canW, ?_⟩
    intro x hx
    simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact hf _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hf _ _
      · exact ssz_level_root.ok_write_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
  have eS := ssz_hash_tree_root.enter_stack (e := e) (by omega) big
  obtain ⟨l0, c0', v0, q0'⟩ := ldOk adm (rd_gindex ent) (away_stack adm (rd_gindex ent) eS)
    (ad := ofN a.gindex + 0x0) (add0 _)
  obtain ⟨l1, c1, v1, q1'⟩ := ldOk adm (rd_desc hv (k := 8) (by omega) rfl)
    (away_stack adm (rd_desc hv (k := 8) (by omega) rfl) eS) (ad := ofN a.type + 0x8) (by addrEqH)
  obtain ⟨l2, c2, v2, q2'⟩ := ldOk adm (rd_desc hv (k := 40) (by omega) rfl)
    (away_stack adm (rd_desc hv (k := 40) (by omega) rfl) eS) (ad := ofN a.type + 0x28) (by addrEqH)
  have C := (((((((((((E.trans
    (q1 hf (mvR at_18 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1a (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1c (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_1e (by imgB) (by decide) rfl (by decide) rfl l0 c0' v0) q0')).trans
    (q2 hf (load at_22 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hf (addRv at_26 (by imgB) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + nOff m a))
      (by unfold nOff; addrEqH)))).trans
    (q2 hf (load at_28 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q1 hf (liR at_2c (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hf (mulR at_30 (by imgB) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (addRv at_34 (by imgB) (by decide) rfl (by decide) rfl rfl (val := ofN (nd m a)) ndv))).trans
    (q1 hf (mvR at_36 (by imgB) (by decide) rfl (by decide) rfl)))
  exact ⟨_, RQ.weaken C (by unfold viewH; wkr)⟩

theorem tk0 {m : Bytes} {a : Args} : Branch.taken .eq (ofN (index m a)) 0 = decide (index m a = 0) := by
  rw [ssz_value_level.tk_eq' (x := index m a) (u64_lt m _)]; rfl

theorem tk1 {m : Bytes} {a : Args} : Branch.taken .eq (ofN (index m a)) 0x1 = decide (index m a = 1) := by
  rw [ssz_value_level.tk_eq' (x := index m a) (u64_lt m _)]; rfl

/-- Index 0: to `li a0, NOT_A_GINDEX` at 0x1a9e. -/
theorem brZero {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : index m a = 0) :
    RQ Tr e.base e.cpu (Q b e m a) 0x18b8 (enterWrites e.cpu) (viewH m a e) 0x1a9e (enterWrites e.cpu) (viewH m a e)
      [.fetch (e.base + ofN 0x18b8) 4] 1 :=
  q1 (fun _ _ => Footprint.ok_fetch _ _) (brT at_38 (by imgB) (by decide) rfl rfl
    (by rw [tk0]; exact decide_eq_true h) (by decide))

/-- Index not 0: on to the second test. -/
theorem brZeroF {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : index m a ≠ 0) :
    RQ Tr e.base e.cpu (Q b e m a) 0x18b8 (enterWrites e.cpu) (viewH m a e) 0x18bc (enterWrites e.cpu) (viewH m a e)
      [.fetch (e.base + ofN 0x18b8) 4] 1 :=
  q1 (fun _ _ => Footprint.ok_fetch _ _) (brF at_38 (by imgB) (by decide) rfl rfl
    (by rw [tk0]; exact decide_eq_false h))

/-- The view at the second test. -/
def viewH1 (m : Bytes) (a : Args) (e : Env) : Regs := Function.update (viewH m a e) 5 (some 0x1)

/-- Index 1: `li t0, 1` and the branch to `li a0, ROOT_HAS_NO_BRANCH` at 0x1a9a. -/
theorem brOne {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : index m a = 1) :
    RQ Tr e.base e.cpu (Q b e m a) 0x18bc (enterWrites e.cpu) (viewH m a e) 0x1a9a (enterWrites e.cpu) (viewH1 m a e)
      [.fetch (e.base + ofN 0x18bc) 2, .fetch (e.base + ofN 0x18be) 4] 2 :=
  (q1 (fun _ _ => Footprint.ok_fetch _ _) (liR at_3c (by imgB) (by decide) rfl (by decide))).trans
    (q1 (fun _ _ => Footprint.ok_fetch _ _) (brT at_3e (by imgB) (by decide) rfl rfl
      (by rw [tk1]; exact decide_eq_true h) (by decide)))

/-- Index not 1: `li t0, 1` and on. -/
theorem brOneF {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : index m a ≠ 1) :
    RQ Tr e.base e.cpu (Q b e m a) 0x18bc (enterWrites e.cpu) (viewH m a e) 0x18c2 (enterWrites e.cpu) (viewH1 m a e)
      [.fetch (e.base + ofN 0x18bc) 2, .fetch (e.base + ofN 0x18be) 4] 2 :=
  (q1 (fun _ _ => Footprint.ok_fetch _ _) (liR at_3c (by imgB) (by decide) rfl (by decide))).trans
    (q1 (fun _ _ => Footprint.ok_fetch _ _) (brF at_3e (by imgB) (by decide) rfl rfl
      (by rw [tk1]; exact decide_eq_false h)))

set_option maxRecDepth 100000 in
/-- The loads of the scratch check. -/
theorem ldC {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x18c2 (enterWrites e.cpu) (viewH1 m a e) 0x18ca (enterWrites e.cpu)
      (viewC m a e) A 2 := by
  have hv := ent.1.1
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have eS := ssz_hash_tree_root.enter_stack (e := e) (by omega) big
  obtain ⟨l3, c3, v3, q3'⟩ := ldOk adm (rd_scr ent) (away_stack adm (rd_scr ent) eS)
    (ad := ofN a.scratch + 0x0) (add0 _)
  obtain ⟨l4, c4, v4, q4'⟩ := ldOk adm (rd_node hv (k := 64) (by omega) rfl)
    (away_stack adm (rd_node hv (k := 64) (by omega) rfl) eS) (ad := ofN (nd m a) + 0x40) (by addrEqH)
  have C : RQ Tr e.base e.cpu (Q b e m a) 0x18c2 (enterWrites e.cpu) (viewH1 m a e) 0x18ca (enterWrites e.cpu) _ _ 2 :=
    (q2 hf (load at_42 (by imgB) (by decide) rfl (by decide) rfl l3 c3 v3) q3').trans
    (q2 hf (load at_46 (by imgB) (by decide) rfl (by decide) rfl l4 c4 v4) q4')
  exact ⟨_, RQ.weaken C (by unfold viewC scr nScr; wkr)⟩


/-- The scratch check fails: to `li a0, BUFFER_TOO_SMALL` at 0x1a96. -/
theorem brSmall {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : scr m a < nScr m a) :
    RQ Tr e.base e.cpu (Q b e m a) 0x18ca (enterWrites e.cpu) (viewC m a e) 0x1a96 (enterWrites e.cpu) (viewC m a e)
      [.fetch (e.base + ofN 0x18ca) 4] 1 :=
  q1 (fun _ _ => Footprint.ok_fetch _ _) (brT at_4a (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ltu (x := scr m a) (y := nScr m a) (u64_lt m _) (u64_lt m _)]; exact decide_eq_true h) (by decide))

/-- The scratch check passes: on to SETUP_CTX at 0x18ce. -/
theorem brBig {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : ¬scr m a < nScr m a) :
    RQ Tr e.base e.cpu (Q b e m a) 0x18ca (enterWrites e.cpu) (viewC m a e) 0x18ce (enterWrites e.cpu) (viewC m a e)
      [.fetch (e.base + ofN 0x18ca) 4] 1 :=
  q1 (fun _ _ => Footprint.ok_fetch _ _) (brF at_4a (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ltu (x := scr m a) (y := nScr m a) (u64_lt m _) (u64_lt m _)]; exact decide_eq_false h))

end Ssz.RISCV64.ssz_build_proof
