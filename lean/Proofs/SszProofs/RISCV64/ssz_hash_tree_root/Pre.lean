import SszProofs.RISCV64.ssz_hash_tree_root.Base

/-! `ssz_hash_tree_root` from its entry to the scratch check (offsets 0x15e0 to 0x161a): ENTER 32
(a 128-byte frame), the argument moves, ROOT_NODE, the loads of the scratch size and of the root
node's `scratch`, and the branch `bltu` to either side. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The entry view. -/
def view0 (a : Args) (c : CPU) : Regs :=
  regsOf [(0, 0), (2, c.reg 2), (9, c.reg 9), (18, c.reg 18), (19, c.reg 19), (20, c.reg 20), (21, c.reg 21),
    (22, c.reg 22), (23, c.reg 23), (10, ofN a.type), (11, ofN a.value), (12, ofN a.scratch), (13, ofN a.root)]

theorem listed_enter : ∀ k, k < 11 → localAt (0x15e0 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (128 - 96 + 8 * k)), 2⟩)) := by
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
  | 8, _ => exact fr 24 rfl
  | 9, _ => exact fr 25 rfl
  | 10, _ => exact fr 26 rfl

/-- The entry state is the start of `pre`. -/
theorem st0 {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) :
    St Tr e.base e.cpu 0x15e0 [] (view0 a e.cpu) e.cpu := by
  have F := facts ent adm
  refine ⟨adm.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22),
      (23, e.cpu.reg 23), (10, ofN a.type), (11, ofN a.value), (12, ofN a.scratch), (13, ofN a.root)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
      ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩⟩) x v hx
  simpa using this

/-- The view at the scratch check. -/
def viewC (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.root), (21, ofN a.scratch), (10, ofN a.type),
    (18, ofN (nd m a)), (5, ofN (scr m a)), (6, ofN (nScr m a))]

theorem ndv {m : Bytes} {a : Args} :
    BitVec.ofNat 64 ((ofN (rootI m a)).toNat * (0x48 : Addr).toNat) + ofN (a.type + nOff m a) = ofN (nd m a) := by
  rw [show (ofN (rootI m a)).toNat = rootI m a from toNat_of (u64_lt m _)]
  unfold nd
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (0x48 : Addr).toNat = 72 := rfl
  rw [this]
  omega

/-- A word of the scratch's size field is away from stack stores. -/
theorem away_scr0 {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a)
    {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) : Away W (ofN a.scratch) := by
  have h := rd_scr ent
  apply away_of _ hW
  intro i hi hc
  rw [← BitVec.ofNat_add] at hc
  exact (adm.stackApart _ hc).2.1 (h.rd i hi)

set_option maxRecDepth 100000 in
/-- ENTER to the scratch check. -/
theorem pre {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x15e0 [] (view0 a e.cpu) 0x161a (enterWrites e.cpu) (viewC m a e) A 23 := by
  have F := facts ent adm
  have hv := ent.1.1
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (ssz_level_root.stack_below j h0 (by omega) big rfl)).2
  have E : RQ Tr e.base e.cpu (Q b e m a) 0x15e0 [] (view0 a e.cpu) 0x15f8 (enterWrites e.cpu)
      (Function.update (view0 a e.cpu) 2 (some (e.cpu.reg 2 + -(ofN 128)))) (enterAcc e.base 0x15e0 (e.cpu.reg 2)) 12 := by
    refine ⟨enterRun (F := 128) (hsv0 a e.cpu) rfl rfl (by imgH) (by decide) (by decide) (by decide) (by omega) F.spA
      at_0 listed_enter canW, ?_⟩
    intro x hx
    simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact hf _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hf _ _
      · exact ssz_level_root.ok_write_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
  have eS := enter_stack (e := e) (by omega) big
  have awD : ∀ k, k ≤ 40 → k % 8 = 0 → Away (enterWrites e.cpu) (ofN (a.type + k)) := by
    intro k hk hk8
    have h := rd_desc hv hk hk8
    apply away_of _ (fun w hw i hi => eS w hw i hi)
    intro i hi hc
    rw [← BitVec.ofNat_add] at hc
    exact (adm.stackApart _ hc).2.1 (h.rd i hi)
  have awN : ∀ k, k ≤ 64 → k % 8 = 0 → Away (enterWrites e.cpu) (ofN (nd m a + k)) := by
    intro k hk hk8
    have h := rd_node hv hk hk8
    apply away_of _ (fun w hw i hi => eS w hw i hi)
    intro i hi hc
    rw [← BitVec.ofNat_add] at hc
    exact (adm.stackApart _ hc).2.1 (h.rd i hi)
  obtain ⟨l1, c1, v1, q1'⟩ := ldOk adm (rd_desc hv (k := 8) (by omega) rfl) (awD 8 (by omega) rfl)
    (ad := ofN a.type + 0x8) (by addrEqH)
  obtain ⟨l2, c2, v2, q2'⟩ := ldOk adm (rd_desc hv (k := 40) (by omega) rfl) (awD 40 (by omega) rfl)
    (ad := ofN a.type + 0x28) (by addrEqH)
  obtain ⟨l3, c3, v3, q3'⟩ := ldOk adm (rd_scr ent) (away_scr0 ent adm eS)
    (ad := ofN a.scratch + 0x0) (add0 _)
  obtain ⟨l4, c4, v4, q4'⟩ := ldOk adm (rd_node hv (k := 64) (by omega) rfl) (awN 64 (by omega) rfl)
    (ad := ofN (nd m a) + 0x40) (by addrEqH)
  have C := (((((((((((E.trans
    (q1 hf (mvR at_18 (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1a (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1c (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_1e (by imgH) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hf (addRv at_22 (by imgH) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + nOff m a))
      (by unfold nOff; addrEqH)))).trans
    (q2 hf (load at_24 (by imgH) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q1 hf (liR at_28 (by imgH) (by decide) rfl (by decide)))).trans
    (q1 hf (mulR at_2c (by imgH) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (addRv at_30 (by imgH) (by decide) rfl (by decide) rfl rfl (val := ofN (nd m a)) ndv))).trans
    (q2 hf (load at_32 (by imgH) (by decide) rfl (by decide) rfl l3 c3 v3) q3')).trans
    (q2 hf (load at_36 (by imgH) (by decide) rfl (by decide) rfl l4 c4 v4) q4'))
  exact ⟨_, RQ.weaken C (by unfold viewC scr nScr; wkr)⟩

theorem tk_ltu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ltu (ofN x) (ofN y) = decide (x < y) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]

/-- The scratch check fails: to `li a0, BUFFER_TOO_SMALL` at 0x16a8. -/
theorem brSmall {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : scr m a < nScr m a) :
    RQ Tr e.base e.cpu (Q b e m a) 0x161a (enterWrites e.cpu) (viewC m a e) 0x16a8 (enterWrites e.cpu) (viewC m a e)
      [.fetch (e.base + ofN 0x161a) 4] 1 :=
  q1 (fun _ _ => Footprint.ok_fetch _ _) (brT at_3a (by imgH) (by decide) rfl rfl
    (by rw [tk_ltu (x := scr m a) (y := nScr m a) (u64_lt m a.scratch) (u64_lt m (nd m a + 64))]; exact decide_eq_true h) (by decide))

/-- The scratch check passes: on to SETUP_CTX at 0x161e. -/
theorem brBig {b : Nat} {e : Env} {m : Bytes} {a : Args} (h : ¬scr m a < nScr m a) :
    RQ Tr e.base e.cpu (Q b e m a) 0x161a (enterWrites e.cpu) (viewC m a e) 0x161e (enterWrites e.cpu) (viewC m a e)
      [.fetch (e.base + ofN 0x161a) 4] 1 :=
  q1 (fun _ _ => Footprint.ok_fetch _ _) (brF at_3a (by imgH) (by decide) rfl rfl
    (by rw [tk_ltu (x := scr m a) (y := nScr m a) (u64_lt m a.scratch) (u64_lt m (nd m a + 64))]; exact decide_eq_false h))

end Ssz.RISCV64.ssz_hash_tree_root
