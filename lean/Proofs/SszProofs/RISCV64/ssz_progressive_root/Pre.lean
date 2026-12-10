import SszProofs.RISCV64.ssz_progressive_root.Keep

/-! `ssz_progressive_root` from its entry to the test `lo < count` (offsets 0x680 to the `bltu` at
0x6ae): ENTER 32, the argument moves, the loads of `range.lo`, `range.depth`, `level.count`. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The entry view. -/
def view0 (a : Args) (c : CPU) : Regs :=
  regsOf [(0, 0), (2, c.reg 2), (9, c.reg 9), (18, c.reg 18), (19, c.reg 19), (20, c.reg 20), (21, c.reg 21),
    (22, c.reg 22), (23, c.reg 23), (24, c.reg 24), (25, c.reg 25), (26, c.reg 26),
    (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.range), (13, ofN a.work), (14, ofN a.out)]

theorem listed_enter : ∀ k, k < 11 → localAt (0x680 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (144 - 96 + 8 * k)), 2⟩)) := by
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

theorem enter_stack (adm : Adm b e m a) (hb : 144 ≤ b) :
    ∀ w ∈ enterWrites e.cpu, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  apply stack_below (96 - 8 * k - i) (by omega) (by omega) big
  unfold slot; generalize e.cpu.reg 2 = S at big; bv_omega

/-- A readable word after ENTER's stores holds its entry value. -/
theorem rd_enter (adm : Adm b e m a) (hb : 144 ≤ b) {x : Nat} (hx : ∀ i < 8, readable m a (ofN x + ofN i)) :
    (writes e.cpu.mem (enterWrites e.cpu)).read64 (ofN x) = ofN (u64At m x) := by
  rw [Ssz.RISCV64.Bytes.read64_eq e.cpu.mem _ _ (fun i hi =>
    writes_keep_stack (enter_stack adm hb) (rd_notStack adm (hx i hi))), read64_u64 adm.memory]

theorem rd_q {x : Nat} (hx : ∀ i < 8, readable m a (ofN x + ofN i)) : Q b e m a (.read (ofN x) .double) := by
  apply Footprint.ok_read
  intro i hi _ _
  exact Or.inl (hx i hi)

theorem rd_perm (adm : Adm b e m a) {x : Nat} (hx : ∀ i < 8, readable m a (ofN x + ofN i)) :
    e.cpu.mem.canRead (ofN x) 8 = true :=
  Ssz.RISCV64.Mem.canRead_from _ _ _ (fun i hi => adm.readPerm _ (hx i hi))

theorem range_rd (ent : entry m a) {o : Nat} (ho : o + 8 ≤ 16) : ∀ i < 8, readable m a (ofN (a.range + o) + ofN i) := by
  intro i hi
  have rF : a.range + 16 ≤ 2 ^ 64 := ent.2.2.2.2.2.1
  right; right; left
  unfold Within
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem level_rd (ent : entry m a) {o : Nat} (ho : o + 8 ≤ 96) : ∀ i < 8, readable m a (ofN (a.level + o) + ofN i) := by
  intro i hi
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  right; left
  unfold Within levelSize
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- The view at the test. -/
def viewB (e : Env) (m : Bytes) (a : Args) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN a.ctx), (18, ofN a.level), (19, ofN (lo m a)), (20, ofN (dp m a)),
    (21, ofN a.work), (22, ofN a.out), (23, ofN (dp m a)), (5, ofN (cnt m a))]

theorem al8 {x : Nat} (h : x % 8 = 0) (hx : x < 2 ^ 64) : (ofN x).toNat % 8 = 0 := by rw [toNat_of hx]; exact h

/-- ENTER to the test. -/
theorem pre (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x680 [] (view0 a e.cpu) 0x6ae (enterWrites e.cpu) (viewB e m a) A 20 := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stack_below j h0 (by omega) big rfl)).2
  have E : RQ Tr e.base e.cpu (Q b e m a) 0x680 [] (view0 a e.cpu) 0x698 (enterWrites e.cpu)
      (Function.update (view0 a e.cpu) 2 (some (e.cpu.reg 2 + -(ofN 144)))) (enterAcc e.base 0x680 (e.cpu.reg 2)) 12 := by
    refine ⟨enterRun (F := 144) (hsv0 a e.cpu) rfl rfl (by imgP) (by decide) (by decide) (by decide) (by omega) F.spA
      at_0 listed_enter canW, ?_⟩
    intro x hx
    simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact hf _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hf _ _
      · exact ok_write_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
  have r0 := range_rd ent (o := 0) (by omega)
  have r8 := range_rd ent (o := 8) (by omega)
  have l8 := level_rd ent (o := 8) (by omega)
  have e0 : (ofN a.range + 0x0 : Addr) = ofN (a.range + 0) := by rw [Nat.add_zero]; exact addZ _
  have e8 : (ofN a.range + 0x8 : Addr) = ofN (a.range + 8) := by rw [BitVec.ofNat_add]; rfl
  have e8l : (ofN a.level + 0x8 : Addr) = ofN (a.level + 8) := by rw [BitVec.ofNat_add]; rfl
  have rv0 : (writes e.cpu.mem (enterWrites e.cpu)).read64 (ofN a.range + 0x0) = ofN (lo m a) := by
    rw [e0, rd_enter adm hb r0]; rfl
  have rv8 : (writes e.cpu.mem (enterWrites e.cpu)).read64 (ofN a.range + 0x8) = ofN (dp m a) := by
    rw [e8, rd_enter adm hb r8]; rfl
  have rvc : (writes e.cpu.mem (enterWrites e.cpu)).read64 (ofN a.level + 0x8) = ofN (cnt m a) := by
    rw [e8l, rd_enter adm hb l8]; rfl
  have C := (((((E.trans
    (q1 hf (mvR at_18 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1a (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_1c (by imgP) (by decide) rfl (by decide) rfl
      (by rw [e0]; exact al8 (by have := F.rA; omega) (by have := F.rF; omega)) (by rw [e0]; exact rd_perm adm r0) rv0)
      (by rw [e0]; exact rd_q r0))).trans
    (q2 hf (load at_20 (by imgP) (by decide) rfl (by decide) rfl
      (by rw [e8]; exact al8 (by have := F.rA; omega) (by have := F.rF; omega)) (by rw [e8]; exact rd_perm adm r8) rv8)
      (by rw [e8]; exact rd_q r8))).trans
    (q1 hf (mvR at_24 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_26 (by imgP) (by decide) rfl (by decide) rfl))
  have C1 := C.trans (q1 hf (mvR at_28 (by imgP) (by decide) rfl (by decide) rfl))
  have C2 := C1.trans (q2 hf (load at_2a (by imgP) (by decide) rfl (by decide) rfl
      (by rw [e8l]; exact al8 (by have := F.lA; omega) (by have := F.lF; omega)) (by rw [e8l]; exact rd_perm adm l8) rvc)
      (by rw [e8l]; exact rd_q l8))
  refine ⟨_, RQ.weaken C2 ?_⟩
  unfold viewB; wkr

end

end Ssz.RISCV64.ssz_progressive_root
