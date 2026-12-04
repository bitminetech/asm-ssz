import SszProofs.RISCV64.MerkleRecRun
import SszProofs.RISCV64.ssz_level_leaf.Listed
import SszReference.Contract.ssz_level_leaf

/-! `ssz_level_leaf` up to its mode test: ENTER 0 (a 96-byte frame), the five argument
moves and the load of `level.mode` (offsets 0x12d0 to the branch at 0x12f6). -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

abbrev Adm (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_level_leaf (Leaf.args a) b (readable m a) (writable m a) e m

abbrev Q (b : Nat) (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok b e (readable m a) (writable m a)

/-- x0 and the registers the code writes outside its calls. -/
def Tr (x : Reg) : Bool :=
  [0, 2, 5, 6, 7, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31].contains x.toNat

theorem span_ge : 0x2400 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "imgL" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_level_leaf.span_ge; omega))

/-- Entry facts in natural-number form. -/
structure Facts (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop where
  sp : 0x80000000 + b ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  spA : (e.cpu.reg 2).toNat % 16 = 0
  r10 : e.cpu.reg 10 = ofN a.ctx
  r11 : e.cpu.reg 11 = ofN a.level
  r12 : e.cpu.reg 12 = ofN a.index
  r13 : e.cpu.reg 13 = ofN a.work
  r14 : e.cpu.reg 14 = ofN a.out
  lA : a.level % 8 = 0
  lF : a.level + 96 ≤ 2 ^ 64
  iA : a.index % 8 = 0
  iF : a.index + 8 ≤ 2 ^ 64

theorem facts {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) : Facts b e m a := by
  obtain ⟨-, -, lA, lF, iA, iF, -⟩ := ent
  have r := adm.argRegs
  unfold Fits levelSize at *
  exact ⟨adm.stackRAM, adm.spAligned, r 0 (by simp [Leaf.args]), r 1 (by simp [Leaf.args]),
    r 2 (by simp [Leaf.args]), r 3 (by simp [Leaf.args]), r 4 (by simp [Leaf.args]), lA, lF, iA, iF⟩

/-- A byte within `j ≤ b` bytes below the entry `sp` is a stack byte. -/
theorem stack_below {b : Nat} {e : Env} {p : Address} (j : Nat) (hj0 : 0 < j) (hj : j ≤ b)
    (big : b ≤ (e.cpu.reg 2).toNat) (hp : p = e.cpu.reg 2 - ofN j) : Machine.stack b e p := by
  subst hp; unfold Machine.stack
  generalize e.cpu.reg 2 = S at big
  have : j < 2 ^ 64 := by have := S.isLt; omega
  constructor <;> bv_omega

theorem ok_write_stack {b : Nat} {e : Env} {R W : Address → Prop} {ad : Addr} (j : Nat) (hj : 8 ≤ j) (hjb : j ≤ b)
    (big : b ≤ (e.cpu.reg 2).toNat) (had : ad = e.cpu.reg 2 - ofN j) : Footprint.Ok b e R W (.write ad .double) := by
  apply Footprint.ok_write
  intro i hi hs
  exfalso; apply hs
  have hi' : i < 8 := hi
  apply stack_below (j - i) (by omega) (by omega) big
  subst had
  generalize e.cpu.reg 2 = S at big
  have : j < 2 ^ 64 := by have := S.isLt; omega
  bv_omega

theorem ok_read_stack {b : Nat} {e : Env} {R W : Address → Prop} {ad : Addr} (j : Nat) (hj : 8 ≤ j) (hjb : j ≤ b)
    (big : b ≤ (e.cpu.reg 2).toNat) (had : ad = e.cpu.reg 2 - ofN j) : Footprint.Ok b e R W (.read ad .double) := by
  apply Footprint.ok_read
  intro i hi hs
  exfalso; apply hs
  have hi' : i < 8 := hi
  apply stack_below (j - i) (by omega) (by omega) big
  subst had
  generalize e.cpu.reg 2 = S at big
  have : j < 2 ^ 64 := by have := S.isLt; omega
  bv_omega

/-- A word of `level` is readable. -/
theorem level_read {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) {k : Nat}
    (hk : k + 8 ≤ 96) : Q b e m a (.read (ofN a.level + ofN k) .double) := by
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  apply Footprint.ok_read
  intro i hi _ _
  left; right; left
  have hi' : i < 8 := hi
  unfold Within levelSize
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- The entry view. -/
def view0 (a : Args) (c : CPU) : Regs :=
  regsOf [(0, 0), (2, c.reg 2), (9, c.reg 9), (18, c.reg 18), (19, c.reg 19), (20, c.reg 20), (21, c.reg 21),
    (22, c.reg 22), (23, c.reg 23),
    (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.index), (13, ofN a.work), (14, ofN a.out)]

theorem listed_enter : ∀ k, k < 11 → localAt (0x12d0 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (96 - 96 + 8 * k)), 2⟩)) := by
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

/-- The view at the mode test. -/
def viewM (a : Args) (sp : Addr) (mode : Nat) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.index), (20, ofN a.work),
    (21, ofN a.out), (5, ofN mode)]

/-- The frame's `sp`. -/
abbrev sp1 (e : Env) : Addr := e.cpu.reg 2 + -(ofN 96)

/-- ENTER to the mode test. -/
theorem pre {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x12d0 [] (view0 a e.cpu) 0x12f6 (enterWrites e.cpu)
      (viewM a (sp1 e) (L m a).mode) A 18 := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stack_below j h0 (by omega) big rfl)).2
  have E : RQ Tr e.base e.cpu (Q b e m a) 0x12d0 [] (view0 a e.cpu) 0x12e8 (enterWrites e.cpu)
      (Function.update (view0 a e.cpu) 2 (some (e.cpu.reg 2 + -(ofN 96)))) (enterAcc e.base 0x12d0 (e.cpu.reg 2)) 12 := by
    refine ⟨enterRun (F := 96) (hsv0 a e.cpu) rfl rfl (by imgL) (by decide) (by decide) (by decide) (by omega) F.spA
      at_0 listed_enter canW, ?_⟩
    intro x hx
    simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact hf _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hf _ _
      · exact ok_write_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
  have lF := F.lF
  have away : Away (enterWrites e.cpu) (ofN a.level + 0x0) := by
    intro w hw i hi
    by_contra hc
    obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
    simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    have hs : Machine.stack b e (slot (e.cpu.reg 2) k + ofN j) := by
      apply stack_below (96 - 8 * k - j) (by omega) (by omega) big
      unfold slot; generalize e.cpu.reg 2 = S at big; bv_omega
    rw [← he] at hs
    apply (adm.stackApart _ hs).2.1
    right; left
    unfold Within levelSize
    rw [addZ, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have rv : (writes e.cpu.mem (enterWrites e.cpu)).read64 (ofN a.level + 0x0) = ofN (L m a).mode := by
    rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ away, addZ, read64_u64 adm.memory]
    rfl
  have crd : e.cpu.mem.canRead (ofN a.level + 0x0) 8 = true := by
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    refine adm.readPerm _ (Or.inr (Or.inl ?_))
    unfold Within levelSize
    rw [addZ, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have alL : (ofN a.level + 0x0 : Addr).toNat % 8 = 0 := by
    rw [addZ, toNat_of (by omega)]; exact F.lA
  have C := (((((E.trans
    (q1 hf (mvR at_18 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1a (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1c (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1e (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_20 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_22 (by imgL) (by decide) rfl (by decide) rfl alL crd rv)
      (by rw [addZ]; have := level_read (b := b) (e := e) ent (k := 0) (by omega); rw [BitVec.add_zero] at this; exact this))
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewM; wkr

end Ssz.RISCV64.ssz_level_leaf
