import SszProofs.RISCV64.MerkleRecRun
import SszProofs.RISCV64.ssz_level_root.Listed
import SszReference.Contract.ssz_level_root

/-! `ssz_level_root` up to its call of `ssz_subtree_root`: ENTER 48 (a 144-byte frame), the
four argument moves, the low word of the `Range` at the new `sp`, the load of `level.depth`, the argument
moves and `li t1, 64` (offsets 0x410 to the `beq` at 0x444), then the two paths to the calls:
below the spine the depth is stored and `ssz_subtree_root` is called at 0x44a; on the spine a zero is stored
and `ssz_progressive_root` is called at 0x452. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_level_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

abbrev Adm (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_level_root (Root.args a) b (readable m a) (writable m a) e m

abbrev Q (b : Nat) (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok b e (readable m a) (writable m a)

/-- x0 and the registers the code writes outside its calls. -/
def Tr (x : Reg) : Bool := [0, 2, 5, 6, 9, 10, 11, 12, 13, 14, 18, 19, 20].contains x.toNat

theorem span_ge : 0x2400 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "imgR" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_level_root.span_ge; omega))

/-- Entry facts in natural-number form. -/
structure Facts (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop where
  sp : 0x80000000 + b ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  spA : (e.cpu.reg 2).toNat % 16 = 0
  r10 : e.cpu.reg 10 = ofN a.ctx
  r11 : e.cpu.reg 11 = ofN a.level
  r12 : e.cpu.reg 12 = ofN a.work
  r13 : e.cpu.reg 13 = ofN a.out
  lA : a.level % 8 = 0
  lF : a.level + 96 ≤ 2 ^ 64

theorem facts {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) : Facts b e m a := by
  obtain ⟨-, -, lA, lF, -⟩ := ent
  have r := adm.argRegs
  unfold Fits levelSize at *
  exact ⟨adm.stackRAM, adm.spAligned, r 0 (by simp [Root.args]), r 1 (by simp [Root.args]),
    r 2 (by simp [Root.args]), r 3 (by simp [Root.args]), lA, lF⟩

/-- A byte within `F ≤ b` bytes below the entry `sp` is a stack byte. -/
theorem stack_below {b : Nat} {e : Env} {p : Address} (j : Nat) (hj0 : 0 < j) (hj : j ≤ b)
    (big : b ≤ (e.cpu.reg 2).toNat) (hp : p = e.cpu.reg 2 - ofN j) : Machine.stack b e p := by
  subst hp; unfold Machine.stack
  generalize e.cpu.reg 2 = S at big
  have : j < 2 ^ 64 := by have := S.isLt; omega
  constructor <;> bv_omega

/-- A write of 8 stack bytes passes the footprint check. -/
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

/-- A word of `level` is readable, and away from every stack store. -/
theorem level_read {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) {k : Nat}
    (hk : k + 8 ≤ 96) : Q b e m a (.read (ofN a.level + ofN k) .double) := by
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  apply Footprint.ok_read
  intro i hi _ _
  left; right; left
  have hi' : i < 8 := hi
  unfold Within levelSize
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem level_notStack {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) {k i : Nat}
    (hk : k + 8 ≤ 96) (hi : i < 8) : ¬Machine.stack b e (ofN a.level + ofN k + ofN i) := by
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  intro hs
  apply (adm.stackApart _ hs).2.1
  right; left
  unfold Within levelSize
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- The entry view. -/
def view0 (a : Args) (c : CPU) : Regs :=
  regsOf [(0, 0), (2, c.reg 2), (9, c.reg 9), (18, c.reg 18), (19, c.reg 19), (20, c.reg 20),
    (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.work), (13, ofN a.out)]

theorem listed_enter : ∀ k, k < 11 → localAt (0x410 + 2 + 2 * k) =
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
  | 5, _ => exact fr 21 rfl
  | 6, _ => exact fr 22 rfl
  | 7, _ => exact fr 23 rfl
  | 8, _ => exact fr 24 rfl
  | 9, _ => exact fr 25 rfl
  | 10, _ => exact fr 26 rfl

/-- The stores before the call: ENTER's, then the `Range`. -/
def W1 (c : CPU) (depth : Nat) : List (Addr × Addr) :=
  enterWrites c ++ [(c.reg 2 + -(ofN 144) + 0x0, 0)] ++ [(c.reg 2 + -(ofN 144) + 0x8, ofN depth)]

/-- The view at the call. -/
def viewJ (a : Args) (sp1 : Addr) : Regs :=
  regsOf [(0, 0), (2, sp1), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out),
    (10, ofN a.ctx), (11, ofN a.level), (12, sp1), (13, ofN a.work), (14, ofN a.out)]

/-- The stores up to the branch: ENTER's, then the low word of the `Range`. -/
def W0 (c : CPU) : List (Addr × Addr) := enterWrites c ++ [(c.reg 2 + -(ofN 144) + 0x0, 0)]

/-- The view at the branch on the depth: `t0` the depth, `t1` 64. -/
def viewK (a : Args) (sp1 : Addr) (d : Nat) : Regs :=
  regsOf [(0, 0), (2, sp1), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out),
    (10, ofN a.ctx), (11, ofN a.level), (12, sp1), (13, ofN a.work), (14, ofN a.out), (5, ofN d), (6, 0x40)]

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

/-- The stores before the call are stack stores. -/
theorem w1_stack {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) (hb : 144 ≤ b) (d : Nat) :
    ∀ w ∈ W1 e.cpu d, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [W1, List.mem_append, enterWrites, List.mem_map, List.mem_range'_1, List.mem_singleton] at hw
  rcases hw with (⟨k, hk, rfl⟩ | rfl) | rfl
  · apply stack_below (96 - 8 * k - i) (by omega) (by omega) big
    unfold slot; generalize e.cpu.reg 2 = S at big; bv_omega
  · apply stack_below (144 - i) (by omega) (by omega) big
    generalize e.cpu.reg 2 = S at big; bv_omega
  · apply stack_below (136 - i) (by omega) (by omega) big
    generalize e.cpu.reg 2 = S at big; bv_omega

/-- The stores before the branch are stack stores. -/
theorem w0_stack {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) (hb : 144 ≤ b) :
    ∀ w ∈ W0 e.cpu, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  intro w hw i hi
  exact w1_stack adm hb 0 w (by
    unfold W1 W0 at *
    simp only [List.mem_append] at hw ⊢
    exact Or.inl hw) i hi

/-- ENTER to the branch on the depth (offset 0x444). -/
theorem pre {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) :
    ∃ A n, n = 24 ∧ RQ Tr e.base e.cpu (Q b e m a) 0x410 [] (view0 a e.cpu) 0x444 (W0 e.cpu)
      (viewK a (e.cpu.reg 2 + -(ofN 144)) (L m a).depth) A n := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stack_below j h0 (by omega) big rfl)).2
  have E : RQ Tr e.base e.cpu (Q b e m a) 0x410 [] (view0 a e.cpu) 0x428 (enterWrites e.cpu)
      (Function.update (view0 a e.cpu) 2 (some (e.cpu.reg 2 + -(ofN 144)))) (enterAcc e.base 0x410 (e.cpu.reg 2)) 12 := by
    refine ⟨enterRun (F := 144) (hsv0 a e.cpu) rfl rfl (by imgR) (by decide) (by decide) (by decide) (by omega) F.spA
      at_0 listed_enter canW, ?_⟩
    intro x hx
    simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact hf _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hf _ _
      · exact ok_write_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
  have sp1 : ∀ k, k + 8 ≤ 48 → e.cpu.reg 2 + -(ofN 144) + ofN k = e.cpu.reg 2 - ofN (144 - k) := by
    intro k hk
    generalize e.cpu.reg 2 = S at big
    bv_omega
  have al : ∀ k, k % 8 = 0 → k + 8 ≤ 48 → (e.cpu.reg 2 + -(ofN 144) + ofN k).toNat % 8 = 0 := by
    intro k hk8 hk
    have spA := F.spA
    generalize e.cpu.reg 2 = S at big spA
    have : (S + -(ofN 144) + ofN k).toNat = S.toNat - 144 + k := by bv_omega
    omega
  have cw : ∀ k, k + 8 ≤ 48 → e.cpu.mem.canWrite (e.cpu.reg 2 + -(ofN 144) + ofN k) 8 = true := by
    intro k hk
    apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    refine (adm.stackPerm _ (stack_below (144 - k - i) (by omega) (by omega) big ?_)).2
    generalize e.cpu.reg 2 = S at big
    bv_omega
  have lF := F.lF
  have away : Away (enterWrites e.cpu ++ [(e.cpu.reg 2 + -(ofN 144) + 0x0, 0)]) (ofN a.level + 0x28) := by
    intro w hw i hi
    by_contra hc
    obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
    have hs := w1_stack adm hb (L m a).depth w (by unfold W1; exact List.mem_append_left _ hw) j hj
    rw [← he, show (0x28 : Addr) = ofN 40 from rfl] at hs
    exact level_notStack ent adm (by omega) hi hs
  have rv : (writes e.cpu.mem (enterWrites e.cpu ++ [(e.cpu.reg 2 + -(ofN 144) + 0x0, 0)])).read64
      (ofN a.level + 0x28) = ofN (L m a).depth := by
    rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ away, show (0x28 : Addr) = ofN 40 from rfl,
      ← BitVec.ofNat_add, read64_u64 adm.memory]
    rfl
  have crd : e.cpu.mem.canRead (ofN a.level + 0x28) 8 = true := by
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    refine adm.readPerm _ (Or.inr (Or.inl ?_))
    unfold Within levelSize
    rw [show (0x28 : Addr) = ofN 40 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have alL : (ofN a.level + 0x28 : Addr).toNat % 8 = 0 := by
    rw [show (0x28 : Addr) = ofN 40 from rfl, ← BitVec.ofNat_add, toNat_of (by omega)]; have := F.lA; omega
  have C := ((((((((((E.trans
    (q1 hf (mvR at_18 (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1a (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1c (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_1e (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (storeZ at_20 (by imgR) (by decide) rfl (al 0 rfl (by omega)) (cw 0 (by omega)))
      (ok_write_stack 144 (by omega) hb big (sp1 0 (by omega))))).trans
    (q2 hf (load at_22 (by imgR) (by decide) rfl (by decide) rfl alL crd rv)
      (by rw [show (0x28 : Addr) = ofN 40 from rfl]; exact level_read ent adm (by omega)))).trans
    (q1 hf (mvR at_26 (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_28 (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_2a (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_2c (by imgR) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_2e (by imgR) (by decide) rfl (by decide) rfl))
  have C2 := C.trans (q1 hf (liR at_30 (by imgR) (by decide) (by decide) (by decide)))
  refine ⟨_, _, rfl, RQ.congrW (RQ.weaken C2 ?_) ?_⟩
  · unfold viewK; wkr
  · unfold W0; rfl

end Ssz.RISCV64.ssz_level_root
