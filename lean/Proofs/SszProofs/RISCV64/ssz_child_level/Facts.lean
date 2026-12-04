import SszProofs.RISCV64.ssz_value_level.Core
import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.FrameMacros
import SszProofs.RISCV64.Footprint
import SszProofs.RISCV64.ContractBridge
import SszProofs.RISCV64.ssz_child_level.Listed
import SszReference.Contract.ssz_child_level
import SszProofs.Reference.MerklePacked

/-! The machine view of `ssz_child_level`: the argument list, the admissible entry, the
footprint check of one access, the registers the code writes, the public values that fix
its path (`Pub`), and blocks whose accesses and step count depend only on them (`RunG`).

The code runs ENTER 32 (a 128-byte frame), finds the slot of leaf `index` of `level`
(fixed, variable or fields mode), stores it at the call's `sp`, calls `ssz_value_level`
and returns `SSZ_OK` through LEAVE 32. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.VL (Regs Run St)
open Ssz.RISCV64.Mem (writes)

abbrev Bytes := Crypto.Baseline.Memory

local notation "ofN" => BitVec.ofNat 64

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.ctx, a.level, a.index, a.child]

/-- The RISC-V stack bound of the contract: the 128-byte frame; `ssz_value_level` has none. -/
def bound : Nat := 128

/-- The general machine's entry (`MachineL.Admissible`: the return address may be anywhere). -/
abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  MachineL.Admissible Image.ssz_child_level (args a) bound (readable m a) (writable m a) e m

/-- The footprint check of one access. -/
abbrev Q (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok bound e (readable m a) (writable m a)

/-- x0 and the registers that `ssz_child_level` writes before its call. -/
def Tr (x : Reg) : Bool := [0, 2, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 28, 29, 30].contains x.toNat

/-- A register view given as a list of (register number, value). -/
def regsOf (l : List (Nat × Addr)) : Regs := fun x => l.lookup x.toNat

theorem regsOf_weaken {R : Regs} {l : List (Nat × Addr)}
    (h : ∀ p ∈ l, p.1 < 32 ∧ R (BitVec.ofNat 5 p.1) = some p.2) :
    ∀ x v, regsOf l x = some v → R x = some v := by
  intro x v hx
  unfold regsOf at hx
  induction l generalizing v with
  | nil => simp at hx
  | cons p l ih =>
    obtain ⟨n, w⟩ := p
    simp only [List.lookup_cons] at hx
    split at hx
    · next e =>
      simp only [Option.some.injEq] at hx
      subst hx
      have := (h (n, w) (by simp)).2
      simp only [beq_iff_eq] at e
      have ex : x = BitVec.ofNat 5 n := by rw [← e]; simp
      rw [ex]; exact this
    · exact ih (fun p hp => h p (by simp [hp])) v hx

/-- Weaken a run's end view to a view list: `wk` checks each entry. -/
macro "wk" : tactic => `(tactic| (apply Ssz.RISCV64.ssz_child_level.regsOf_weaken; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> first | decide | rfl))

theorem toNat_of {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 x

/-- A contract u64 is the 64-bit load at its address. -/
theorem read64_u64 {mem : Memory} {m : Bytes} (h : ∀ p, mem.read8 p = m p) (x : Nat) :
    mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Ssz.RISCV64.ContractBridge.u64At_read64 m mem h x, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-! ## Stores apart from a load -/

/-- No store of `W` touches the 8 bytes at `x`. -/
def Away (W : List (Addr × Addr)) (x : Addr) : Prop :=
  ∀ w ∈ W, ∀ i < 8, 8 ≤ (x + BitVec.ofNat 64 i - w.1).toNat

theorem Away.nil (x : Addr) : Away [] x := by intro w h; simp at h

theorem Away.append {W1 W2 : List (Addr × Addr)} {x : Addr} (h1 : Away W1 x) (h2 : Away W2 x) :
    Away (W1 ++ W2) x := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact h1 w h
  · exact h2 w h

theorem Away.single {a v x : Addr} (h : ∀ i < 8, 8 ≤ (x + BitVec.ofNat 64 i - a).toNat) : Away [(a, v)] x := by
  intro w hw; simp at hw; subst hw; exact h

/-! ## The entry -/

/-- Entry facts in natural-number form. -/
structure Facts (e : Env) (m : Bytes) (a : Args) : Prop where
  sp : 0x80000000 + 128 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  spA : (e.cpu.reg 2).toNat % 16 = 0
  r10 : e.cpu.reg 10 = ofN a.ctx
  r11 : e.cpu.reg 11 = ofN a.level
  r12 : e.cpu.reg 12 = ofN a.index
  r13 : e.cpu.reg 13 = ofN a.child
  lA : a.level % 8 = 0
  lF : a.level + 96 ≤ 2 ^ 64
  iA : a.index % 8 = 0
  iF : a.index + 8 ≤ 2 ^ 64
  cA : a.child % 8 = 0
  cF : a.child + 96 ≤ 2 ^ 64

theorem facts {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) : Facts e m a := by
  obtain ⟨-, -, lA, lF, iA, iF, -, -, cA, cF, -⟩ := ent
  have r := adm.argRegs
  unfold Fits levelSize at *
  exact ⟨by have := adm.stackRAM; unfold bound at this; omega, adm.spAligned, r 0 (by simp [args]),
    r 1 (by simp [args]), r 2 (by simp [args]), r 3 (by simp [args]), lA, lF, iA, iF, cA, cF⟩

end Ssz.RISCV64.ssz_child_level
