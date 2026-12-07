import SszProofs.RISCV64.ssz_get_generalized_index.Whole
import SszProofs.RISCV64.ssz_get_generalized_index.GoodOf
import SszProofs.RISCV64.ContractBridge
import SszProofs.RISCV64.MachineL

/-! The RISC-V contract machine of `ssz_get_generalized_index` and the machine facts
(`Link`) of an admissible entry. -/

namespace Ssz.RISCV64.ssz_get_generalized_index

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.GetGeneralizedIndex
open Ssz.RISCV64.GG
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.FrameMacros (slot InTop)

abbrev Bytes := Crypto.Baseline.Memory

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.type, a.path, a.gindex]

/-- The RISC-V stack bound of the contract. -/
def stackB : Nat := 96

/-- The general machine's entry (`MachineL.Admissible`: the return address may be anywhere). -/
abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  MachineL.Admissible Image.ssz_get_generalized_index (args a) stackB (readable m a) (writable m a) e m

/-- The instruction bound: a function of the path length. -/
def stepBound : Bytes → Args → Nat := fun m a => GG.bound (pathCount m a.path)

/-- The RISC-V contract machine of `ssz_get_generalized_index`: the general machine
(`MachineL`), whose entry return address may be anywhere. -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_get_generalized_index args stackB readable writable

theorem toNat_ofNat_of {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem stack_top {e : Env} {p : Addr} (h : InTop (e.cpu.reg 2) p) : Machine.stack stackB e p := h

/-- A byte apart from every stack slot byte. -/
theorem apart_slot {x s : Addr} (h : ∀ j < 8, s + BitVec.ofNat 64 j ≠ x) : 8 ≤ (x - s).toNat := by
  by_contra hc
  apply h (x - s).toNat (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem arg_reg {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) (i : Nat) (hi : i < 3) :
    e.cpu.reg (BitVec.ofNat 5 (10 + i)) = BitVec.ofNat 64 ((args a)[i]'(by simp [args]; omega)) :=
  adm.argRegs i (by simp [args]; omega)

/-- The machine facts of an admissible entry, for public data `V` that agrees with
the contract memory on every field the loop reads. -/
theorem link_of {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) (V : Bytes)
    (hV : ∀ q, ReadQ (pubOf e.base V a) q → u64At V q = u64At m q)
    (hR : ∀ q, ReadQ (pubOf e.base V a) q → ∀ i < 8, readable m a (BitVec.ofNat 64 (q + i)))
    (hF : ∀ q, ReadQ (pubOf e.base V a) q → q + 8 ≤ 2 ^ 64)
    (gA : a.gindex % 8 = 0) (gF : a.gindex + 8 ≤ 2 ^ 64) :
    Link (pubOf e.base V a) (e.cpu.reg 2) e := by
  have sr := adm.stackRAM
  have big : 96 ≤ (e.cpu.reg 2).toNat := by unfold stackB at sr; omega
  have notStack : ∀ p, (readable m a p ∨ writable m a p) → ¬Machine.stack stackB e p := by
    intro p h st
    obtain ⟨-, r, w⟩ := adm.stackApart p st
    rcases h with h | h
    · exact r h
    · exact w h
  have gB : ∀ i < 8, writable m a (BitVec.ofNat 64 a.gindex + 0x0 + BitVec.ofNat 64 i) := by
    intro i hi
    show Within a.gindex 8 _
    unfold Within; bv_omega
  refine ⟨rfl, adm.placed, adm.pc, ?_, ?_, ?_, adm.raEven, rfl, adm.spAligned, big, ?_, ?_, ?_, ?_, ?_⟩
  · have := arg_reg adm 0 (by decide); simpa [args, pubOf] using this
  · have := arg_reg adm 1 (by decide); simpa [args, pubOf] using this
  · have := arg_reg adm 2 (by decide); simpa [args, pubOf] using this
  · intro j h0 h1
    exact adm.stackPerm _ (by unfold Machine.stack stackB; bv_omega)
  · intro q hq
    have fq := hF q hq
    refine ⟨Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => ?_, ?_⟩
    · rw [← BitVec.ofNat_add]; exact adm.readPerm _ (hR q hq i hi)
    · apply BitVec.eq_of_toNat_eq
      rw [show u64At (pubOf e.base V a).V q = u64At m q from hV q hq, Ssz.RISCV64.ContractBridge.u64At_read64 m e.cpu.mem adm.memory q, toNat_ofNat_of (BitVec.isLt _)]
  · intro q hq k hk i hi
    apply apart_slot
    intro j hj he
    have st := stack_top (e := e) (Ssz.RISCV64.FrameMacros.slot_top (e.cpu.reg 2) hk hj big)
    rw [he, ← BitVec.ofNat_add] at st
    exact notStack _ (.inl (hR q hq i hi)) st
  · exact Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (adm.writePerm _ (gB i hi)).2
  · intro k hk i hi
    apply apart_slot
    intro j hj he
    have st := stack_top (e := e) (Ssz.RISCV64.FrameMacros.slot_top (e.cpu.reg 2) hk hi big)
    rw [← he] at st
    exact notStack _ (.inr (gB j hj)) st

end Ssz.RISCV64.ssz_get_generalized_index
