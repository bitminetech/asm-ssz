import SszProofs.RISCV64.FrameMacros
import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.Copy32
import SszProofs.RISCV64.ContractBridge
import SszReference.Contract.ssz_hash_pair

/-! Entry facts of `ssz_hash_pair` in natural-number form: the argument
registers, alignment and fit of every buffer, the `sha` ByteList header, and the
position of every buffer against the 576-byte stack region. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (Within Apart Fits u64At)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.MachineL (Admissible)

abbrev Bytes := Crypto.Baseline.Memory

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.ctx, a.left, a.right, a.out]

/-- The RISC-V stack bound of the contract. -/
def bound : Nat := 576

abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_hash_pair (args a) bound (readable m a) (writable m a) e m

/-- The bytes `[x, x + n)` lie entirely below the stack region or at or above the entry `sp`. -/
def StackOut (S x n : Nat) : Prop := x + n ≤ S - 576 ∨ S ≤ x

theorem stack_of_nat (e : Env) (p : Crypto.Baseline.Address) (lo : 576 ≤ (e.cpu.reg 2).toNat)
    (h : (e.cpu.reg 2).toNat - 576 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2).toNat) :
    Machine.stack bound e p := by
  unfold Machine.stack bound; bv_omega

theorem stackOut_of (e : Env) {x n : Nat} (pos : 0 < n) (fit : x + n ≤ 2 ^ 64) (lo : 576 ≤ (e.cpu.reg 2).toNat)
    (h : ∀ p, Within x n p → ¬Machine.stack bound e p) : StackOut (e.cpu.reg 2).toNat x n := by
  unfold StackOut
  by_contra c
  have i_ok : ∃ i, i < n ∧ (e.cpu.reg 2).toNat - 576 ≤ x + i ∧ x + i < (e.cpu.reg 2).toNat :=
    if hx : (e.cpu.reg 2).toNat - 576 ≤ x then ⟨0, by omega, by omega, by omega⟩
    else ⟨(e.cpu.reg 2).toNat - 576 - x, by omega, by omega, by omega⟩
  obtain ⟨i, hi, h1, h2⟩ := i_ok
  have hp : (BitVec.ofNat 64 (x + i)).toNat = x + i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact h (BitVec.ofNat 64 (x + i)) ⟨by omega, by omega⟩ (stack_of_nat e _ lo ⟨by omega, by omega⟩)

structure Facts (e : Env) (m : Bytes) (a : Args) : Prop where
  a0 : e.cpu.reg 10 = BitVec.ofNat 64 a.ctx
  a1 : e.cpu.reg 11 = BitVec.ofNat 64 a.left
  a2 : e.cpu.reg 12 = BitVec.ofNat 64 a.right
  a3 : e.cpu.reg 13 = BitVec.ofNat 64 a.out
  ctxA : a.ctx % 8 = 0
  ctxF : a.ctx + 64 ≤ 2 ^ 64
  lA : a.left % 8 = 0
  lF : a.left + 32 ≤ 2 ^ 64
  rA : a.right % 8 = 0
  rF : a.right + 32 ≤ 2 ^ 64
  oA : a.out % 8 = 0
  oF : a.out + 32 ≤ 2 ^ 64
  shaA : sha m a % 8 = 0
  shaF : sha m a + 88 ≤ 2 ^ 64
  hdr0 : u64At m (sha m a) = 88
  hdr1 : u64At m (sha m a + 8) = 24
  hdr2 : u64At m (sha m a + 16) = 64
  apOC : Apart a.out 32 a.ctx 64
  apOS : Apart a.out 32 (sha m a) 88
  apLS : Apart a.left 32 (sha m a) 88
  apRS : Apart a.right 32 (sha m a) 88
  apCS : Apart a.ctx 64 (sha m a) 88
  spA : (e.cpu.reg 2).toNat % 16 = 0
  spLo : 0x80000000 + 576 ≤ (e.cpu.reg 2).toNat
  spHi : (e.cpu.reg 2).toNat ≤ 0x100000000
  stCtx : StackOut (e.cpu.reg 2).toNat (a.ctx + 32) 8
  stSha : StackOut (e.cpu.reg 2).toNat (sha m a) 88
  stL : StackOut (e.cpu.reg 2).toNat a.left 32
  stR : StackOut (e.cpu.reg 2).toNat a.right 32
  stO : StackOut (e.cpu.reg 2).toNat a.out 32

theorem facts {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) : Facts e m a := by
  obtain ⟨ctxA, ctxF, ⟨shaA, shaF, h0, h1, h2⟩, ⟨lA, lF⟩, ⟨rA, rF⟩, ⟨oA, oF⟩, apOC, apOS, apLS, apRS, apCS⟩ := ent
  simp only [Fits] at ctxF lF rF oF shaF
  have arg := adm.argRegs
  have sr : 0x80000000 + 576 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 := adm.stackRAM
  have lo : 576 ≤ (e.cpu.reg 2).toNat := by omega
  have notStack : ∀ p, (readable m a p ∨ writable m a p) → ¬Machine.stack bound e p := by
    intro p h st
    obtain ⟨-, r, w⟩ := adm.stackApart p st
    rcases h with h | h
    · exact r h
    · exact w h
  refine ⟨arg 0 (by simp [args]), arg 1 (by simp [args]), arg 2 (by simp [args]), arg 3 (by simp [args]),
    ctxA, ctxF, lA, lF, rA, rF, oA, oF, shaA, shaF, h0, h1, h2, apOC, apOS, apLS, apRS, apCS,
    adm.spAligned, sr.1, sr.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inl hp))
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inr (.inl hp)))
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inr (.inr (.inl hp))))
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inr (.inr (.inr hp))))
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inr (.inl hp))

/-- A contract u64 is the 64-bit load at its address. -/
theorem read64_u64 {e : Env} {m : Bytes} (mem : ∀ p, e.cpu.mem.read8 p = m p) {x : Nat} :
    e.cpu.mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  apply BitVec.eq_of_toNat_eq
  have h := Ssz.RISCV64.ContractBridge.u64At_read64 m e.cpu.mem mem x
  rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (BitVec.isLt _)]

end Ssz.RISCV64.ssz_hash_pair
