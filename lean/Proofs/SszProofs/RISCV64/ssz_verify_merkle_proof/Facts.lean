import SszProofs.RISCV64.FrameMacros
import SszProofs.RISCV64.Copy32
import SszProofs.RISCV64.ContractBridge
import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.ssz_verify_merkle_proof.Ops2
import SszReference.Contract.ssz_verify_merkle_proof

/-! Entry facts of `ssz_verify_merkle_proof` in natural-number form: the argument
registers, alignment and fit of every buffer, the `Branch` header, and the
position of every buffer against the 704-byte stack region. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within Apart Fits u64At branchSize branchOffset branchCount)
open Ssz.RISCV64.Machine (Env)

abbrev Bytes := Crypto.Baseline.Memory

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.leaf, a.branch, a.gindex, a.root, a.valid]

/-- The RISC-V stack bound of the contract. -/
def bound : Nat := 704

/-- The general machine's entry (`MachineL.Admissible`: the return address may be anywhere). -/
abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  MachineL.Admissible Image.ssz_verify_merkle_proof (args a) bound (readable m a) (writable m a) e m

/-- The bytes `[x, x + n)` lie entirely below the stack region or at or above the entry `sp`. -/
def StackOut (S x n : Nat) : Prop := x + n ≤ S - 704 ∨ S ≤ x

theorem stack_of_nat (e : Env) (p : Crypto.Baseline.Address) (lo : 704 ≤ (e.cpu.reg 2).toNat)
    (h : (e.cpu.reg 2).toNat - 704 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2).toNat) :
    Machine.stack bound e p := by
  unfold Machine.stack bound; bv_omega

theorem stackOut_of (e : Env) {x n : Nat} (pos : 0 < n) (fit : x + n ≤ 2 ^ 64) (lo : 704 ≤ (e.cpu.reg 2).toNat)
    (h : ∀ p, Within x n p → ¬Machine.stack bound e p) : StackOut (e.cpu.reg 2).toNat x n := by
  unfold StackOut
  by_contra c
  have i_ok : ∃ i, i < n ∧ (e.cpu.reg 2).toNat - 704 ≤ x + i ∧ x + i < (e.cpu.reg 2).toNat :=
    if hx : (e.cpu.reg 2).toNat - 704 ≤ x then ⟨0, by omega, by omega, by omega⟩
    else ⟨(e.cpu.reg 2).toNat - 704 - x, by omega, by omega, by omega⟩
  obtain ⟨i, hi, h1, h2⟩ := i_ok
  have hp : (BitVec.ofNat 64 (x + i)).toNat = x + i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact h (BitVec.ofNat 64 (x + i)) ⟨by omega, by omega⟩ (stack_of_nat e _ lo ⟨by omega, by omega⟩)

/-- The address of branch node `i`. -/
def nodeAt (m : Bytes) (a : Args) (i : Nat) : Nat := a.branch + branchOffset m a.branch + 32 * i

structure Facts (e : Env) (m : Bytes) (a : Args) : Prop where
  a0 : e.cpu.reg 10 = BitVec.ofNat 64 a.leaf
  a1 : e.cpu.reg 11 = BitVec.ofNat 64 a.branch
  a2 : e.cpu.reg 12 = BitVec.ofNat 64 a.gindex
  a3 : e.cpu.reg 13 = BitVec.ofNat 64 a.root
  a4 : e.cpu.reg 14 = BitVec.ofNat 64 a.valid
  lA : a.leaf % 8 = 0
  lF : a.leaf + 32 ≤ 2 ^ 64
  rA : a.root % 8 = 0
  rF : a.root + 32 ≤ 2 ^ 64
  gA : a.gindex % 8 = 0
  gF : a.gindex + 8 ≤ 2 ^ 64
  bA : a.branch % 8 = 0
  offLo : 24 ≤ branchOffset m a.branch
  offA : branchOffset m a.branch % 8 = 0
  sizeHi : branchOffset m a.branch + 32 * branchCount m a.branch ≤ branchSize m a.branch
  bF : a.branch + branchSize m a.branch ≤ 2 ^ 64
  vA : a.valid % 8 = 0
  vF : a.valid + 8 ≤ 2 ^ 64
  spA : (e.cpu.reg 2).toNat % 16 = 0
  spLo : 0x80000000 + 704 ≤ (e.cpu.reg 2).toNat
  spHi : (e.cpu.reg 2).toNat ≤ 0x100000000
  stL : StackOut (e.cpu.reg 2).toNat a.leaf 32
  stR : StackOut (e.cpu.reg 2).toNat a.root 32
  stG : StackOut (e.cpu.reg 2).toNat a.gindex 8
  stB : StackOut (e.cpu.reg 2).toNat a.branch 24
  stN : ∀ i, i < branchCount m a.branch → StackOut (e.cpu.reg 2).toNat (nodeAt m a i) 32
  stV : StackOut (e.cpu.reg 2).toNat a.valid 8

theorem facts {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) : Facts e m a := by
  obtain ⟨⟨lA, lF⟩, ⟨rA, rF⟩, ⟨gA, gF⟩, ⟨bA, offLo, offA, sizeHi, bF⟩, vA, vF, -, -, -, -⟩ := ent
  simp only [Fits] at lF rF gF bF vF
  have arg := adm.argRegs
  have sr : 0x80000000 + 704 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 := adm.stackRAM
  have lo : 704 ≤ (e.cpu.reg 2).toNat := by omega
  have notStack : ∀ p, (readable m a p ∨ writable m a p) → ¬Machine.stack bound e p := by
    intro p h st
    obtain ⟨-, r, w⟩ := adm.stackApart p st
    rcases h with h | h
    · exact r h
    · exact w h
  refine ⟨arg 0 (by simp [args]), arg 1 (by simp [args]), arg 2 (by simp [args]), arg 3 (by simp [args]),
    arg 4 (by simp [args]), lA, lF, rA, rF, gA, gF, bA, offLo, offA, sizeHi, bF, vA, vF,
    adm.spAligned, sr.1, sr.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inl hp))
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inr (.inr (.inl hp))))
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inr (.inl hp)))
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inr (.inr (.inr (.inl hp)))))
  · intro i hi
    unfold nodeAt
    refine stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inl (.inr (.inr (.inr (.inr ?_)))))
    unfold Within at hp ⊢
    omega
  · exact stackOut_of e (by omega) (by omega) lo fun p hp => notStack p (.inr hp)

/-- A contract u64 is the 64-bit load at its address. -/
theorem read64_u64 {e : Env} {m : Bytes} (mem : ∀ p, e.cpu.mem.read8 p = m p) {x : Nat} :
    e.cpu.mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  apply BitVec.eq_of_toNat_eq
  have h := Ssz.RISCV64.ContractBridge.u64At_read64 m e.cpu.mem mem x
  rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem readLE_lt (m : Bytes) : ∀ (a n : Nat), Ssz.Layout.readLE m a n < 256 ^ n
  | _, 0 => by simp [Ssz.Layout.readLE]
  | a, n + 1 => by
    have := readLE_lt m (a + 1) n
    have b : (Ssz.Layout.byteAt m a).toNat < 256 := (Ssz.Layout.byteAt m a).toNat_lt
    rw [Ssz.Layout.readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 := readLE_lt m x 8

end Ssz.RISCV64.ssz_verify_merkle_proof
