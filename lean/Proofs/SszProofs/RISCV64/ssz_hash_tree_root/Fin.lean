import SszProofs.RISCV64.ssz_hash_tree_root.Pre

/-! `ssz_hash_tree_root` at LEAVE 32 (offset 0x16aa): the state both paths reach (`AtL`) and the
end of the run from it (`finish`); the two `li a0` before it. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

theorem listed_leave : ∀ k, k < 11 → localAt (0x16aa + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (128 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_ca
  | 1, _ => exact at_cc
  | 2, _ => exact at_ce
  | 3, _ => exact at_d0
  | 4, _ => exact at_d2
  | 5, _ => exact at_d4
  | 6, _ => exact at_d6
  | 7, _ => exact at_d8
  | 8, _ => exact at_da
  | 9, _ => exact at_dc
  | 10, _ => exact at_de

/-- The state at LEAVE with status `st`. -/
structure AtL (b : Nat) (e : Env) (m : Bytes) (a : Args) (st : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x16aa
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  a0 : u.reg 10 = ofN st
  slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  auth : Auth e.cpu.mem u.mem
  placed : Placed e.base u.mem
  chg : Chg b e (writable m a) m u.mem
  res : result m a st (fun p => u.mem.read8 p)

/-- The state at the return. -/
structure Ends (e : Env) (m : Bytes) (a : Args) (st : Nat) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ x ∈ calleeSaved, t.reg x = e.cpu.reg x
  st : (t.reg 10).toNat = st
  res : result m a (t.reg 10).toNat (fun p => t.mem.read8 p)

/-- The accesses of LEAVE. -/
def finAcc (base : Addr) (sp : Addr) : List Access := leaveAcc base 0x16aa sp

theorem finish {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) (hb : 128 ≤ b) {st : Nat}
    (hst : st < 2 ^ 64) {u : CPU} (h : AtL b e m a st u) :
    ∃ t, Done e.base u t (finAcc e.base (e.cpu.reg 2)) 13 [] ∧ (∀ x ∈ finAcc e.base (e.cpu.reg 2), Q b e m a x) ∧
      Ends e m a st t ∧ Chg b e (writable m a) m t.mem := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true :=
    fun j h0 hj => (adm.stackPerm _ (ssz_level_root.stack_below j h0 (by omega) big rfl)).1
  obtain ⟨t, d, tpc, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 128) (e.cpu.reg 2) adm.placed h.auth h.pc
    (by imgH) (by decide) (by decide) (by decide) (by omega) adm.spAligned h.sp listed_leave at_e0 at_e2 canR
  have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
  have t10 : t.reg 10 = ofN st := by rw [tx 10 (by decide) ne, h.a0]
  have s10 : (t.reg 10).toNat = st := by rw [t10, toNat_of hst]
  refine ⟨t, d, ?_, ⟨?_, t2, ?_, s10, ?_⟩, by rw [tm]; exact h.chg⟩
  · intro x hx
    simp only [finAcc, leaveAcc, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range'_1,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨k, hk, hx⟩ | hx | hx
    · rcases hx with rfl | rfl
      · exact Footprint.ok_fetch _ _
      · exact ssz_level_root.ok_read_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
    · subst hx; exact Footprint.ok_fetch _ _
    · subst hx; exact Footprint.ok_fetch _ _
  · rw [tpc, h.slots 0 (by omega)]
    exact aligned_return _ adm.raEven
  · intro x hx
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [tx 8 (by decide) (by decide), h.r8]
    · rw [show (9 : Reg) = savedReg 1 from rfl, tk 1 (by omega), h.slots 1 (by omega)]
    · rw [show (18 : Reg) = savedReg 2 from rfl, tk 2 (by omega), h.slots 2 (by omega)]
    · rw [show (19 : Reg) = savedReg 3 from rfl, tk 3 (by omega), h.slots 3 (by omega)]
    · rw [show (20 : Reg) = savedReg 4 from rfl, tk 4 (by omega), h.slots 4 (by omega)]
    · rw [show (21 : Reg) = savedReg 5 from rfl, tk 5 (by omega), h.slots 5 (by omega)]
    · rw [show (22 : Reg) = savedReg 6 from rfl, tk 6 (by omega), h.slots 6 (by omega)]
    · rw [show (23 : Reg) = savedReg 7 from rfl, tk 7 (by omega), h.slots 7 (by omega)]
    · rw [show (24 : Reg) = savedReg 8 from rfl, tk 8 (by omega), h.slots 8 (by omega)]
    · rw [show (25 : Reg) = savedReg 9 from rfl, tk 9 (by omega), h.slots 9 (by omega)]
    · rw [show (26 : Reg) = savedReg 10 from rfl, tk 10 (by omega), h.slots 10 (by omega)]
    · rw [tx 27 (by decide) (by decide), h.r27]
  · rw [s10, tm]; exact h.res

/-- The slots of ENTER after stores away from them. -/
theorem slots_of {b : Nat} {e : Env} {M : Memory} {W : List (Addr × Addr)} (big : 128 ≤ (e.cpu.reg 2).toNat)
    (hW : ∀ w ∈ W, ∀ k < 11, ∀ i < 8, 8 ≤ (slot (e.cpu.reg 2) k + ofN i - w.1).toNat) {k : Nat} (hk : k < 11) :
    (Ssz.RISCV64.Mem.writes (Ssz.RISCV64.Mem.writes M (enterWrites e.cpu)) W).read64 (slot (e.cpu.reg 2) k) =
      e.cpu.reg (savedReg k) := by
  rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw i hi => hW w hw k hk i hi),
    Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk]

end Ssz.RISCV64.ssz_hash_tree_root
