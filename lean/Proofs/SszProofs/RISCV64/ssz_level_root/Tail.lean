import SszProofs.RISCV64.ssz_level_root.Mid
import SszProofs.RISCV64.ssz_level_root.Fin

/-! `ssz_level_root`: the state at 0x13e6 that both paths reach (`AtFin`), and the end of the
run from it (`finish`): LEAVE restores the saved registers and returns `SSZ_OK`. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)

local notation "ofN" => BitVec.ofNat 64

/-- The state at 0x13e6. -/
structure AtFin (b : Nat) (e : Env) (m : Bytes) (a : Args) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x13e6
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  auth : Auth e.cpu.mem u.mem
  placed : Placed e.base u.mem
  chg : Chg b e (writable m a) m u.mem
  res : result m a 0 (fun p => u.mem.read8 p)

/-- The state at the return. -/
structure Ends (e : Env) (m : Bytes) (a : Args) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ x ∈ calleeSaved, t.reg x = e.cpu.reg x
  res : result m a (t.reg 10).toNat (fun p => t.mem.read8 p)

theorem finish {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) (hb : 144 ≤ b) {u : CPU}
    (h : AtFin b e m a u) :
    ∃ t, Done e.base u t (finAcc e.base (e.cpu.reg 2)) 14 [] ∧ (∀ x ∈ finAcc e.base (e.cpu.reg 2), Q b e m a x) ∧
      Ends e m a t ∧ Chg b e (writable m a) m t.mem := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true :=
    fun j h0 hj => (adm.stackPerm _ (stack_below j h0 (by omega) big rfl)).1
  obtain ⟨t, d, tpc, t2, tk, t10, tx, tm⟩ := fin adm.placed h.auth h.pc (e.cpu.reg 2) h.sp (by omega)
    adm.spAligned canR
  refine ⟨t, d, ?_, ⟨?_, t2, ?_, ?_⟩, by rw [tm]; exact h.chg⟩
  · intro x hx
    simp only [finAcc, leaveAcc, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range'_1,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩ | hx | hx
    · exact Footprint.ok_fetch _ _
    · rcases hx with rfl | rfl
      · exact Footprint.ok_fetch _ _
      · exact ok_read_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
    · subst hx; exact Footprint.ok_fetch _ _
    · subst hx; exact Footprint.ok_fetch _ _
  · rw [tpc, h.slots 0 (by omega)]
    exact aligned_return _ adm.raEven
  · intro x hx
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [tx 8 (by decide) (by decide) (by decide), h.r8]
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
    · rw [tx 27 (by decide) (by decide) (by decide), h.r27]
  · rw [t10, tm]; exact h.res

end Ssz.RISCV64.ssz_level_root
