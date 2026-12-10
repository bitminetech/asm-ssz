import SszProofs.RISCV64.ssz_subtree_root.Pre

/-! `ssz_subtree_root` at offset 0x65e: `li a0, SSZ_OK` and LEAVE 32 (`finish`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)
open Ssz.RISCV64.ssz_level_root (stack_below ok_read_stack)

local notation "ofN" => BitVec.ofNat 64

theorem listed_leave : ∀ k, k < 11 → localAt (0x660 + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (128 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_1b0
  | 1, _ => exact at_1b2
  | 2, _ => exact at_1b4
  | 3, _ => exact at_1b6
  | 4, _ => exact at_1b8
  | 5, _ => exact at_1ba
  | 6, _ => exact at_1bc
  | 7, _ => exact at_1be
  | 8, _ => exact at_1c0
  | 9, _ => exact at_1c2
  | 10, _ => exact at_1c4

/-- The accesses of the end. -/
def finAcc (base : Addr) (sp : Addr) : List Access :=
  [.fetch (base + ofN 0x65e) 2] ++ leaveAcc base 0x660 sp

theorem fin {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x65e) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 128)) (big : 128 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t (finAcc base sp) 14 [] ∧ t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 0 ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi 0 placed auth pc (by imgS) (by decide) at_1ae
  have u12 : u1.reg 2 = u.reg 2 := by rw [r1]; rfl
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 128) sp placed g1.auth p1 (by imgS)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u12, spNow]) listed_leave at_1c6 at_1c8 canR
  refine ⟨t, (g1.done g).cast rfl rfl rfl, ?_, t2, ?_, ?_, ?_, by rw [tm, m1]⟩
  · rw [pt, m1]
  · intro k hk; rw [tk k hk, m1]
  · have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
    rw [tx 10 (by decide) ne, r1]; simp [CPU.reg]
  · intro x h2 h10 hs
    rw [tx x h2 hs, r1, if_neg h10]
    split
    · next z => subst z; simp [CPU.reg]
    · rfl

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The state at 0x65e. -/
structure AtFin (b : Nat) (e : Env) (m : Bytes) (a : Args) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x65e
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  auth : Auth e.cpu.mem u.mem
  chg : Chg b e (writable m a) m u.mem
  res : result m a 0 (fun p => u.mem.read8 p)

/-- The state at the return. -/
structure Ends (e : Env) (m : Bytes) (a : Args) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ x ∈ calleeSaved, t.reg x = e.cpu.reg x
  res : result m a (t.reg 10).toNat (fun p => t.mem.read8 p)

theorem finish (adm : Adm b e m a) (hb : 128 ≤ b) {u : CPU} (h : AtFin b e m a u) :
    ∃ t, Done e.base u t (finAcc e.base (e.cpu.reg 2)) 14 [] ∧ (∀ x ∈ finAcc e.base (e.cpu.reg 2), Q b e m a x) ∧
      Ends e m a t ∧ Chg b e (writable m a) m t.mem ∧ t.mem = u.mem := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true :=
    fun j h0 hj => (adm.stackPerm _ (stack_below j h0 (by omega) big rfl)).1
  have placed := placed_of_chg adm h.auth h.chg
  obtain ⟨t, d, tpc, t2, tk, t10, tx, tm⟩ := fin (base := e.base) adm.placed h.auth h.pc (e.cpu.reg 2) h.sp (by omega)
    adm.spAligned canR
  refine ⟨t, d, ?_, ⟨?_, t2, ?_, ?_⟩, by rw [tm]; exact h.chg, tm⟩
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

end

end Ssz.RISCV64.ssz_subtree_root
