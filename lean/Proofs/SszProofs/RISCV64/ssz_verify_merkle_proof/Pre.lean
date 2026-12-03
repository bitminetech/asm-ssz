import SszProofs.RISCV64.ssz_verify_merkle_proof.Facts
import SszProofs.RISCV64.ssz_verify_merkle_proof.Listed

/-! `ssz_verify_merkle_proof` from its entry through ENTER and `ld s3, 0(a2)`,
then the bit-length loop that computes the depth of the generalized index. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within Apart Fits u64At gindexAt)
open Ssz.RISCV64 (localAt shaBase routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites InTop)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN)
open Ssz.RISCV64.Mem (writes)

theorem span : 0x2480 ≤ imageSpan := by unfold imageSpan Image.shaOffset; omega

theorem toNat_ofNat_of {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem add0 (x : Addr) : x + 0x0 = x := by bv_omega

/-- Frame byte `k` of the 224-byte frame, from the stack pointer after ENTER. -/
def fr (S k : Nat) : Addr := BitVec.ofNat 64 (S - 224 + k)

theorem fr_toNat {S k : Nat} (h : S < 2 ^ 64) (hk : k ≤ 224) (big : 224 ≤ S) : (fr S k).toNat = S - 224 + k :=
  toNat_ofNat_of (by omega)

theorem sp_fr {sp : Addr} (big : 224 ≤ sp.toNat) : sp + -(BitVec.ofNat 64 224) = fr sp.toNat 0 := by
  unfold fr; bv_omega

theorem stack_sub (e : Env) {j : Nat} (h0 : 0 < j) (h1 : j ≤ 704) (big : 704 ≤ (e.cpu.reg 2).toNat) :
    Machine.stack bound e (e.cpu.reg 2 - BitVec.ofNat 64 j) := by
  unfold Machine.stack bound; bv_omega

theorem stack_of_top {e : Env} {p : Addr} (h : InTop (e.cpu.reg 2) p) : Machine.stack bound e p := by
  unfold InTop at h; unfold Machine.stack bound; omega

/-- Every byte of the 224-byte frame is a stack byte. -/
theorem stack_fr (e : Env) (big : 704 ≤ (e.cpu.reg 2).toNat) {k : Nat} (hk : k < 224) :
    Machine.stack bound e (fr (e.cpu.reg 2).toNat k) := by
  unfold Machine.stack bound fr; bv_omega

theorem stack_fr_add (e : Env) (big : 704 ≤ (e.cpu.reg 2).toNat) {k i : Nat} (hk : k + i < 224) :
    Machine.stack bound e (fr (e.cpu.reg 2).toNat k + BitVec.ofNat 64 i) := by
  unfold Machine.stack bound fr; bv_omega

/-- Memory outside the stack region is as at entry. -/
def Out (e : Env) (m : Bytes) (c : CPU) : Prop := ∀ p, ¬Machine.stack bound e p → c.mem.read8 p = m p

/-- The saved-register slots hold their registers. -/
def Slots (e : Env) (c : CPU) : Prop := ∀ k, k < 11 → c.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)

def preAcc0 (base sp : Addr) (gindex : Nat) : List Access :=
  enterAcc base 0x1ad0 sp ++ [.fetch (base + BitVec.ofNat 64 0x1ae8) 4, .read (BitVec.ofNat 64 gindex + 0x0) .double]

set_option maxHeartbeats 1000000 in
/-- ENTER and `ld s3, 0(a2)`. -/
theorem pre0 {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ c, Seg e.base e.cpu.mem e.cpu 0 c 0 (preAcc0 e.base (e.cpu.reg 2) a.gindex) 13 [] ∧
      c.pc = e.base + BitVec.ofNat 64 0x1aec ∧ c.reg 2 = fr (e.cpu.reg 2).toNat 0 ∧
      c.reg 19 = BitVec.ofNat 64 (gindexAt m a.gindex) ∧
      (∀ x, x ≠ 2 → x ≠ 19 → c.reg x = e.cpu.reg x) ∧ Slots e c ∧ Out e m c := by
  have F := facts ent adm
  have placed := adm.placed
  have auth := Ssz.RISCV64.Bytes.Auth.refl e.cpu.mem
  have sp := span
  have hS : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have pc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0x1ad0 := adm.pc
  obtain ⟨t1, g1, p1, r2_1, rx_1, m_1⟩ := Ssz.RISCV64.FrameMacros.enter (F := 224) 0 placed auth pc0
    (by omega) (by decide) (by decide) (by decide) (by omega) F.spA
    (by rw [Listed.at_0]; rfl)
    (by
      intro k hk
      match k, hk with
      | 0, _ => exact Listed.at_2
      | 1, _ => exact Listed.at_4
      | 2, _ => exact Listed.at_6
      | 3, _ => exact Listed.at_8
      | 4, _ => exact Listed.at_a
      | 5, _ => exact Listed.at_c
      | 6, _ => exact Listed.at_e
      | 7, _ => exact Listed.at_10
      | 8, _ => exact Listed.at_12
      | 9, _ => exact Listed.at_14
      | 10, _ => exact Listed.at_16)
    (fun j h0 h1 => (adm.stackPerm _ (stack_sub e h0 (by omega) hS)).2)
  have c12 : t1.reg 12 = BitVec.ofNat 64 a.gindex := (rx_1 12 (by decide)).trans F.a2
  have gF := F.gF
  have gN : (BitVec.ofNat 64 a.gindex + 0x0).toNat = a.gindex := by
    rw [add0, toNat_ofNat_of (by omega)]
  obtain ⟨t2, g2, p2, r_2, m_2⟩ := Ssz.RISCV64.Ops.ld (N := 0x1ae8) (k := 4) 0 placed g1.auth p1 (by omega)
    (by decide) Listed.at_18 (by rw [c12, gN]; exact F.gA)
    (by
      rw [c12]
      apply Ssz.RISCV64.Mem.canRead_from
      intro i hi
      apply adm.readPerm
      right; left; unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_ofNat_of (by omega)]
      omega)
  rw [c12] at g2
  have notTop : ∀ p, ¬Machine.stack bound e p → ¬InTop (e.cpu.reg 2) p := fun p h ht => h (stack_of_top ht)
  have outE : ∀ p, ¬Machine.stack bound e p → t1.mem.read8 p = m p := by
    intro p hp
    rw [m_1, Ssz.RISCV64.FrameMacros.enter_read8 _ _ (by omega) _ (notTop p hp), adm.memory]
  have s3 : t2.reg 19 = BitVec.ofNat 64 (gindexAt m a.gindex) := by
    rw [regSet (by decide) r_2, c12, add0, m_1, Ssz.RISCV64.Mem.writes_read64_outside]
    · rw [read64_u64 adm.memory]; rfl
    · intro w hw i hi
      simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
      obtain ⟨k, hk, rfl⟩ := hw
      have st := F.stG
      unfold StackOut at st
      unfold slot; bv_omega
  refine ⟨t2, (g1.trans g2).cast rfl rfl rfl, p2, ?_, s3, ?_, ?_, ?_⟩
  · rw [regKeep r_2 2 (by decide), r2_1, sp_fr (by omega)]
  · intro x h2 h19
    rw [regKeep r_2 x h19, rx_1 x h2]
  · intro k hk
    rw [m_2, m_1, Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk]
  · intro p hp; rw [m_2]; exact outE p hp

end Ssz.RISCV64.ssz_verify_merkle_proof
