import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_level_leaf.Code
import SszProofs.ARM64.MerkleRecStep4

/-!
The frame of `ssz_level_leaf` (ENTER 0: a 96-byte frame, the frame record only).

`Wl s Wc B`: the bytes a stretch after ENTER may change: the caller's writable bytes
`Wc` and the stack below the frame (`B` bytes granted below the entry SP).
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec

set_option maxRecDepth 100000

abbrev s0 (s : State) : State := enterState s 96
abbrev S0 (s : State) : BitVec 64 := (s0 s).sp

/-- Only X18 is held fixed by `Ctx`; LEAVE restores X19 to X30 from the frame. -/
def F18 (n : Nat) : Bool := n == 18

/-- The bytes a stretch may change, besides the frame record. -/
def Wl (s : State) (Wc : BitVec 64 → Prop) (B : Nat) (p : BitVec 64) : Prop :=
  Wc p ∨ (s.sp.toNat - B ≤ p.toNat ∧ p.toNat < (S0 s).toNat)

theorem s0_reg (s : State) (j : BitVec 5) (h : j ≠ 29#5) : (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) :=
  (enter_regs s 96).2.2.2.2.1 j h

theorem S0_eq' (s : State) : S0 s = s.sp + (0 - BitVec.ofNat 64 96) := (enter_regs s 96).1

theorem S0_eq (s : State) : S0 s = s.sp - BitVec.ofNat 64 96 := by
  rw [S0_eq']; bv_omega

theorem m0_eq (s : State) :
    (s0 s).mem = enterMem s.mem (s.sp + (0 - BitVec.ofNat 64 96)) (fun n => s.readReg64 (x n)) :=
  (enter_regs s 96).2.2.2.2.2

theorem enter_keep (s : State) : Ssz.ARM64.ssz_verify_merkle_proof.Keep s.mem (s0 s).mem := by
  intro p
  rw [m0_eq]
  exact ⟨fun h => enter_canRead _ _ _ _ _ h, enter_canWrite _ _ _ _ _⟩

end Ssz.ARM64.ssz_level_leaf.T
