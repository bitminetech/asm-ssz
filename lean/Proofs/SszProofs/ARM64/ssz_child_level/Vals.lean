import SszProofs.ARM64.ssz_child_level.Entry
import SszProofs.ARM64.ssz_child_level.Ref

/-!
The machine values of `ssz_child_level` (`Defs.lean`) as contract values: the
index, the `Level` fields, the scan values of the variable mode (`vAt` is
`walkFrom`), and the child slot and node (`slotP`, `slotB`, `slotF`, `argA`)
as `Ref.cs`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Level levelAt formPlace formNested modeFixed modeVariable modeFields)
open Ssz.Reference (walkFrom)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem lvl_fit (he : entry m a) : a.level + 96 ≤ 2 ^ 64 := he.2.2.2.1
theorem idx_fit (he : entry m a) : a.index + 8 ≤ 2 ^ 64 := he.2.2.2.2.2.1

theorem lt64 (A : Nat) : u64At m A < 2 ^ 64 := MerkleWalkBounds.u64At_lt m A

/-- A load of field bytes `[level + j, level + j + 8)`. -/
theorem rdL (he : entry m a) (adm : Adm e m a) (j : Nat) (hj : j + 8 ≤ 96) :
    (m0 e.state).read64 (cL e.state + BitVec.ofNat 64 j) = BitVec.ofNat 64 (u64At m (a.level + j)) := by
  have hf := lvl_fit he
  rw [cL_eq adm, off_ofNat]
  refine rd0 adm (by omega) fun p hp => Or.inl (Or.inr (Or.inl ?_))
  unfold Ssz.Layout.Within at hp ⊢; unfold Ssz.Layout.levelSize; omega

theorem cI_eq (he : entry m a) (adm : Adm e m a) : cI e.state = BitVec.ofNat 64 (idx m a) := by
  have hf := idx_fit he
  show (m0 e.state).read64 (cX e.state + 0#64) = _
  rw [cX_eq adm, BitVec.add_zero]
  exact rd0 adm (by omega) fun p hp => Or.inl (Or.inr (Or.inr (Or.inl hp)))

theorem cM_eq (he : entry m a) (adm : Adm e m a) : cM e.state = BitVec.ofNat 64 (L m a).mode := by
  show (m0 e.state).read64 (cL e.state + BitVec.ofNat 64 0) = _
  rw [rdL he adm 0 (by omega), Nat.add_zero]; rfl

theorem mode_eq (he : entry m a) (adm : Adm e m a) (c : Nat) (hc : c < 2 ^ 64) :
    cM e.state = BitVec.ofNat 64 c ↔ (L m a).mode = c := by
  rw [cM_eq he adm]; exact ofNat_eq_lit (lt64 _) hc

/-! ## The scan of the variable mode -/

/-- `vAt` from the address of nested value `i` is the address of nested value `i + n`. -/
theorem vAt_walk (mem : Memory) (b : Nat) :
    ∀ n i, (∀ j, j < n → mem.read64 (BitVec.ofNat 64 (walkFrom m (i + j) b)) =
        BitVec.ofNat 64 (u64At m (walkFrom m (i + j) b))) →
      vAt mem n (BitVec.ofNat 64 (walkFrom m i b)) = BitVec.ofNat 64 (walkFrom m (i + n) b)
  | 0, i, _ => rfl
  | n + 1, i, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    show vAt mem n (BitVec.ofNat 64 (walkFrom m i b) + mem.read64 (BitVec.ofNat 64 (walkFrom m i b) + 0#64)) = _
    rw [BitVec.add_zero, h0, ← BitVec.ofNat_add]
    have e1 : walkFrom m i b + u64At m (walkFrom m i b) = walkFrom m (i + 1) b := by
      rw [MerkleLevels.walkFrom_add m i 1]; rfl
    rw [e1, vAt_walk mem b n (i + 1) (fun j hj => by rw [show i + 1 + j = i + (j + 1) by omega]; exact h (j + 1) (by omega)),
      show i + 1 + n = i + (n + 1) by omega]

end

end Ssz.ARM64.ssz_child_level
