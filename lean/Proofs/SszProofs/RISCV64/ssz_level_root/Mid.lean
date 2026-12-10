import SszProofs.RISCV64.ssz_level_root.Call1
import SszProofs.Reference.MerklePacked

/-! `ssz_level_root` after its first call: the bytes of `level` (first 64), of the `Ctx` and of the
`sha` header are outside the write footprint of the contract. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn u64At_same)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- Equal 8-byte words have equal bytes. -/
theorem sameBytes_of_u64eq {M M' : Bytes} {A : Nat} (h : u64At M A = u64At M' A) : SameBytes M M' A 8 := by
  intro i hi
  have e1 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M 8 A i hi
  have e2 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M' 8 A i hi
  unfold u64At at h
  rw [h, e2] at e1
  exact (BitVec.eq_of_toNat_eq e1.symm).symm

/-- The first 64 bytes of `level` are not in the callee's footprint. -/
theorem level_notW (ent : entry m a) {p : Address} (hp : Within a.level 64 p) :
    ¬(Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ Ssz.Contract.L0.walkBytes a.level p ∨
      Ssz.Contract.L0.shaInput m a.ctx p) := by
  obtain ⟨_, _, _, _, _, _, _, h2, h3, _, _, h6, _⟩ := ent
  have h6' := h6.2.2.1
  unfold Apart at h2 h3 h6'
  unfold Within levelSize at *
  unfold Ssz.Contract.L0.walkBytes Ssz.Contract.L0.shaInput Within
  omega

/-- The `Ctx` is not in the callee's footprint. -/
theorem ctx_notW (ent : entry m a) {p : Address} (hp : Within a.ctx 64 p) :
    ¬(Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ Ssz.Contract.L0.walkBytes a.level p ∨
      Ssz.Contract.L0.shaInput m a.ctx p) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h4, h5, h6, _, _, _, hx⟩ := ent
  have a1 := h4.2.1; have a2 := h5.2.1; have a3 := h6.2.1; have a4 := hx.1
  unfold Apart at a1 a2 a3 a4
  unfold Within levelSize at *
  unfold Ssz.Contract.L0.walkBytes Ssz.Contract.L0.shaInput Within
  omega

/-- The `sha` header is not in the callee's footprint. -/
theorem sha_notW (ent : entry m a) {p : Address} (hp : Within (ctxSha m a.ctx) 24 p) :
    ¬(Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ Ssz.Contract.L0.walkBytes a.level p ∨
      Ssz.Contract.L0.shaInput m a.ctx p) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h4, h5, h6, _⟩ := ent
  have a1 := h4.2.2.1; have a2 := h5.2.2.1; have a3 := h6.2.2.1
  unfold Apart at a1 a2 a3
  unfold Within levelSize at *
  unfold Ssz.Contract.L0.walkBytes Ssz.Contract.L0.shaInput Within
  omega

end

end Ssz.RISCV64.ssz_level_root
