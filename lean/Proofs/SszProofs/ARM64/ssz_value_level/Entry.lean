import SszProofs.ARM64.ssz_value_level.Facts
import SszProofs.ARM64.ssz_value_level.Run
import SszProofs.ARM64.Bridge
import SszReference.Contract.ssz_value_level

/-!
The ARM64 `Machine` of `ssz_value_level` and the translation of the contract
entry (natural-number addresses) with `Admissible` into the machine facts of
`vrun`: the argument registers, the values the call reads, and the reads
(`RdOk`), which are readable bytes apart from the `Level`.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Descriptor DescriptorValid descriptorAt CtxFor TypeNode slotAt SlotRef)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Argument registers in ABI order. -/
def argList (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.level]

/-- The ARM64 machine of `ssz_value_level`: text offset 4832. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 4832 argList

abbrev Adm (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop :=
  Admissible 4832 (argList a) 0 (readable m a) (writable m a) e m

theorem adm_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (h : machine.admissible e m a) : Adm e m a := h

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem reg0 (adm : Adm e m a) : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx :=
  adm.argRegs 0 (by simp [argList])
theorem reg1 (adm : Adm e m a) : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.node :=
  adm.argRegs 1 (by simp [argList])
theorem reg2 (adm : Adm e m a) : e.state.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.slot :=
  adm.argRegs 2 (by simp [argList])
theorem reg3 (adm : Adm e m a) : e.state.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.level :=
  adm.argRegs 3 (by simp [argList])

theorem off_ofNat (A c : Nat) : BitVec.ofNat 64 A + BitVec.ofNat 64 c = BitVec.ofNat 64 (A + c) :=
  (BitVec.ofNat_add A c).symm

theorem rd64 (adm : Adm e m a) (A : Nat) : e.state.mem.read64 (BitVec.ofNat 64 A) = BitVec.ofNat 64 (u64At m A) :=
  read64_u64At m _ adm.memory A

theorem u64_lt (A : Nat) : u64At m A < 2 ^ 64 := MerkleWalkBounds.u64At_lt m A

/-! ## Readable bytes are apart from the `Level` -/

theorem apart_within {a n b k : Nat} {p : Crypto.Baseline.Address} (h : Ssz.Layout.Apart a n b k)
    (hp : Ssz.Layout.Within b k p) : ¬Ssz.Layout.Within a n p := by
  unfold Ssz.Layout.Apart at h; unfold Ssz.Layout.Within at hp ⊢; omega

theorem not_lv (he : entry m a) {p : Crypto.Baseline.Address} (h : readable m a p) :
    ¬Ssz.Layout.Within a.level 96 p := by
  obtain ⟨_, _, _, _, _, _, _, ⟨s1, s2, s3, s4⟩, sa, sv⟩ := he
  rcases h with (h | h | h | h) | h | h
  · exact apart_within s1 h
  · exact apart_within s2 h
  · exact apart_within s3 h
  · exact apart_within s4 h
  · exact apart_within sa h
  · exact sv p h

theorem lvl_fits (he : entry m a) : a.level + 96 ≤ 2 ^ 64 := he.2.2.2.2.2.2.1

/-- A u64 at `A + c` of readable bytes. -/
theorem rdok (he : entry m a) (adm : Adm e m a) (A c : Nat) (hA : A + c + 8 ≤ 2 ^ 64)
    (hr : ∀ p, Ssz.Layout.Within (A + c) 8 p → readable m a p) :
    RdOk e.state (WL (Lv e.state)) (BitVec.ofNat 64 A + BitVec.ofNat 64 c) := by
  rw [off_ofNat]
  refine ⟨fun i hi => adm.readPerm _ (hr _ (within_offset_nat hA hi)), fun p hp hw => ?_⟩
  rw [within_nat_iff hA] at hp
  unfold WL at hw
  rw [Lv, reg3 adm, within_nat_iff (by have := lvl_fits he; omega)] at hw
  apply not_lv he (hr p hp)
  unfold Ssz.Layout.Within at hw ⊢; omega

/-! ## The node records -/

theorem node_rec {d : Nat} (hv : DescriptorValid m d) (j : Nat) (hj : j < (descriptorAt m d).nodesCount) :
    d ≤ (descriptorAt m d).nodeAddr j ∧ (descriptorAt m d).nodeAddr j + 72 ≤ d + (descriptorAt m d).size := by
  obtain ⟨_, hfit, _, _, h1, _, h2, _⟩ := hv
  have e1 : Ssz.Layout.nodeStride = 72 := rfl
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  simp only [e1, e2] at h1 h2
  unfold Descriptor.nodeAddr
  rw [e1]
  have : (descriptorAt m d).base = d := rfl
  rw [this]
  constructor
  · omega
  · have : 72 * j + 72 ≤ 72 * (descriptorAt m d).nodesCount := by omega
    omega

theorem node_read (he : entry m a) {d : Nat} (hd : a.desc = d) (j : Nat) (hj : j < (descriptorAt m d).nodesCount)
    (c : Nat) (hc : c + 8 ≤ 72) (p : Crypto.Baseline.Address)
    (hp : Ssz.Layout.Within ((descriptorAt m d).nodeAddr j + c) 8 p) : readable m a p := by
  subst hd
  have := node_rec he.1.1 j hj
  left; left
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *
  omega

theorem node_fits (he : entry m a) {d : Nat} (hd : a.desc = d) (j : Nat) (hj : j < (descriptorAt m d).nodesCount)
    (c : Nat) (hc : c + 8 ≤ 72) : (descriptorAt m d).nodeAddr j + c + 8 ≤ 2 ^ 64 := by
  subst hd
  have := node_rec he.1.1 j hj
  have := he.1.1.2.1
  unfold Fits at this
  omega

/-- The node of the call: its index, its record and its fields. -/
theorem node_of (he : entry m a) :
    nodeIndex m a < (D m a).nodesCount ∧ a.node = (D m a).nodeAddr (nodeIndex m a) ∧
      (D m a).node? (nodeIndex m a) = some (Ssz.Layout.nodeAt m a.node) := by
  obtain ⟨j, hj, hn⟩ := he.2.1
  have hi : nodeIndex m a = j := by
    unfold nodeIndex; rw [hn]; exact MerkleLevels.nodeIndex_nodeAddr _ j
  rw [hi]
  refine ⟨hj, hn, ?_⟩
  unfold Descriptor.node?
  rw [if_pos hj, ← hn]; rfl

end

end Ssz.ARM64.ssz_value_level
