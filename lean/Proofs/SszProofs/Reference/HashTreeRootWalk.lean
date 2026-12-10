import SszReference.Reference.HashTreeRootWalk
import SszReference.Contract.ssz_hash_tree_root
import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.SubtreeContract

/-!
`ssz_hash_tree_root` through its step-level reference:

- `typedValue_some`: on every entry the EthLib type and value exist;
- `scratchNeed_eq`: the root node's `scratch` is 256 + its work area, so a scratch that
  passes the size check leaves the work area `ssz_level_root` needs (`scratch_work`);
- `HashTreeRoot.result_iff_walk`: the contract result through `hashTreeRootWalk`.
-/
namespace Ssz.Proofs.Reference.HashTreeRootWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0 Ssz.Contract.L2

theorem typedValue_some (m : Memory) (type value : Nat) (h : TypedValue m type value) :
    ∃ desc v, typedValue m type value = some (desc, v) ∧ (descriptorAt m type).rootDesc = some desc ∧
      ValueValid m type value v := by
  obtain ⟨hv, v, hval⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨desc, hd, _⟩, _⟩ := hv
  refine ⟨desc, v, ?_, hd, hval⟩
  have hr : valueOf m type value = some v := hval.2.2
  simp [typedValue, hd, hr, bind, pure]

theorem scratchNeed_eq (m : Memory) (type : Nat) (hv : DescriptorValid m type) :
    scratchNeed m type = scrWork + workNeed (descriptorAt m type) (descriptorAt m type).root := by
  obtain ⟨_, _, _, _, _, _, _, hroot, hN, _⟩ := hv
  obtain ⟨n, x, hn, hx, _, _, _, _, _, hs, _⟩ := hN _ hroot
  unfold scratchNeed rootNode workNeed
  rw [hn, hx]
  simp only [Option.getD_some, Option.map_some, hs]
  rfl

/-- The work area of step 6: at a multiple of 8, it ends where the scratch ends, and it
has the bytes `ssz_level_root` needs once the size check passes. -/
theorem scratch_work (m : Memory) (type scratch : Nat) (hv : DescriptorValid m type) (h8 : scratch % 8 = 0)
    (hs : ¬scratchSize m scratch < (rootNode m type).scratch) :
    scrWorkAt scratch % 8 = 0 ∧ scrLevelAt scratch % 8 = 0 ∧ scrLevelAt scratch + levelSize = scrWorkAt scratch ∧
      scrWorkAt scratch + scrWorkSize (scratchSize m scratch) = scratch + scratchSize m scratch ∧
      workNeed (descriptorAt m type) (descriptorAt m type).root ≤ scrWorkSize (scratchSize m scratch) := by
  have he := scratchNeed_eq m type hv
  unfold scratchNeed at he
  unfold scrWorkAt scrLevelAt scrWorkSize levelSize
  unfold scrWork at he ⊢
  unfold scrLevel
  refine ⟨by omega, by omega, rfl, by omega, by omega⟩

end Ssz.Proofs.Reference.HashTreeRootWalk

namespace Ssz.Proofs.Reference.HashTreeRootWalk.HashTreeRoot

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L2
  Ssz.Contract.HashTreeRoot Ssz.Proofs.Reference.HashTreeRootWalk

/-- The contract result of `ssz_hash_tree_root` through the step-level reference. -/
theorem result_iff_walk (m : Memory) (a : Args) (status : Nat) (m' : Memory) (he : spec.entry m a) :
    spec.result m a status m' ↔
      match hashTreeRootWalk m a.type a.value (scratchSize m a.scratch) with
      | .ok r => status = Status.OK ∧ rootAt m' a.root = r
      | .error c => status = c := by
  obtain ⟨htv, _⟩ := he
  have hv := htv.1
  have hk := ValueLevelWalk.kind_ne_zero m a.type hv
  obtain ⟨desc, v, htyped, hd, hval⟩ := typedValue_some m a.type a.value htv
  show result m a status m' ↔ _
  unfold result hashTreeRootWalk scratchNeed
  by_cases hs : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs]
    have hr : reference m a = .ok (levelRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
        (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value))) := by
      unfold reference
      rw [htyped]
      exact MerkleLinks.hashTreeRoot_composes m a.type a.value desc v hv hval hd
    rw [hr]
    dsimp only
    rw [ValueLevelWalk.valueLevelWalk_eq _ hk (ValueLevelWalk.spineOk m a.type hv)]
    rfl

end Ssz.Proofs.Reference.HashTreeRootWalk.HashTreeRoot
