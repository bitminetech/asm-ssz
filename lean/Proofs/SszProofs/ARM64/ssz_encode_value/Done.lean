import SszProofs.ARM64.ssz_encode_value.Entry
import SszProofs.ARM64.MerkleRecGood
import SszProofs.Reference.EncodeComposes
import SszProofs.Reference.CallSiteEncodeChildCall
import SszProofs.Reference.CallSiteBounds

/-!
The end of one call of `ssz_encode_value` for the induction step.

- `wb m a`: the walk of the call (one step; its recursive calls are the walk at
  `fuelC`).
- `stepBound m a`: 128 × (2 × levels × encoded length + 1) instructions.
- `Done e m a u evs`: the state `u` at label 90 (888) after the events `evs` from the
  state after ENTER, with `Ctx` (X18 kept, writes only in `Wset`), the guarantees of
  the events towards the caller (`Good`), `cursor.out` moved past the walk and the
  walk's bytes written in write mode, and the step count.
- `equalAt_of_done`: `EqualAt` of the induction contract from `Done`: ENTER, the body,
  label 90, LEAVE and RET.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (Ctx)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure encStack)
open Ssz.Layout (HoldsU64 HoldsBytes)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The entry condition together with an accepted reference: the case of `step` this proof
covers (`ok`). -/
structure EntryK (m : Bytes) (a : Args) : Prop where
  entry : entry m a
  ok : ∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes

instance (m : Bytes) (a : Args) : Coe (EntryK m a) (entry m a) := ⟨EntryK.entry⟩

/-- The walk of the call. -/
abbrev wb (m : Bytes) (a : Args) : ByteArray :=
  Ssz.Reference.encStep (D m a) m
    (Ssz.Reference.encWalk (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)))
    (nodeIndex m a) (slotRef m a) ByteArray.empty

/-- The instruction bound: 128 × (2 × levels × encoded length + 1). -/
def stepBound (m : Bytes) (a : Args) : Nat := 128 * (2 * encMeasure m a * encodedLength m a + 1)

/-- The state at label 90 of one call. -/
structure Done (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) : Prop where
  seg : Seg e.base e.sha (ret e) (enterState e.state 144) u evs
  ctx : Ctx e.base e.sha (enterState e.state 144) F18 (Wset e (writable m a)) u
  pc : u.pc = e.base + BitVec.ofNat 64 5808
  good : Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a) evs
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (wb m a).size)
  out : writes m a = true → HoldsBytes (fun p => u.mem.read8 p) (out m a) (wb m a)
  len : evs.length + 16 ≤ stepBound m a

section
variable {e : Env} {m : Bytes} {a : Args}

theorem lv_pos (he : entry m a) : 1 ≤ encMeasure m a := by
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := he.1.1.2.2.2.2.2.2.2.2.1
  obtain ⟨i, hi, hn⟩ := he.2.1
  have : nodeIndex m a = i := by
    show (D m a).nodeIndex a.node = i
    rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  obtain ⟨_, x, _, hx, _⟩ := hN i hi
  unfold encMeasure Ssz.Proofs.Reference.CallSite.Measure.levelsOf
  show 1 ≤ ((Ssz.Layout.Builder.info (D m a) (D m a).fuel (nodeIndex m a)).map (·.levels)).getD 0
  rw [this, hx]
  exact Ssz.Proofs.Reference.CallSite.Bounds.info_levels_pos _ _ _ _ hx

theorem stack144 (he : entry m a) : 144 ≤ levelStack m a := by
  have := lv_pos he
  unfold levelStack encStack; omega

/-- The total walk of the call is `wb` (no acceptance needed). -/
theorem encodeWalk_wb : Ssz.Reference.encodeWalk (D m a) m (nodeIndex m a) (slotRef m a) = wb m a := by
  unfold Ssz.Reference.encodeWalk
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq]; rfl

/-- The accepted reference encoding is the walk, and the walk with refusals accepts it. -/
theorem enc_walks (he : EntryK m a) :
    Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok (wb m a) ∧
    Ssz.Reference.encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = .ok (wb m a) := by
  obtain ⟨⟨hdv, _⟩, _, _, _, hsv, _⟩ := he.1
  obtain ⟨pb, hpb⟩ := he.2
  have hw := Ssz.Proofs.Reference.EncodeComposes.encodeComposes m a.desc _ _ hdv hsv.1 hsv.2.1
  have hC : Ssz.Reference.encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = .ok pb := by
    have h := hw.1
    have hpb' : Ssz.Reference.encodeValue (Ssz.Layout.descriptorAt m a.desc) m (nodeIndex m a) (slotRef m a) =
        .ok pb := hpb
    rw [hpb'] at h
    exact h
  have hp : pb = wb m a := by rw [← encodeWalk_wb]; exact (hw.2.1 pb hpb).symm
  rw [hp] at hpb hC
  exact ⟨hpb, hC⟩

theorem enc_walk (he : EntryK m a) : Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok (wb m a) :=
  (enc_walks he).1

theorem walkC_eq (he : EntryK m a) :
    Ssz.Reference.encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = .ok (wb m a) := (enc_walks he).2

/-- The step of the walk with refusals accepts the call: the premise of the offset checks. -/
theorem step_acc (he : EntryK m a) :
    ∃ r, Ssz.Reference.encStepC (D m a) m
      (Ssz.Reference.encWalkC (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)))
      (nodeIndex m a) (slotRef m a) ByteArray.empty = .ok r := by
  refine ⟨wb m a, ?_⟩
  have h := walkC_eq he
  unfold Ssz.Reference.encodeWalkC at h
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq] at h
  exact h

theorem len_eq (_he : entry m a) : encodedLength m a = (wb m a).size := by
  unfold encodedLength; rw [encodeWalk_wb]

end

end Ssz.ARM64.ssz_encode_value
