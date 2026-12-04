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
  pc : u.pc = e.base + BitVec.ofNat 64 4560
  good : Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a) evs
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (wb m a).size)
  out : writes m a = true → HoldsBytes (fun p => u.mem.read8 p) (out m a) (wb m a)
  len : evs.length + 16 ≤ stepBound m a

section
variable {e : Env} {m : Bytes} {a : Args}

theorem lv_pos (he : EntryK m a) : 1 ≤ encMeasure m a := by
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := he.1.1.1.2.2.2.2.2.2.2.2.1
  obtain ⟨i, hi, hn⟩ := he.1.2.1
  have : nodeIndex m a = i := by
    show (D m a).nodeIndex a.node = i
    rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  obtain ⟨_, x, _, hx, _⟩ := hN i hi
  unfold encMeasure Ssz.Proofs.Reference.CallSite.Measure.levelsOf
  show 1 ≤ ((Ssz.Layout.Builder.info (D m a) (D m a).fuel (nodeIndex m a)).map (·.levels)).getD 0
  rw [this, hx]
  exact Ssz.Proofs.Reference.CallSite.Bounds.info_levels_pos _ _ _ _ hx

theorem stack144 (he : EntryK m a) : 144 ≤ levelStack m a := by
  have := lv_pos he
  unfold levelStack encStack; omega

/-- The reference encoding is the walk. -/
theorem enc_walk (he : EntryK m a) : Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok (wb m a) := by
  obtain ⟨hx, _, _, _, _, _, _, _, _, _, _, _⟩ := he.1
  obtain ⟨pb, hpb⟩ := he.2
  have hw := Ssz.Proofs.Reference.EncodeComposes.encodeComposes m a.desc _ _ pb hx.1 hpb
  have e1 : Ssz.Reference.encodeWalk (D m a) m (nodeIndex m a) (slotRef m a) = wb m a := by
    unfold Ssz.Reference.encodeWalk
    rw [Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq]; rfl
  rw [← e1]; unfold D at *; rw [hw]; exact hpb

theorem len_eq (he : EntryK m a) : encodedLength m a = (wb m a).size := by
  unfold encodedLength; rw [enc_walk he]

end

end Ssz.ARM64.ssz_encode_value
