import SszProofs.ARM64.ssz_deserialize.TopSetPV
import SszProofs.Reference.DecodeStoresMain

/-!
`ssz_deserialize`: the contract result from the verdict of DE_TOP's walk, path by
path (reference side only). `res_top` reduces `result` to `deTopWalk`; `top_fix_refuse`,
`top_fix`, `top_var` unfold `deTopWalk` for each kind of root.

`DecErrNZ` is the reference request `ssz_decode_value.ErrNZ` (SelfCall.lean), stated
again here: a refusal code of the walk is not 0.
-/

namespace Ssz.ARM64.ssz_deserialize

open Crypto.Baseline Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference Ssz.Contract.L2

/-- A refusal code of the decode walk is not 0 (the same statement as
`Ssz.ARM64.ssz_decode_value.ErrNZ`). -/
def DecErrNZ : Prop :=
  ∀ (D : Descriptor) (m : Memory) (en F i : Nat) (s : SlotRef) (sc : Nat) (st : DState) (c : Nat),
    decWalk D m en F i s sc st = .error c → c ≠ 0

section
variable {m : Memory} {a : Args}

theorem res_small (he : entry m a) (sm : scratchSize m a.scratch < (rootNode m a.type).scratch) (m' : Memory) :
    spec.result m a Status.BUFFER_TOO_SMALL m' := by
  show result m a _ m'
  unfold result; rw [if_pos (by unfold scratchNeed; exact sm)]

/-- The first pass refuses with `c`. -/
theorem res_err (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {status c : Nat} {m' : Memory}
    (hd : deTopWalk (descriptorAt m a.type) m 0 (startN m a) (byteListCount m a.serialized) = .error c)
    (h : status = c) : spec.result m a status m' := by
  refine Ssz.Proofs.Reference.DecodeWalk.result_of_walk_deserialize Ssz.Proofs.Reference.DecodeStores.topComposes
    m a he status m' ?_
  rw [Ssz.Proofs.Reference.DecodeWalk.deserializeWalk_refuse _ _ _ _ _ _ _ c
    (by rw [rootNode_rec he]; exact big) hd]
  exact h

/-- The first pass accepts with `size`, the type has a size field, and it is too small. -/
theorem res_room (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {status size : Nat} {st0 : DState} {m' : Memory}
    (hd : deTopWalk (descriptorAt m a.type) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st0, size))
    (vr : (rootNode m a.type).sszSize = 0) (lt : u64At m a.value < size)
    (h : status = Status.BUFFER_TOO_SMALL) : spec.result m a status m' := by
  refine Ssz.Proofs.Reference.DecodeWalk.result_of_walk_deserialize Ssz.Proofs.Reference.DecodeStores.topComposes
    m a he status m' ?_
  rw [Ssz.Proofs.Reference.DecodeWalk.deserializeWalk_room _ _ _ _ _ _ _ _ st0
    (by rw [rootNode_rec he]; exact big) hd (by rw [rootNode_rec he]; exact ⟨vr, lt⟩)]
  exact h

abbrev DD (m : Memory) (a : Args) : Descriptor := descriptorAt m a.type

theorem top_fix_refuse (he : entry m a) (fx : (rootNode m a.type).sszSize ≠ 0)
    (k : (rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      byteListCount m a.serialized ≠ (rootNode m a.type).sszSize) :
    deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) =
      .error (if (rootNode m a.type).kind = kindByteVector then Status.COUNT else Status.TRUNCATED) := by
  have rr := rootNode_rec he
  unfold deTopWalk
  simp only []
  rw [rr, if_pos fx, if_pos k]

abbrev WF (m : Memory) (a : Args) (sl : SlotRef) (st : DState) :=
  decWalk (DD m a) m (startN m a + byteListCount m a.serialized) (valueFuel (DD m a)) (DD m a).root sl
    (byteListCount m a.serialized) st

theorem top_fix_err (he : entry m a) (fx : (rootNode m a.type).sszSize ≠ 0)
    (k : ¬((rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      byteListCount m a.serialized ≠ (rootNode m a.type).sszSize)) {c : Nat}
    (h : WF m a ⟨0, 0, formPlace⟩ ⟨startN m a, 0 + (rootNode m a.type).memSize, []⟩ = .error c) :
    deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .error c := by
  have rr := rootNode_rec he
  unfold WF at h
  simp only [deTopWalk, rr, if_pos fx, if_neg k, h]

theorem top_fix_ok (he : entry m a) (fx : (rootNode m a.type).sszSize ≠ 0)
    (k : ¬((rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      byteListCount m a.serialized ≠ (rootNode m a.type).sszSize)) {st : DState}
    (h : WF m a ⟨0, 0, formPlace⟩ ⟨startN m a, 0 + (rootNode m a.type).memSize, []⟩ = .ok st) :
    deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) =
      if st.pos ≠ startN m a + byteListCount m a.serialized then .error Status.TRAILING_BYTES
      else .ok (st, (rootNode m a.type).memSize) := by
  have rr := rootNode_rec he
  unfold WF at h
  simp only [deTopWalk, rr, if_pos fx, if_neg k, h]

theorem top_var_err (he : entry m a) (vr : (rootNode m a.type).sszSize = 0) {c : Nat}
    (h : WF m a ⟨0, 0, formTop⟩ ⟨startN m a, 0, []⟩ = .error c) :
    deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .error c := by
  have rr := rootNode_rec he
  have hv : ¬(rootNode m a.type).sszSize ≠ 0 := fun h => h vr
  unfold WF at h
  simp only [deTopWalk, rr, if_neg hv, h]

theorem top_var_ok (he : entry m a) (vr : (rootNode m a.type).sszSize = 0) {st : DState}
    (h : WF m a ⟨0, 0, formTop⟩ ⟨startN m a, 0, []⟩ = .ok st) :
    deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) =
      if (rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList then .ok (st, st.next - 0)
      else if st.pos ≠ startN m a + byteListCount m a.serialized then .error Status.TRAILING_BYTES
      else .ok (st, st.next - 0) := by
  have rr := rootNode_rec he
  have hv : ¬(rootNode m a.type).sszSize ≠ 0 := fun h => h vr
  unfold WF at h
  simp only [deTopWalk, rr, if_neg hv, h]

end

end Ssz.ARM64.ssz_deserialize
