import SszProofs.X86_64.ssz_deserialize_size.Entry
import SszProofs.X86_64.ssz_deserialize_size.Top
import SszProofs.Reference.DecodeStoresMain

/-! The reference side of each path: `deserializeSizeWalk` (the walk form of the contract's
`result`, `DecodeStores.deserializeSize_link'`) on the path's facts. -/

set_option maxHeartbeats 1600000

namespace Ssz.X86_64.DeSer

open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.X86_64.Machine (Bytes)

/-- The walk the contract's result is about. -/
abbrev dsw (m : Bytes) (a : Args) : Except Nat Nat :=
  deserializeSizeWalk (descriptorAt m a.type) m (startOf m a) (countOf m a) (scratchSize m a.scratch)

/-- The fixed-size root's walk (value start 0). -/
abbrev fixWalk (m : Bytes) (a : Args) : Except Nat DState :=
  decWalk (descriptorAt m a.type) m (startOf m a + countOf m a) (valueFuel (descriptorAt m a.type))
    (descriptorAt m a.type).root ⟨0, 0, formPlace⟩ (countOf m a)
    ⟨startOf m a, 0 + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize, []⟩

/-- The variable-size root's walk (value start 0). -/
abbrev varWalk (m : Bytes) (a : Args) : Except Nat DState :=
  decWalk (descriptorAt m a.type) m (startOf m a + countOf m a) (valueFuel (descriptorAt m a.type))
    (descriptorAt m a.type).root ⟨0, 0, formTop⟩ (countOf m a) ⟨startOf m a, 0, []⟩

/-- The contract's result through the walk. -/
theorem res_iff {m : Bytes} {a : Args} (ent : Ssz.Contract.DeserializeSize.entry m a) (status : Nat) (m' : Bytes) :
    spec.result m a status m' ↔ match dsw m a with
      | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n
      | .error c => status = c :=
  by
    have h := Ssz.Proofs.Reference.DecodeStores.deserializeSize_link' m a ent status m'
    simp only [dsw, startOf, countOf] at *
    exact h

section
variable {m : Bytes} {a : Args}

theorem dsw_small (h : scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch) :
    dsw m a = .error Status.BUFFER_TOO_SMALL := by
  unfold dsw deserializeSizeWalk; rw [if_pos h]

variable (hs : ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch)
include hs

theorem dsw_ref (h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0)
    (hg : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
      countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize) :
    dsw m a = .error (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind = kindByteVector
      then Status.COUNT else Status.TRUNCATED) := by
  unfold dsw deserializeSizeWalk; rw [if_neg hs]
  unfold deTopWalk; simp only []; rw [if_pos h0, if_pos hg]; rfl

theorem dsw_fix_err (h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0)
    (hg : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
      countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize))
    {c : Nat} (hW : fixWalk m a = .error c) : dsw m a = .error c := by
  unfold dsw deserializeSizeWalk; rw [if_neg hs]
  unfold deTopWalk; simp only []; rw [if_pos h0, if_neg hg]
  unfold fixWalk at hW; rw [hW]; rfl

theorem dsw_fix_ok (h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0)
    (hg : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
      countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize))
    {st : DState} (hW : fixWalk m a = .ok st) :
    dsw m a = if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES
      else .ok (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := by
  unfold dsw deserializeSizeWalk; rw [if_neg hs]
  unfold deTopWalk; simp only []; rw [if_pos h0, if_neg hg]
  unfold fixWalk at hW; rw [hW]
  by_cases hp : st.pos ≠ startOf m a + countOf m a
  · simp only [if_pos hp]; rfl
  · simp only [if_neg hp]; rfl

theorem dsw_var_err (h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0)
    {c : Nat} (hW : varWalk m a = .error c) : dsw m a = .error c := by
  unfold dsw deserializeSizeWalk; rw [if_neg hs]
  unfold deTopWalk; simp only []; rw [if_neg (by simpa using h0)]
  unfold varWalk at hW; rw [hW]; rfl

theorem dsw_var_ok (h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0)
    {st : DState} (hW : varWalk m a = .ok st) :
    dsw m a = if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind = kindByteList ∨
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind = kindBitList then .ok (st.next - 0)
      else if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES else .ok (st.next - 0) := by
  unfold dsw deserializeSizeWalk; rw [if_neg hs]
  unfold deTopWalk; simp only []; rw [if_neg (by simpa using h0)]
  unfold varWalk at hW; rw [hW]
  by_cases hk : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind = kindByteList ∨
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind = kindBitList
  · simp only [if_pos hk]; rfl
  · simp only [if_neg hk]
    by_cases hp : st.pos ≠ startOf m a + countOf m a
    · simp only [if_pos hp]; rfl
    · simp only [if_neg hp]; rfl

end

end Ssz.X86_64.DeSer
