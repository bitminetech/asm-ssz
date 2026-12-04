import SszReference.Reference.ValueLevelWalk
import SszReference.Contract.ssz_value_level

/-! Facts about the reference readers that the proof of `ssz_value_level` uses (copies of
`MerklePart.readPart_succ`, `ChildFields.part_kind`, `ChildShape.var_part`, `ChildBuild.kind_ne_basic`
and `MerkleLevels.nodeIndex_nodeAddr`, so this folder does not import the `Merkle*` chain). -/
namespace Ssz.X86_64.ssz_value_level.Reader
open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem readPart_succ (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (n : TypeNode)
    (hn : D.node? i = some n) :
    readPart D m (r + 1) i a cap cnt =
      if n.sszSize ≠ 0 then none
      else if n.kind = kindByteList then
        (if cnt ≤ n.length ∧ cnt ≤ cap then some (.bytes (bytesAt m a cnt)) else none)
      else if n.kind = kindBitList then
        (if cnt ≤ n.length ∧ (cnt + 7) / 8 ≤ cap ∧ paddingClear (bytesAt m a ((cnt + 7) / 8)) cnt = true then
          some (.bits (bitsOf (bytesAt m a ((cnt + 7) / 8)) cnt)) else none)
      else if n.kind = kindList ∨ n.kind = kindVector then
        (D.node? n.element).bind fun e =>
          if n.kind = kindList ∧ ¬cnt ≤ n.length then none
          else if n.kind = kindVector ∧ cnt ≠ n.length then none
          else if e.sszSize ≠ 0 then
            (if cnt * e.memSize ≤ cap then
              ((List.range cnt).mapM fun k => readFixed D m r n.element (a + k * e.memSize)).map .seq
            else none)
          else (readNestedSeq D m r n.element a cap cnt).map .seq
      else if n.kind = kindContainer then
        (if cnt = 1 then (readNested D m r i a cap).map Prod.fst else none)
      else none := by
  rw [readPart, hn]
  simp only [Option.bind_some, bind, pure]
  split; · rfl
  split; · split <;> rfl
  split; · split <;> rfl
  split
  · cases D.node? n.element with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      split; · rfl
      split; · rfl
      split
      · split
        · cases (List.range cnt).mapM (fun k => readFixed D m r n.element (a + k * e.memSize)) <;> rfl
        · rfl
      · cases readNestedSeq D m r n.element a cap cnt <;> rfl
  split
  · split
    · cases readNested D m r i a cap with
      | none => rfl
      | some x => rfl
    · rfl
  · rfl

/-- A part that reads belongs to a kind that a part can hold. -/
theorem part_kind (D : Descriptor) (m : Memory) (r j a cap cnt : Nat) (x : Value) (c : TypeNode)
    (hc : D.node? j = some c) (h : readPart D m r j a cap cnt = some x) :
    c.sszSize = 0 ∧ (c.kind = kindByteList ∨ c.kind = kindBitList ∨ c.kind = kindVector ∨ c.kind = kindList ∨
      c.kind = kindContainer) := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
  rw [readPart_succ D m r j a cap cnt c hc] at h
  split at h; · cases h
  rename_i hs
  refine ⟨by omega, ?_⟩
  by_cases k4 : c.kind = kindByteList; · exact Or.inl k4
  by_cases k6 : c.kind = kindBitList; · exact Or.inr (Or.inl k6)
  by_cases k7 : c.kind = kindList ∨ c.kind = kindVector
  · rcases k7 with k | k
    · exact Or.inr (Or.inr (Or.inr (Or.inl k)))
    · exact Or.inr (Or.inr (Or.inl k))
  by_cases k9 : c.kind = kindContainer; · exact Or.inr (Or.inr (Or.inr (Or.inr k9)))
  rw [if_neg k4, if_neg k6, if_neg k7, if_neg k9] at h; cases h


theorem var_part (D : Descriptor) (m : Memory) (r i v s : Nat) (x : Value) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind ≠ kindContainer) (h : readVar D m r i v s = some x) :
    ∃ r' a cap cnt y, readPart D m r' i a cap cnt = some y := by
  cases r with
  | zero => simp [readVar] at h
  | succ r =>
  rw [readVar, hn] at h
  simp only [Option.bind_some, bind, pure] at h
  split at h; · cases h
  try (rw [if_neg hk] at h)
  split at h
  · exact ⟨_, _, _, _, _, h⟩
  · cases h


theorem kind_ne_basic {k : Nat} (h : k = kindVector ∨ k = kindList ∨ k = kindContainer) :
    k ≠ kindBoolean ∧ k ≠ kindUint ∧ k ≠ kindByteVector ∧ k ≠ kindByteList ∧ k ≠ kindBitVector ∧
      k ≠ kindBitList := by
  rcases h with h | h | h <;> subst h <;> decide

theorem nodeIndex_nodeAddr (D : Descriptor) (e : Nat) : D.nodeIndex (D.nodeAddr e) = e := by
  unfold Descriptor.nodeIndex Descriptor.nodeAddr nodeStride
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

theorem node_lt {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : i < D.nodesCount := by
  unfold Descriptor.node? at hn
  split at hn
  · assumption
  · cases hn

def AllValid (D : Descriptor) : Prop := ∀ j, j < D.nodesCount → D.NodeValid j

/-- `n + k ≤ 2^64` when `k ≥ 1` bytes from `w`, below 2^64, are apart from `n` bytes
from `x`, below 2^64. -/
theorem apart_bound (x n w k : Nat) (hx : x + n ≤ 2 ^ 64) (hw : w + k ≤ 2 ^ 64) (hk : 0 < k)
    (hap : ∀ q : Address, Within x n q → ¬Within w k q) : n + k ≤ 2 ^ 64 := by
  apply Classical.byContradiction
  intro hc
  let q := if x ≤ w then w else x
  have hq1 : x ≤ q ∧ q < x + n := by
    simp only [q]; split <;> omega
  have hq2 : w ≤ q ∧ q < w + k := by
    simp only [q]; split <;> omega
  have hq3 : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply hap (BitVec.ofNat 64 q)
  · unfold Within; rw [hq3]; exact hq1
  · unfold Within; rw [hq3]; exact hq2

open Ssz.Contract.ValueLevel Ssz.Contract.L0 in
/-- Under the `ssz_value_level` entry the part address `b + offset` of a place slot of a
variable-size type is below 2^64. -/
theorem value_level_partBelow (m : Memory) (a : Args) (he : spec.entry m a) :
    (slotRef m a).form = formPlace → (((D m a).node? (nodeIndex m a)).getD default).sszSize = 0 →
      (slotRef m a).b + partOffset m (slotRef m a).p < 2 ^ 64 := by
  intro hf hs
  have hfits := he.2.2.2.2.1.2.2.2
  unfold SlotFits at hfits
  rw [if_pos hf, if_neg (by omega)] at hfits
  omega

end Ssz.X86_64.ssz_value_level.Reader
