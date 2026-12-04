import SszReference.Reference.ValueLevelWalk
import SszReference.Contract.ssz_value_level

/-!
Chain free facts of the reference and of a valid descriptor that the proof of
`ssz_value_level` uses (copies of statements that also live in the `Merkle*` proof chain, so
this folder does not import that chain): the u64 bounds, the readers of a part (`readPart_succ`,
`part_kind`, `var_part`, `bitList_count`), the builder fact `var_vf24`, node addresses and the
`apart_bound` of two byte ranges.
-/
namespace Ssz.ARM64.ssz_value_level.Reader
open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem readLE_lt (m : Memory) : ∀ (w p : Nat), readLE m p w < 2 ^ (8 * w)
  | 0, p => by simp [readLE]
  | w + 1, p => by
    show (byteAt m p).toNat + 256 * readLE m (p + 1) w < _
    have ih := readLE_lt m w (p + 1)
    have hb := (byteAt m p).toNat_lt
    have hp : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hp]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := readLE_lt m 8 a

theorem bitLength_le (x : Nat) (h : x < 2 ^ 64) : bitLength x ≤ 64 := by
  unfold bitLength
  split
  · omega
  · have := (Nat.log2_lt (by omega)).mpr h
    omega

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

theorem var_vf24 {D : Descriptor} (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize = 0)
    (hk : n.kind = kindByteList ∨ n.kind = kindBitList ∨ n.kind = kindVector ∨ n.kind = kindList) :
    n.valueFixed = 24 := by
  obtain ⟨n', info, hn', hi, hs', _, _, hvf, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  have hi' : Builder.info D (D.nodesCount + 1) i = some info := hi
  rw [Builder.info, hn] at hi'
  simp only [Option.bind_some, bind, pure] at hi'
  rw [hvf]
  rcases hk with hk | hk | hk | hk
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  all_goals
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (k := n.kind) (by omega)
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos (by omega)] at hi'
    simp only [bind, Option.bind_eq_some_iff] at hi'
    obtain ⟨en, _, x, _, hx⟩ := hi'
    split at hx
    · cases hx
      simp only [Builder.finish] at hs' ⊢
      rw [← hs']
      simp [hs]
    · cases hx; rfl


theorem node_some (D : Descriptor) (i : Nat) (hi : i < D.nodesCount) : ∃ n, D.node? i = some n := by
  refine ⟨nodeAt D.mem (D.nodeAddr i), ?_⟩
  unfold Descriptor.node?
  rw [if_pos hi]

/-- A `BitList` part that reads has at most `length` entries. -/
theorem bitList_count (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (n : TypeNode)
    (x : Value)
    (hn : D.node? i = some n) (hk : n.kind = kindBitList) (h : readPart D m r i a cap cnt = some x) :
    cnt ≤ n.length := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
    rw [readPart_succ D m r i a cap cnt n hn] at h
    by_cases hs : n.sszSize ≠ 0
    · rw [if_pos hs] at h; cases h
    rw [if_neg hs, if_neg (by rw [hk]; decide), if_pos hk] at h
    by_cases hc : cnt ≤ n.length
    · exact hc
    · rw [if_neg (fun c => hc c.1)] at h; cases h

end Ssz.ARM64.ssz_value_level.Reader
