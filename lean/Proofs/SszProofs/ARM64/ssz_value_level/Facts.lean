import SszProofs.ARM64.ssz_value_level.Agree
import SszProofs.ARM64.ssz_value_level.Reader
import SszProofs.Reference.ValueLevelWalk

/-!
Facts of the contract entry of `ssz_value_level` that the machine proof
needs, over natural numbers:

- `part_kind`: a part that reads is of a `ByteList`, `BitList`, `List`,
  `Vector` or container, and a `BitList` part has `count ≤ length`;
- `slot_cases`: the shape of a valid slot by `form` and `ssz_size`.
-/

namespace Ssz.ARM64.ssz_value_level

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 EthLib.Serialization.Ssz

theorem part_kind (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (y : Value) (n : TypeNode)
    (hn : D.node? i = some n) (h : readPart D m r i a cap cnt = some y) :
    (n.kind = kindByteList ∨ n.kind = kindBitList ∨ n.kind = kindList ∨ n.kind = kindVector ∨
      n.kind = kindContainer) ∧ (n.kind = kindBitList → cnt ≤ n.length) := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
  rw [Reader.readPart_succ D m r i a cap cnt n hn] at h
  split at h; · cases h
  by_cases k4 : n.kind = kindByteList
  · exact ⟨Or.inl k4, fun h6 => by rw [k4] at h6; cases h6⟩
  rw [if_neg k4] at h
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at h
    split at h
    · rename_i hc; exact ⟨Or.inr (Or.inl k6), fun _ => hc.1⟩
    · cases h
  rw [if_neg k6] at h
  by_cases k78 : n.kind = kindList ∨ n.kind = kindVector
  · refine ⟨?_, fun h6 => absurd h6 k6⟩
    rcases k78 with k | k
    · exact Or.inr (Or.inr (Or.inl k))
    · exact Or.inr (Or.inr (Or.inr (Or.inl k)))
  rw [if_neg k78] at h
  by_cases k9 : n.kind = kindContainer
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr k9))), fun h6 => absurd h6 k6⟩
  rw [if_neg k9] at h
  cases h

/-- The shape of a valid slot of node `i`. -/
theorem slot_cases (D : Descriptor) (m : Memory) (hN : Reader.AllValid D) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) :
    ∃ n, D.node? i = some n ∧
      (s.form ≠ formPlace → n.sszSize = 0 ∧ s.p + u64At m s.p ≤ 2 ^ 64 ∧
        (n.kind ≠ kindContainer → 24 ≤ u64At m s.p ∧
          ∃ r cap y, readPart D m r i (s.p + partOffset m (s.p + 8)) cap (partCount m (s.p + 8)) = some y)) ∧
      (s.form = formPlace → n.sszSize = 0 → s.p + 16 ≤ 2 ^ 64 ∧
        ∃ r cap y, readPart D m r i (s.b + partOffset m s.p) cap (partCount m s.p) = some y) := by
  obtain ⟨hi, hsome, _, hfits⟩ := hs
  obtain ⟨n, hn⟩ := Reader.node_some D i hi
  refine ⟨n, hn, fun hf => ?_, fun hf hz => ?_⟩
  · unfold slotValue at hsome
    unfold SlotFits at hfits
    rw [hn] at hsome
    dsimp only at hsome
    simp only [Option.getD_some, hn] at hfits
    rw [if_neg hf] at hsome hfits
    split at hsome
    rotate_left; · simp at hsome
    rename_i hv
    split at hsome
    rotate_left; · simp at hsome
    rename_i hvf
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hrp : n.kind ≠ kindContainer → ∃ r cap y,
        readPart D m r i (s.p + partOffset m (s.p + 8)) cap (partCount m (s.p + 8)) = some y := by
      intro hk
      have hr : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
      rw [hr, readVar, hn] at hx
      simp only [Option.bind_some, bind, pure] at hx
      split at hx; · cases hx
      try rw [if_neg hk] at hx
      split at hx
      · exact ⟨_, _, _, hx⟩
      · cases hx
    refine ⟨hv.1, hfits.1, fun hk => ?_⟩
    obtain ⟨r, cap, y, hy⟩ := hrp hk
    obtain ⟨-, hks⟩ := Reader.part_kind D m r i _ cap _ y n hn hy
    have v24 := Reader.var_vf24 hN i n hn hv.1 (by
      rcases hks with k | k | k | k | k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact Or.inr (Or.inr (Or.inr k))
      · exact absurd k hk)
    exact ⟨by omega, r, cap, y, hy⟩
  · unfold slotValue at hsome
    unfold SlotFits at hfits
    rw [hn] at hsome
    dsimp only at hsome
    simp only [Option.getD_some, hn] at hfits
    rw [if_pos hf] at hsome hfits
    rw [if_neg (by omega)] at hsome hfits
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨hfits.1, _, _, _, hx⟩

end Ssz.ARM64.ssz_value_level
