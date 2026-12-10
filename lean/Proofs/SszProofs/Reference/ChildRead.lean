import SszProofs.Reference.ChildBuild
import SszProofs.Reference.MerkleLinks

/-!
Reader facts for the child slot lemma: a nested value and a run of nested values
stay inside their room, a part's entries fit its capacity (`partUsed`), reads lift
to the contract fuel, and the three slot forms are valid from a read.
-/
namespace Ssz.Proofs.Reference.ChildRead

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerklePart

/-- A nested value: its size header is its size, a multiple of 8, at least its fixed
part and within the room. -/
theorem nested_facts (D : Descriptor) (m : Memory) (r e v cap : Nat) (x : Value) (s : Nat)
    (h : readNested D m r e v cap = some (x, s)) :
    ∃ r' n, r = r' + 1 ∧ D.node? e = some n ∧ s = u64At m v ∧ s % 8 = 0 ∧ n.valueFixed ≤ s ∧ s ≤ cap ∧
      readVar D m r' e v s = some x := by
  cases r with
  | zero => simp [readNested] at h
  | succ r =>
  cases hn : D.node? e with
  | none => rw [readNested, hn] at h; cases h
  | some n =>
  rw [readNested, hn] at h
  simp only [Option.bind_some, bind, pure] at h
  split at h
  · rename_i hc
    cases hx : readVar D m r e v (u64At m v) with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, n, rfl, rfl, rfl, hc.1, hc.2.1, hc.2.2, hx⟩
  · cases h

/-- A run of nested values: each value starts at its walk address, inside the room,
and the run ends inside the room. -/
theorem seq_facts (D : Descriptor) (m : Memory) : ∀ (cnt r e a cap : Nat) (vs : List Value),
    readNestedSeq D m r e a cap cnt = some vs →
    a ≤ walkFrom m cnt a ∧ walkFrom m cnt a ≤ a + cap ∧ (a % 8 = 0 → walkFrom m cnt a % 8 = 0) ∧
      ∀ k, k < cnt → ∃ r' x, r' < r ∧
        readNested D m r' e (walkFrom m k a) (a + cap - walkFrom m k a) = some (x, u64At m (walkFrom m k a)) ∧
        a ≤ walkFrom m k a ∧ (a % 8 = 0 → walkFrom m k a % 8 = 0) := by
  intro cnt
  induction cnt with
  | zero =>
    intro r e a cap vs _
    simp only [walkFrom]
    exact ⟨Nat.le_refl _, by omega, id, fun k hk => absurd hk (by omega)⟩
  | succ cnt ih =>
    intro r e a cap vs h
    cases r with
    | zero => simp [readNestedSeq] at h
    | succ r =>
    rw [readNestedSeq_succ] at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, s⟩, hx, rest, hrest, _⟩ := h
    obtain ⟨r', n, hr', hn, hs, hs8, hvf, hcap, hvar⟩ := nested_facts D m r e a cap x s hx
    obtain ⟨i1, i2, i3, i4⟩ := ih (r + 1) e (a + s) (cap - s) rest hrest
    have hw : walkFrom m (cnt + 1) a = walkFrom m cnt (a + s) := by rw [hs]; rfl
    refine ⟨by omega, by omega, fun h8 => by rw [hw]; exact i3 (by omega), ?_⟩
    intro k hk
    cases k with
    | zero =>
      refine ⟨r, x, by omega, ?_, by simp [walkFrom], fun h8 => by simpa [walkFrom] using h8⟩
      simp only [walkFrom, Nat.add_sub_cancel_left]
      rw [← hs]; exact hx
    | succ k =>
      obtain ⟨r'', y, hr'', hy, hle, h8'⟩ := i4 k (by omega)
      have hwk : walkFrom m (k + 1) a = walkFrom m k (a + s) := by rw [hs]; rfl
      refine ⟨r'', y, by omega, ?_, by omega, fun h8 => by rw [hwk]; exact h8' (by omega)⟩
      rw [hwk, show a + cap - walkFrom m k (a + s) = a + s + (cap - s) - walkFrom m k (a + s) by omega]
      exact hy

/-- The entries of a part that reads fit its capacity. -/
theorem part_used (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (x : Value)
    (h : readPart D m r i a cap cnt = some x) : Contract.L0.partUsed D m i a cnt ≤ cap := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
  cases hn : D.node? i with
  | none => rw [readPart, hn] at h; cases h
  | some n =>
  rw [readPart_succ D m r i a cap cnt n hn] at h
  unfold Contract.L0.partUsed
  simp only [hn, Option.getD_some]
  split at h; · cases h
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at h ⊢; split at h; · omega
    · cases h
  rw [if_neg k4] at h ⊢
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at h ⊢; split at h; · omega
    · cases h
  rw [if_neg k6] at h ⊢
  by_cases k7 : n.kind = kindList ∨ n.kind = kindVector
  · have k9 : n.kind ≠ kindContainer := by rcases k7 with k | k <;> rw [k] <;> decide
    rw [if_pos k7] at h
    rw [if_neg k9]
    cases hen : D.node? n.element with
    | none => rw [hen] at h; cases h
    | some en =>
    rw [hen, Option.bind_some] at h
    simp only [Option.getD_some]
    split at h; · cases h
    split at h; · cases h
    split at h
    · rename_i hs
      rw [if_pos hs]
      split at h; · assumption
      · cases h
    · rename_i hs
      rw [if_neg hs]
      cases hq : readNestedSeq D m r n.element a cap cnt with
      | none => rw [hq] at h; cases h
      | some vs =>
        obtain ⟨_, h2, _⟩ := seq_facts D m cnt r n.element a cap vs hq
        omega
  rw [if_neg k7] at h
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9] at h ⊢
    split at h
    · cases hq : readNested D m r i a cap with
      | none => rw [hq] at h; cases h
      | some y =>
        obtain ⟨_, _, _, _, hs, _, _, hcap, _⟩ := nested_facts D m r i a cap y.1 y.2 hq
        rw [← hs]; exact hcap
    · cases h
  · rw [if_neg k9] at h; cases h

/-! ## Lifting reads to the contract fuel -/

theorem fixed_lift (D : Descriptor) (m : Memory) (r R i p : Nat) (x : Value) (hr : r < R)
    (h : readFixed D m r i p = some x) : readFixed D m R i p = some x := by
  have := ReadMono.fixed_mono D m r (R - r - 1) i p x h
  rwa [show r + 1 + (R - r - 1) = R by omega] at this

theorem part_lift (D : Descriptor) (m : Memory) (r R i a cap cap' cnt : Nat) (x : Value) (hr : r < R)
    (hc : cap ≤ cap') (h : readPart D m r i a cap cnt = some x) : readPart D m R i a cap' cnt = some x := by
  have := ReadMono.part_mono D m r (R - r - 1) i a cap cap' cnt x hc h
  rwa [show r + 1 + (R - r - 1) = R by omega] at this

theorem var_lift (D : Descriptor) (m : Memory) (r R i v s : Nat) (x : Value) (hr : r < R)
    (h : readVar D m r i v s = some x) : readVar D m R i v s = some x := by
  have := ReadMono.var_mono D m r (R - r - 1) i v s x h
  rwa [show r + 1 + (R - r - 1) = R by omega] at this

/-! ## Valid slots from a read -/

open Ssz.Contract.L0 in
/-- In-place storage of a fixed-size type. -/
theorem slot_placeFixed (D : Descriptor) (m : Memory) (j p b : Nat) (c : TypeNode) (x : Value)
    (hc : D.node? j = some c) (hs : c.sszSize ≠ 0) (hr : readFixed D m (valueFuel D) j p = some x)
    (hf : p + c.memSize < 2 ^ 64) :
    SlotValid D m j ⟨p, b, formPlace⟩ ∧ ∀ q, slotSpan D m j ⟨p, b, formPlace⟩ q → Within p c.memSize q := by
  refine ⟨⟨node_lt hc, ?_, ?_, ?_⟩, ?_⟩
  · simp [slotValue, hc, hs, hr]
  · simp [SlotAligned, hc, hs]
  · simpa [SlotFits, hc, hs] using (And.intro (Nat.le_of_lt hf) hf : Fits p c.memSize ∧ p + c.memSize < 2 ^ 64)
  · intro q hq; simpa [slotSpan, hc, hs] using hq

open Ssz.Contract.L0 in
/-- A `PartRef` of a variable-size type. -/
theorem slot_placeVar (D : Descriptor) (m : Memory) (j p b : Nat) (c : TypeNode) (x : Value)
    (hc : D.node? j = some c) (hs : c.sszSize = 0)
    (hr : readPart D m (valueFuel D) j (b + partOffset m p) (2 ^ 64 - (b + partOffset m p)) (partCount m p) = some x)
    (hp : p % 8 = 0) (hb : b % 8 = 0) (ho : partOffset m p % 8 = 0) (hf : Fits p 16)
    (hu : b + partOffset m p + partUsed D m j (b + partOffset m p) (partCount m p) < 2 ^ 64) :
    SlotValid D m j ⟨p, b, formPlace⟩ ∧ ∀ q, slotSpan D m j ⟨p, b, formPlace⟩ q →
      Within p 16 q ∨ Within (b + partOffset m p) (partUsed D m j (b + partOffset m p) (partCount m p)) q := by
  refine ⟨⟨node_lt hc, ?_, ?_, ?_⟩, ?_⟩
  · have hv : slotValue D m j ⟨p, b, formPlace⟩ = some x := by
      unfold slotValue
      simp only [hc, if_true]
      rw [if_neg (by omega)]
      exact hr
    rw [hv]; rfl
  · simp [SlotAligned, hc, hs, hp, hb, ho]
  · simp only [SlotFits, hc, Option.getD_some, hs, if_true, ne_eq, not_true_eq_false, if_false]
    exact ⟨hf, Nat.le_of_lt hu, hu⟩
  · intro q hq
    simpa [slotSpan, hc, hs] using hq

open Ssz.Contract.L0 in
/-- A nested value of a variable-size type. -/
theorem slot_nested (D : Descriptor) (m : Memory) (j p : Nat) (c : TypeNode) (x : Value)
    (hc : D.node? j = some c) (hs : c.sszSize = 0) (hvf : c.valueFixed ≤ u64At m p)
    (hr : readVar D m (valueFuel D) j p (u64At m p) = some x) (hp : p % 8 = 0) (hf : p + u64At m p < 2 ^ 64) :
    SlotValid D m j ⟨p, p, formNested⟩ ∧ ∀ q, slotSpan D m j ⟨p, p, formNested⟩ q → Within p (u64At m p) q := by
  have hne : formNested ≠ formPlace := by decide
  refine ⟨⟨node_lt hc, ?_, ?_, ?_⟩, ?_⟩
  · simp [slotValue, hc, hs, hr, hvf, hne]
  · simp [SlotAligned, hc, hs, hp, hne]
  · simpa [SlotFits, hc, hne] using (And.intro (Nat.le_of_lt hf) hf : Fits p (u64At m p) ∧ p + u64At m p < 2 ^ 64)
  · intro q hq; simpa [slotSpan, hc, hne] using hq

end Ssz.Proofs.Reference.ChildRead
