import SszProofs.Reference.DecodeBounds
import SszProofs.Reference.MerkleWalkBounds2

/-!
No-wrap facts of the decode walk under the bounds the decode contracts now ask
(`Contract.Deserialize.entry`, `Contract.DeserializeSize.entry`,
`Contract.DecodeValue.entry`, last conjuncts):

- the encoding is shorter than 2^32 bytes and ends at or below address 2^63;
- every node has `ssz_size` below 2^62 and every `Vector` node `length` below 2^62;
- (`ssz_decode_value` only) `slot.scope` is below 2^32 or is the node's `ssz_size`.

`DescBounds` is the descriptor part. The four wrap places of `DecodeBounds` become:

- W1 (labels 10, 31, 33): `label10_nowrap`, `label31_nowrap`, `label33_nowrap`.
- W2 (labels 45, 62): `offset4_nowrap`.
- W3 (label 60): `table4_nowrap`.
- W4 (label 50): `mul_nowrap`, through the builder fact `node_mem8`
  (`mem_size ≤ 8 × ssz_size` for every fixed-size node, `info_mem8`).

Each theorem gives the sum below 2^64, so the u64 result (`% 2^64`) is the `Nat` the
walk uses, and with `cmp_nowrap` each u64 comparison is the walk's.
-/
namespace Ssz.Proofs.Reference.DecodeBounds2

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleNodes
  Ssz.Proofs.Reference.ChildBuild

/-- The descriptor bounds of the decode contracts. -/
def DescBounds (D : Descriptor) : Prop :=
  (∀ j k, D.node? j = some k → k.sszSize < 2 ^ 62) ∧
    (∀ j k, D.node? j = some k → k.kind = kindVector → k.length < 2 ^ 62)

/-! ## Builder: `mem_size ≤ 8 × ssz_size` for a fixed-size type -/

/-- An alignment the builder gives: 1, 2, 4 or 8. -/
def Al8 (a : Nat) : Prop := a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8

theorem roundUp_le8 (a b S : Nat) (hb : Al8 b) (h : a ≤ 8 * S) : Builder.roundUp a b ≤ 8 * S := by
  unfold Builder.roundUp; rcases hb with rfl | rfl | rfl | rfl <;> omega

theorem al8_max (a b : Nat) (ha : Al8 a) (hb : Al8 b) : Al8 (max a b) := by
  unfold Al8 at *; omega

/-- The container field loop of a fixed-size container keeps `at ≤ 8 × sszAt`. -/
theorem cf_mem8 : ∀ (infos : List Builder.Info) (acc : List (Nat × Nat × Nat) × Nat × Nat × Nat),
    (∀ f ∈ infos, Al8 f.align ∧ f.ssz ≠ 0 ∧ f.mem ≤ 8 * f.ssz) →
    acc.2.1 ≤ 8 * acc.2.2.1 → Al8 acc.2.2.2 →
    (infos.foldl cfStep acc).2.1 ≤ 8 * (infos.foldl cfStep acc).2.2.1 ∧ Al8 (infos.foldl cfStep acc).2.2.2
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | f :: rest, ⟨recs, at_, sz, lg⟩, hf, h1, h2 => by
    obtain ⟨fa, fs, fm⟩ := hf f (by simp)
    simp only [List.foldl_cons]
    apply cf_mem8 rest _ (fun g hg => hf g (by simp [hg]))
    · simp only [cfStep, if_neg fs]
      simp only at h1
      have := roundUp_le8 at_ f.align sz fa h1
      omega
    · simp only [cfStep]; exact al8_max _ _ h2 fa

/-- Builder fact: every alignment is 1, 2, 4 or 8, and a fixed-size type has
`mem ≤ 8 × ssz` (each field starts at the next multiple of its alignment, which
divides 8, so the padding never passes `8 × ssz`). -/
theorem info_mem8 (D : Descriptor) : ∀ g i x, Builder.info D g i = some x →
    Al8 x.align ∧ (x.ssz ≠ 0 → x.mem ≤ 8 * x.ssz) := by
  intro g
  induction g with
  | zero => intro i x h; simp [Builder.info] at h
  | succ g ih =>
    intro i x h
    cases hn : D.node? i with
    | none => rw [Builder.info, hn] at h; cases h
    | some n =>
    rw [info_succ D _ i n hn] at h
    by_cases k1 : n.kind = kindBoolean
    · rw [if_pos k1] at h; cases h; simp [Builder.finish, Al8]
    rw [if_neg k1] at h
    by_cases k2 : n.kind = kindUint
    · rw [if_pos k2] at h
      split at h
      · rename_i hl
        cases h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        simp only [Builder.finish, Al8]
        omega
      · cases h
    rw [if_neg k2] at h
    by_cases k3 : n.kind = kindByteVector
    · rw [if_pos k3] at h; cases h; exact ⟨Or.inl rfl, fun _ => by simp only [Builder.finish]; omega⟩
    rw [if_neg k3] at h
    by_cases k4 : n.kind = kindByteList
    · rw [if_pos k4] at h; cases h; simp [Builder.finish, Al8]
    rw [if_neg k4] at h
    by_cases k5 : n.kind = kindBitVector
    · rw [if_pos k5] at h; cases h; exact ⟨Or.inl rfl, fun _ => by simp only [Builder.finish]; omega⟩
    rw [if_neg k5] at h
    by_cases k6 : n.kind = kindBitList
    · rw [if_pos k6] at h; cases h; simp [Builder.finish, Al8]
    rw [if_neg k6] at h
    by_cases k7 : n.kind = kindVector ∨ n.kind = kindList
    · rw [if_pos k7] at h
      cases hen : D.node? n.element with
      | none => simp [hen, bind] at h
      | some en =>
      cases he : Builder.info D g n.element with
      | none => simp [hen, he, bind] at h
      | some e =>
      simp only [hen, he, bind, Option.bind_some, pure] at h
      obtain ⟨ea, em⟩ := ih _ _ he
      split at h
      · rename_i hv
        cases h
        simp only [Builder.finish]
        refine ⟨ea, fun _ => ?_⟩
        have := em hv.2
        calc n.length * e.mem ≤ n.length * (8 * e.ssz) := Nat.mul_le_mul_left _ this
          _ = 8 * (n.length * e.ssz) := by rw [Nat.mul_left_comm]
      · cases h; simp [Builder.finish, Al8]
    rw [if_neg k7] at h
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at h
      cases hfs : D.fieldsOf n with
      | none => simp [hfs, bind] at h
      | some fs =>
      simp only [hfs, bind, Option.bind_some] at h
      split at h; · cases h
      cases hinf : fs.mapM (fun f => Builder.info D g f.node) with
      | none => simp [hinf] at h
      | some infos =>
      simp only [hinf, Option.bind_some, pure] at h
      have hih : ∀ f ∈ infos, Al8 f.align ∧ (f.ssz ≠ 0 → f.mem ≤ 8 * f.ssz) := by
        intro f hf
        obtain ⟨hl, hget⟩ := MerkleBase.option_mapM_spec _ _ infos hinf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact ih _ _ (hget k (by omega) hk)
      by_cases hvar : infos.any (fun f => f.ssz = 0) = true
      · simp only [hvar, if_true] at h
        generalize Builder.containerFields true infos = cf at h
        obtain ⟨recs, at_, sz, lg⟩ := cf
        simp only at h
        cases h; simp [Builder.finish, Al8]
      · have hall : ∀ f ∈ infos, Al8 f.align ∧ f.ssz ≠ 0 ∧ f.mem ≤ 8 * f.ssz := by
          intro f hf
          have hne : f.ssz ≠ 0 := by
            intro h0; apply hvar; rw [List.any_eq_true]; exact ⟨f, hf, by simp [h0]⟩
          exact ⟨(hih f hf).1, hne, (hih f hf).2 hne⟩
        have hfold := cf_mem8 infos ([], 0, 0, 1) hall (by simp) (by simp [Al8])
        have hvar' : (infos.any fun f => decide (f.ssz = 0)) = false := by simpa using hvar
        rw [hvar'] at h
        simp only [Bool.false_eq_true, if_false] at h
        rw [show Builder.containerFields false infos = infos.foldl cfStep ([], 0, 0, 1) from rfl] at h
        generalize infos.foldl cfStep ([], 0, 0, 1) = cf at h hfold
        obtain ⟨recs, at_, sz, lg⟩ := cf
        simp only at h hfold
        cases h
        simp only [Builder.finish]
        exact ⟨hfold.2, fun _ => roundUp_le8 _ _ _ hfold.2 hfold.1⟩
    · rw [if_neg k9] at h; cases h

/-- Every fixed-size node of a valid descriptor has `mem_size ≤ 8 × ssz_size`. -/
theorem node_mem8 (D : Descriptor) (hN : MerkleSeq.AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c)
    (hs : c.sszSize ≠ 0) : c.memSize ≤ 8 * c.sszSize := by
  obtain ⟨x, hx, h1, h2, _⟩ := MerkleWalkBounds.node_info D hN j c hc
  rw [h1, h2]; exact (info_mem8 D _ _ x hx).2 (by rw [← h1]; exact hs)

/-! ## The wrap places, bounded -/

/-- W1, label 10 (`add x12, x11, x10`): `cursor.pos + ssz_size`. -/
theorem label10_nowrap (pos e sz : Nat) (hpe : pos ≤ e) (he : e ≤ 2 ^ 63) (hs : sz < 2 ^ 62) :
    pos + sz < 2 ^ 64 := by omega

/-- W1, label 31 (`ByteList`, `add x12, x11, x25`): `cursor.pos + scope`, the scope of a
variable-size value below 2^32. The ROUND8 of the scope does not wrap either. -/
theorem label31_nowrap (pos e scope : Nat) (hpe : pos ≤ e) (he : e ≤ 2 ^ 63) (hs : scope < 2 ^ 32) :
    pos + scope < 2 ^ 64 ∧ scope + 7 < 2 ^ 64 := by omega

/-- W1, label 33 (`BitList`): `cursor.pos + scope`, and the bit count
`d + 8 × (scope − 1)` (`add x26, x24, x16, lsl #3`) with `d < 8`. -/
theorem label33_nowrap (pos e scope d : Nat) (hpe : pos ≤ e) (he : e ≤ 2 ^ 63) (hs : scope < 2 ^ 32)
    (hd : d < 8) : pos + scope < 2 ^ 64 ∧ 8 * (scope - 1) < 2 ^ 64 ∧ d + 8 * (scope - 1) + 7 < 2 ^ 64 := by
  omega

/-- W2, labels 45 and 62: `cursor.pos + 4`. -/
theorem offset4_nowrap (pos e : Nat) (hpe : pos ≤ e) (he : e ≤ 2 ^ 63) : pos + 4 < 2 ^ 64 := by omega

/-- W3, label 60: `4 × length` (`lsl x10, x27, #2`) for a `Vector` node, and after the
`SCOPE_TOO_SMALL` check `cursor.pos + 4 × length` (`add x12, x11, x10`). Label 62 and 67:
`cursor.pos + offset` and `cursor.pos + 4 × count` with a u32 offset. -/
theorem table4_nowrap (pos e scope len : Nat) (hpe : pos ≤ e) (he : e ≤ 2 ^ 63) (hl : len < 2 ^ 62)
    (hs : scope < 2 ^ 32) :
    4 * len < 2 ^ 64 ∧ (¬scope < 4 * len → pos + 4 * len < 2 ^ 64) := by omega

theorem table_offset_nowrap (pos e o : Nat) (hpe : pos ≤ e) (he : e ≤ 2 ^ 63) (ho : o < 2 ^ 32) :
    pos + o < 2 ^ 64 ∧ pos + 4 * (o / 4) < 2 ^ 64 := by omega

/-- W4, label 50: `mem_size × count` (`mul x11, x11, x27`) and its ROUND8, with
`count = scope / ssz_size` and `scope < 2^32` (a variable-size value). -/
theorem mul_nowrap (D : Descriptor) (hN : MerkleSeq.AllValid D) (j : Nat) (en : TypeNode)
    (hen : D.node? j = some en) (hs : en.sszSize ≠ 0) (scope : Nat) (hsc : scope < 2 ^ 32) :
    en.memSize * (scope / en.sszSize) + 7 < 2 ^ 64 ∧
      roundUp8 (en.memSize * (scope / en.sszSize)) ≤ 8 * scope + 7 := by
  have h8 := node_mem8 D hN j en hen hs
  have hc : en.sszSize * (scope / en.sszSize) ≤ scope := Nat.mul_div_le scope en.sszSize
  have hm : en.memSize * (scope / en.sszSize) ≤ 8 * scope := by
    calc en.memSize * (scope / en.sszSize) ≤ 8 * en.sszSize * (scope / en.sszSize) :=
          Nat.mul_le_mul_right _ h8
      _ = 8 * (en.sszSize * (scope / en.sszSize)) := by rw [Nat.mul_assoc]
      _ ≤ 8 * scope := Nat.mul_le_mul_left _ hc
  unfold roundUp8
  omega

/-- The u64 comparison of every no-wrap sum above is the walk's `Nat` comparison. -/
theorem cmp_of_nowrap (a n e : Nat) (h : a + n < 2 ^ 64) : (e < (a + n) % 2 ^ 64) ↔ (e < a + n) :=
  DecodeBounds.cmp_nowrap a n e h

end Ssz.Proofs.Reference.DecodeBounds2
