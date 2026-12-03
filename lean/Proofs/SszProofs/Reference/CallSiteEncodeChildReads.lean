import SszProofs.Reference.CallSiteEncodeChildLen
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.FrameBuild

/-!
Call-site lemmas, part 7l: every value byte the encode walk reads lies in the parent's
`slotSpan`, and every address it computes fits below 2^64.

`InSpan D m i s x n`: `[x, x + n)` fits (`x + n ≤ 2^64`) and lies in `slotSpan D m i s`.
For node `i` at slot `s` (valid, encoded), with `n := nodeRec D i`:
- `ref_top`: `s.form ≠ formPlace`, `n.kind ≠ kindContainer`: the `PartRef` at `[s.p + 8, s.p + 24)`;
- `ref_place`: `s.form = formPlace`, `n.sszSize = 0`: the `PartRef` at `[s.p, s.p + 16)`;
- `part_byteList`, `part_bitList`: the bytes of the part at `b + partOffset m r` (`r`, `b`
  the `PartRef` address and base of the step, `PartAt`): `count` bytes, and
  `(count + 7) / 8` bytes;
- `elems_basic_in`: basic elements in place: `[a, a + c × ssz_size)`, ending below 2^64;
- `elems_var_in`: nested element `k`: its bytes `[walkFrom k a, + u64At)` (so its 8-byte size
  header), the step `walkFrom (k + 1) a = walkFrom k a + u64At (walkFrom k a)` without wrap;
- `elems_comp_in`: composite element `k` in place: `[a + k × mem_size, + mem_size)`, ending
  below 2^64;
- `fields_in`: field `k` of a container at `v`: a fixed field's in-place bytes
  `[v + mem_offset, + mem_size)` ending below 2^64, a variable field's 16-byte `PartRef`.
The value-level helpers `elems_kind`, `elem_node`, `field_node` say which node a call reads.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleBase
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerklePart
  Ssz.Contract.L0 EthLib.Serialization.Ssz

/-- `[x, x + n)` fits below 2^64 and lies in the bytes of the value of node `i` in slot `s`. -/
def InSpan (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (x n : Nat) : Prop :=
  x + n ≤ 2 ^ 64 ∧ ∀ q, Within x n q → slotSpan D m i s q

/-- The `PartRef` address `r` and base `b` of a step that reads a part (label 30). -/
def PartAt (s : SlotRef) (n : TypeNode) (r b : Nat) : Prop :=
  (s.form ≠ formPlace ∧ n.kind ≠ kindContainer ∧ r = s.p + 8 ∧ b = s.p) ∨
    (s.form = formPlace ∧ n.sszSize = 0 ∧ r = s.p ∧ b = s.b)

section
variable {D : Descriptor} {m : Memory}

/-! ## The `PartRef` -/

theorem ref_top (hN : AllValid D) {i : Nat} {s : SlotRef} (hsv : SlotValid D m i s) (hf : s.form ≠ formPlace)
    (hk : (nodeRec D i).kind ≠ kindContainer) : InSpan D m i s (s.p + 8) 16 := by
  obtain ⟨hi, hsome, _, hfits⟩ := hsv
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  rw [EncodeComposes.nodeRec_of hn] at hk
  unfold slotValue at hsome
  rw [hn] at hsome
  dsimp only at hsome
  unfold SlotFits at hfits
  simp only [hn, Option.getD_some] at hfits
  rw [if_neg hf] at hsome hfits
  split at hsome
  rotate_left; · simp at hsome
  rename_i hc
  split at hsome
  rotate_left; · simp at hsome
  rename_i hvf
  have h24 := (Frame.var_vf D hN i n hn hc.1).2 hk
  refine ⟨by omega, fun q hq => ?_⟩
  unfold slotSpan
  simp only [hf, if_false]
  unfold Within at hq ⊢; omega

theorem ref_place {i : Nat} {s : SlotRef} (hsv : SlotValid D m i s) (hf : s.form = formPlace)
    (hs : (nodeRec D i).sszSize = 0) : InSpan D m i s s.p 16 := by
  obtain ⟨hi, _, _, hfits⟩ := hsv
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  rw [EncodeComposes.nodeRec_of hn] at hs
  unfold SlotFits at hfits
  simp only [hn, Option.getD_some, hf, if_true, hs, ne_eq, not_true_eq_false, if_false] at hfits
  refine ⟨hfits.1, fun q hq => ?_⟩
  unfold slotSpan
  simp only [hn, Option.getD_some, hf, if_true, hs, ne_eq, not_true_eq_false, if_false]
  exact Or.inl hq

/-! ## Packed bytes -/

theorem packed_in (hN : AllValid D) {i : Nat} {s : SlotRef} (hsv : SlotValid D m i s)
    (hp : (valueLevel D m i s).mode = modePacked) :
    (valueLevel D m i s).a + (valueLevel D m i s).b < 2 ^ 64 ∧
      InSpan D m i s (valueLevel D m i s).a (valueLevel D m i s).b := by
  obtain ⟨_, x, n, hx, h1, h2, h3⟩ := MerkleWalkBounds.packed_cover_lt D hN m i s hsv hp
  exact ⟨by omega, by omega, fun q hq => h3 q (by unfold Within at hq ⊢; omega)⟩

theorem part_level {i r b : Nat} {s : SlotRef} {n : TypeNode} (hn : D.node? i = some n) (hrb : PartAt s n r b) :
    valueLevel D m i s = partLevel D (depthFor n.chunks) i (b + partOffset m r) (partCount m r) := by
  rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · unfold valueLevel; simp [hn, hf, hk]
  · unfold valueLevel; simp [hn, hf, hs]

theorem part_byteList (hN : AllValid D) {i r b : Nat} {s : SlotRef} (hsv : SlotValid D m i s)
    (hrb : PartAt s (nodeRec D i) r b) (hk : (nodeRec D i).kind = kindByteList) :
    InSpan D m i s (b + partOffset m r) (partCount m r) := by
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hsv.1
  rw [EncodeComposes.nodeRec_of hn] at hrb hk
  have hV : valueLevel D m i s = packedLevel (depthFor n.chunks) (b + partOffset m r) (partCount m r) 1 (partCount m r) := by
    rw [part_level hn hrb, partLevel_eq D _ i _ _ n hn, if_neg (by rw [hk]; decide), if_pos hk]
  have := (packed_in hN hsv (by rw [hV]; rfl)).2
  rw [hV] at this
  exact this

theorem part_bitList (hN : AllValid D) {i r b : Nat} {s : SlotRef} (hsv : SlotValid D m i s)
    (hrb : PartAt s (nodeRec D i) r b) (hk : (nodeRec D i).kind = kindBitList) :
    InSpan D m i s (b + partOffset m r) ((partCount m r + 7) / 8) := by
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hsv.1
  rw [EncodeComposes.nodeRec_of hn] at hrb hk
  have hV : valueLevel D m i s =
      packedLevel (depthFor n.chunks) (b + partOffset m r) ((partCount m r + 7) / 8) 1 (partCount m r) := by
    rw [part_level hn hrb, partLevel_eq D _ i _ _ n hn, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
      if_pos hk]
  have := (packed_in hN hsv (by rw [hV]; rfl)).2
  rw [hV] at this
  exact this

/-! ## Which node a call reads -/

/-- The elements a call walks belong to a vector or list node. -/
theorem elems_kind {i : Nat} {s : SlotRef} {e c a : Nat} (hsv : SlotValid D m i s)
    (hb : encBody D m i s = .elems e c a) :
    e = (nodeRec D i).element ∧ ((nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList) := by
  obtain ⟨hi, hsome, _, _⟩ := hsv
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨p, b, form⟩ := s
  unfold slotValue at hx
  rw [hn] at hx
  simp only at hx
  unfold encBody at hb
  rw [hrec] at hb ⊢
  simp only at hb
  have hpk : ∀ {r a' cap cnt}, readPart D m r i a' cap cnt = some x → n.kind ≠ kindContainer →
      n.kind ≠ kindByteList → n.kind ≠ kindBitList → (n.kind = kindVector ∨ n.kind = kindList) := by
    intro r a' cap cnt h k9 k4 k6
    obtain ⟨_, hkind⟩ := ChildFields.part_kind D m _ i _ _ _ x n hn h
    rcases hkind with h | h | h | h | h
    · exact absurd h k4
    · exact absurd h k6
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h k9
  by_cases hf : form = formPlace
  · subst hf
    rw [if_pos rfl] at hx
    rw [if_neg (by decide)] at hb
    by_cases hs : n.sszSize = 0
    · rw [if_neg (by simp [hs])] at hx
      rw [if_pos hs] at hb
      unfold partBody at hb
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9] at hb; cases hb
      rw [if_neg k9] at hb
      by_cases k4 : n.kind = kindByteList
      · rw [if_pos k4] at hb; cases hb
      rw [if_neg k4] at hb
      by_cases k6 : n.kind = kindBitList
      · rw [if_pos k6] at hb; cases hb
      rw [if_neg k6] at hb
      cases hb
      exact ⟨rfl, hpk hx k9 k4 k6⟩
    · rw [if_neg hs] at hb
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9] at hb; cases hb
      rw [if_neg k9] at hb
      by_cases kv : n.kind = kindVector
      · rw [if_pos kv] at hb; cases hb; exact ⟨rfl, Or.inl kv⟩
      · rw [if_neg kv] at hb; cases hb
  · rw [if_neg hf] at hx
    rw [if_pos hf] at hb
    split at hx
    rotate_left; · cases hx
    split at hx
    rotate_left; · cases hx
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at hb; cases hb
    rw [if_neg k9] at hb
    unfold partBody at hb
    rw [if_neg k9] at hb
    by_cases k4 : n.kind = kindByteList
    · rw [if_pos k4] at hb; cases hb
    rw [if_neg k4] at hb
    by_cases k6 : n.kind = kindBitList
    · rw [if_pos k6] at hb; cases hb
    rw [if_neg k6] at hb
    cases hb
    rw [valueFuel_eq, readVar, hn] at hx
    simp only [Option.bind_some, bind, pure] at hx
    rw [if_neg (by omega), if_neg k9] at hx
    split at hx
    rotate_left; · cases hx
    exact ⟨rfl, hpk hx k9 k4 k6⟩

/-- The element node of a valid vector or list node exists. -/
theorem elem_node (hN : AllValid D) {i : Nat} {n : TypeNode} (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) : ∃ en, D.node? n.element = some en := by
  obtain ⟨n', x, hn', hx, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ChildBuild.kind_ne_basic (hk.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos hk] at hx'
  cases hen : D.node? n.element with
  | none => simp [hen, bind] at hx'
  | some en => exact ⟨en, rfl⟩

/-- The node of field `k` of the container a call walks, and its flag. -/
theorem field_node (hN : AllValid D) {i v k : Nat} {s : SlotRef} (hi : i < D.nodesCount)
    (hb : encBody D m i s = .fields v) (hk : k < (fieldRecs D (nodeRec D i)).length) :
    ∃ c, D.node? ((fieldRecs D (nodeRec D i))[k]).node = some c ∧
      fieldVariable ((fieldRecs D (nodeRec D i))[k]) = decide (c.sszSize = 0) := by
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  have hco := (step_fields (child := fun _ _ o => o) hb .empty).2
  rw [hrec] at hco
  obtain ⟨fs, hfs, _, hrecs, _⟩ := EncodeComposes.container_facts D hN i n hn hco
  have heq : fieldRecs D (nodeRec D i) = fs := by rw [hrec]; exact EncodeComposes.fieldRecs_eq D n fs hfs
  have hk' : k < fs.length := by rw [← heq]; exact hk
  rw [List.getElem_of_eq heq hk]
  obtain ⟨c, hcn, _, hvar, _⟩ := hrecs k hk'
  exact ⟨c, hcn, hvar⟩

/-! ## Child slots inside the parent's bytes -/

theorem place_fixed_in {i j p q : Nat} {s : SlotRef} {c : TypeNode} (hc : D.node? j = some c)
    (hcs : c.sszSize ≠ 0) (hcv : SlotValid D m j ⟨p, q, formPlace⟩)
    (hsub : ∀ x, slotSpan D m j ⟨p, q, formPlace⟩ x → slotSpan D m i s x) :
    p + c.memSize < 2 ^ 64 ∧ InSpan D m i s p c.memSize := by
  obtain ⟨_, _, _, hfits⟩ := hcv
  unfold SlotFits at hfits
  simp only [hc, Option.getD_some, if_true, hcs, ne_eq, not_false_eq_true] at hfits
  refine ⟨hfits.2, hfits.1, fun x hx => hsub x ?_⟩
  unfold slotSpan
  simp only [hc, Option.getD_some, if_true, hcs, ne_eq, not_false_eq_true]
  exact hx

theorem place_var_in {i j p q : Nat} {s : SlotRef} {c : TypeNode} (hc : D.node? j = some c)
    (hcs : c.sszSize = 0) (hcv : SlotValid D m j ⟨p, q, formPlace⟩)
    (hsub : ∀ x, slotSpan D m j ⟨p, q, formPlace⟩ x → slotSpan D m i s x) : InSpan D m i s p 16 := by
  obtain ⟨_, _, _, hfits⟩ := hcv
  unfold SlotFits at hfits
  simp only [hc, Option.getD_some, if_true, hcs, ne_eq, not_true_eq_false, if_false] at hfits
  refine ⟨hfits.1, fun x hx => hsub x ?_⟩
  unfold slotSpan
  simp only [hc, Option.getD_some, if_true, hcs, ne_eq, not_true_eq_false, if_false]
  exact Or.inl hx

end

/-! ## Elements and fields -/

section
variable {m : Memory} {d : Nat}

theorem elems_basic_in (hv : DescriptorValid m d) {i : Nat} {s : SlotRef} {e c a : Nat}
    (hsv : SlotValid (descriptorAt m d) m i s) (hb : encBody (descriptorAt m d) m i s = .elems e c a)
    (hs : (nodeRec (descriptorAt m d) e).sszSize ≠ 0) (hk : (nodeRec (descriptorAt m d) e).kind ≤ kindBoolean) :
    a + c * (nodeRec (descriptorAt m d) e).sszSize < 2 ^ 64 ∧
      InSpan (descriptorAt m d) m i s a (c * (nodeRec (descriptorAt m d) e).sszSize) := by
  have hN : AllValid (descriptorAt m d) := hv.2.2.2.2.2.2.2.2.1
  obtain ⟨n, hn⟩ := MerkleLinks.node_some _ i hsv.1
  obtain ⟨he, hkind⟩ := elems_kind hsv hb
  rw [EncodeComposes.nodeRec_of hn] at he hkind
  obtain ⟨en, hen⟩ := elem_node hN hn hkind
  rw [← he] at hen
  rw [EncodeComposes.nodeRec_of hen] at hs hk ⊢
  have hb2 := EncodeComposes.basic_of_le _ hN e en hen hk
  obtain ⟨depth, mix, len, hvl⟩ := body_elems_level hn hb
  have hL : elementsLevel (descriptorAt m d) depth e a c mix len = packedLevel depth a (c * en.sszSize) mix len := by
    unfold elementsLevel; simp only [hen, Option.getD_some]; rw [if_pos ⟨hs, hb2⟩]
  have := packed_in hN hsv (by rw [hvl, hL]; rfl)
  rw [hvl, hL] at this
  exact this

theorem elems_comp_in (hv : DescriptorValid m d) {i : Nat} {s : SlotRef} {bytes : ByteArray} {e c a k : Nat}
    (hsv : SlotValid (descriptorAt m d) m i s) (hp : encodeValue (descriptorAt m d) m i s = .ok bytes)
    (hb : encBody (descriptorAt m d) m i s = .elems e c a) (hs : (nodeRec (descriptorAt m d) e).sszSize ≠ 0)
    (hbk : ¬(nodeRec (descriptorAt m d) e).kind ≤ kindBoolean) (hk : k < c) :
    a + k * (nodeRec (descriptorAt m d) e).memSize + (nodeRec (descriptorAt m d) e).memSize < 2 ^ 64 ∧
      InSpan (descriptorAt m d) m i s (a + k * (nodeRec (descriptorAt m d) e).memSize)
        (nodeRec (descriptorAt m d) e).memSize := by
  obtain ⟨hcv, hsub⟩ := call_slot hv hsv hp
    (EncCall.elemFixed (child := fun _ _ o => o) (out := .empty) hb hs hbk hk)
  obtain ⟨en, hen⟩ := MerkleLinks.node_some _ e hcv.1
  rw [EncodeComposes.nodeRec_of hen] at hs ⊢
  unfold elemSlot at hcv hsub
  rw [EncodeComposes.nodeRec_of hen] at hcv hsub
  exact place_fixed_in hen hs hcv hsub

theorem elems_var_in (hv : DescriptorValid m d) {i : Nat} {s : SlotRef} {bytes : ByteArray} {e c a k : Nat}
    (hsv : SlotValid (descriptorAt m d) m i s) (hp : encodeValue (descriptorAt m d) m i s = .ok bytes)
    (hb : encBody (descriptorAt m d) m i s = .elems e c a) (hs : (nodeRec (descriptorAt m d) e).sszSize = 0)
    (hk : k < c) :
    8 ≤ u64At m (walkFrom m k a) ∧ InSpan (descriptorAt m d) m i s (walkFrom m k a) (u64At m (walkFrom m k a)) ∧
      walkFrom m (k + 1) a = walkFrom m k a + u64At m (walkFrom m k a) ∧
      walkFrom m k a + u64At m (walkFrom m k a) < 2 ^ 64 := by
  have hN : AllValid (descriptorAt m d) := hv.2.2.2.2.2.2.2.2.1
  obtain ⟨hcv, hsub⟩ := call_slot hv hsv hp (EncCall.elemVar (child := fun _ _ o => o) (out := .empty) hb hs hk)
  obtain ⟨he, hsome, _, hfits⟩ := hcv
  obtain ⟨en, hen⟩ := MerkleLinks.node_some _ e he
  rw [EncodeComposes.nodeRec_of hen] at hs
  have hnf : (nestSlot m a k).form ≠ formPlace := by show formNested ≠ formPlace; decide
  unfold slotValue at hsome
  rw [hen] at hsome
  dsimp only at hsome
  rw [if_neg hnf] at hsome
  split at hsome
  rotate_left; · simp at hsome
  split at hsome
  rotate_left; · simp at hsome
  rename_i hvf
  have h8 := (Frame.var_vf _ hN e en hen hs).1
  unfold SlotFits at hfits
  simp only [hen, Option.getD_some] at hfits
  rw [if_neg hnf] at hfits
  have hw : walkFrom m (k + 1) a = walkFrom m k a + u64At m (walkFrom m k a) := by
    rw [MerkleLevels.walkFrom_add m k 1]; rfl
  unfold nestSlot at hvf hfits hsub
  dsimp only at hvf hfits
  refine ⟨by omega, ⟨hfits.1, fun x hx => hsub x ?_⟩, hw, hfits.2⟩
  unfold slotSpan
  simp only [show formNested ≠ formPlace by decide, if_false]
  exact hx

/-- Field `k` of a container at `v`: a fixed field's in-place bytes, a variable field's
`PartRef`, each inside the parent's bytes. -/
theorem fields_in (hv : DescriptorValid m d) {i : Nat} {s : SlotRef} {bytes : ByteArray} {v k : Nat}
    (hsv : SlotValid (descriptorAt m d) m i s) (hp : encodeValue (descriptorAt m d) m i s = .ok bytes)
    (hb : encBody (descriptorAt m d) m i s = .fields v)
    (hk : k < (fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i)).length) :
    (fieldVariable ((fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i))[k]) = false →
      v + ((fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i))[k]).memOffset +
        (nodeRec (descriptorAt m d) ((fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i))[k]).node).memSize
          < 2 ^ 64 ∧
      InSpan (descriptorAt m d) m i s (v + ((fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i))[k]).memOffset)
        (nodeRec (descriptorAt m d) ((fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i))[k]).node).memSize) ∧
    (fieldVariable ((fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i))[k]) = true →
      InSpan (descriptorAt m d) m i s
        (v + ((fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i))[k]).memOffset) 16) := by
  have hN : AllValid (descriptorAt m d) := hv.2.2.2.2.2.2.2.2.1
  obtain ⟨c, hcn, hvar⟩ := field_node hN hsv.1 hb hk
  have hre := EncodeComposes.nodeRec_of hcn
  refine ⟨fun hfv => ?_, fun hfv => ?_⟩
  · obtain ⟨hcv, hsub⟩ := call_slot hv hsv hp
      (EncCall.fieldFixed (child := fun _ _ o => o) (out := .empty) hb hk hfv)
    have hcs : c.sszSize ≠ 0 := by intro h0; rw [hvar] at hfv; simp [h0] at hfv
    unfold fieldSlot at hcv hsub
    rw [hre]
    exact place_fixed_in hcn hcs hcv hsub
  · obtain ⟨hcv, hsub⟩ := call_slot hv hsv hp
      (EncCall.fieldVar (child := fun _ _ o => o) (out := .empty) hb hk hfv)
    have hcs : c.sszSize = 0 := by rw [hvar] at hfv; simpa using hfv
    unfold fieldSlot at hcv hsub
    exact place_var_in hcn hcs hcv hsub

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
