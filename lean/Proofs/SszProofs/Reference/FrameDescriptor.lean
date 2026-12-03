import SszReference.Contract.L0

/-!
Frame lemmas of the reference layer, part 1: memory agreement, the descriptor and the `Ctx`.

A `Descriptor` holds the memory it was read from, so `descriptorAt m' d` and
`descriptorAt m d` differ as terms even when `m'` and `m` agree on every byte of the
descriptor. Every reference function reads a descriptor only through its numbers and
`Descriptor.node?` and `Descriptor.field?`. `DescSame D D'` says that these agree; the
lemmas named `*_same` rewrite a function of `D'` to the same function of `D`.

- `AgreeOn S m m'`: `m'` agrees with `m` on every byte of `S`.
- `descSame_of_agree`: agreement on the bytes of a valid descriptor gives `DescSame`.
- `descriptorValid_frame`, `ctxFor_frame`: validity of the descriptor and the `Ctx`
  survives a change outside the bytes they read.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference

/-! ## Agreement of two memories -/

/-- `m'` agrees with `m` on every byte of `S`. -/
def AgreeOn (S : Address → Prop) (m m' : Memory) : Prop := ∀ p, S p → m' p = m p

theorem AgreeOn.mono {S T : Address → Prop} {m m' : Memory} (h : AgreeOn S m m') (hT : ∀ p, T p → S p) :
    AgreeOn T m m' := fun p hp => h p (hT p hp)

theorem AgreeOn.symm {S : Address → Prop} {m m' : Memory} (h : AgreeOn S m m') : AgreeOn S m' m :=
  fun p hp => (h p hp).symm

theorem AgreeOn.refl (S : Address → Prop) (m : Memory) : AgreeOn S m m := fun _ _ => rfl

theorem AgreeOn.trans {S : Address → Prop} {m m' m'' : Memory} (h : AgreeOn S m m') (h' : AgreeOn S m' m'') :
    AgreeOn S m m'' := fun p hp => (h' p hp).trans (h p hp)

theorem within_addr (a n i : Nat) (hi : i < n) (hf : a + n ≤ 2 ^ 64) : Within a n (addr (a + i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Agreement on a range below 2^64 gives agreement byte by byte. -/
theorem sameBytes_of_agree {m m' : Memory} {a n : Nat} (h : AgreeOn (Within a n) m m') (hf : a + n ≤ 2 ^ 64) :
    SameBytes m m' a n := fun i hi => h _ (within_addr a n i hi hf)

theorem sb_sub {m m' : Memory} {a n b k : Nat} (h : SameBytes m m' a n) (hb : a ≤ b)
    (hk : b + k ≤ a + n) : SameBytes m m' b k := by
  intro i hi
  have := h (b + i - a) (by omega)
  rwa [show a + (b + i - a) = b + i by omega] at this

theorem sb_symm {m m' : Memory} {a n : Nat} (h : SameBytes m m' a n) : SameBytes m' m a n :=
  fun i hi => (h i hi).symm

theorem byteAt_same {m m' : Memory} {a n : Nat} (h : SameBytes m m' a n) (i : Nat) (hi : i < n) :
    byteAt m' (a + i) = byteAt m (a + i) := by
  unfold byteAt; rw [h i hi]

theorem readLE_same {m m' : Memory} : ∀ (w a : Nat), SameBytes m m' a w → readLE m' a w = readLE m a w
  | 0, _, _ => rfl
  | w + 1, a, h => by
    simp only [readLE]
    have h0 := byteAt_same h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, readLE_same w (a + 1) (sb_sub h (by omega) (by omega))]

theorem u64At_same {m m' : Memory} {a : Nat} (h : SameBytes m m' a 8) : u64At m' a = u64At m a :=
  readLE_same 8 a h

/-- A u64 at offset `o` of a range that agrees. -/
theorem u64_in {m m' : Memory} {a n : Nat} (h : SameBytes m m' a n) (o : Nat) (ho : o + 8 ≤ n) :
    u64At m' (a + o) = u64At m (a + o) := u64At_same (sb_sub h (by omega) (by omega))

theorem bytesAt_same {m m' : Memory} {a n : Nat} (h : SameBytes m m' a n) : bytesAt m' a n = bytesAt m a n := by
  have : (List.range n).map (fun i => byteAt m' (a + i)) = (List.range n).map (fun i => byteAt m (a + i)) :=
    List.map_congr_left (fun i hi => byteAt_same h i (List.mem_range.mp hi))
  simp only [bytesAt, this]

/-! ## Two descriptors with the same view -/

/-- `D'` gives every number and every record that `D` gives. -/
structure DescSame (D D' : Descriptor) : Prop where
  base : D'.base = D.base
  size : D'.size = D.size
  nodesOffset : D'.nodesOffset = D.nodesOffset
  nodesCount : D'.nodesCount = D.nodesCount
  fieldsOffset : D'.fieldsOffset = D.fieldsOffset
  fieldsCount : D'.fieldsCount = D.fieldsCount
  root : D'.root = D.root
  node : ∀ i, D'.node? i = D.node? i
  field : ∀ k, D'.field? k = D.field? k

theorem DescSame.refl (D : Descriptor) : DescSame D D :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem DescSame.symm {D D' : Descriptor} (h : DescSame D D') : DescSame D' D :=
  ⟨h.base.symm, h.size.symm, h.nodesOffset.symm, h.nodesCount.symm, h.fieldsOffset.symm, h.fieldsCount.symm,
    h.root.symm, fun i => (h.node i).symm, fun k => (h.field k).symm⟩

theorem DescSame.trans {D D' D'' : Descriptor} (h : DescSame D D') (h' : DescSame D' D'') : DescSame D D'' :=
  ⟨h'.base.trans h.base, h'.size.trans h.size, h'.nodesOffset.trans h.nodesOffset,
    h'.nodesCount.trans h.nodesCount, h'.fieldsOffset.trans h.fieldsOffset, h'.fieldsCount.trans h.fieldsCount,
    h'.root.trans h.root, fun i => (h'.node i).trans (h.node i), fun k => (h'.field k).trans (h.field k)⟩

theorem nodeAt_same {m m' : Memory} {a : Nat} (h : SameBytes m m' a 72) : nodeAt m' a = nodeAt m a := by
  have h0 : u64At m' a = u64At m a := u64At_same (sb_sub h (Nat.le_refl a) (by omega))
  simp only [nodeAt, h0, u64_in h 8 (by omega), u64_in h 16 (by omega), u64_in h 24 (by omega),
    u64_in h 32 (by omega), u64_in h 40 (by omega), u64_in h 48 (by omega), u64_in h 56 (by omega),
    u64_in h 64 (by omega)]

theorem fieldAt_same {m m' : Memory} {a : Nat} (h : SameBytes m m' a 32) : fieldAt m' a = fieldAt m a := by
  have h0 : u64At m' a = u64At m a := u64At_same (sb_sub h (Nat.le_refl a) (by omega))
  simp only [fieldAt, h0, u64_in h 8 (by omega), u64_in h 16 (by omega), u64_in h 24 (by omega)]

/-- Two views with the same numbers and the same bytes on every record give the same records. -/
theorem descSame_of_records (D D' : Descriptor) (hb : D'.base = D.base) (hs : D'.size = D.size)
    (hno : D'.nodesOffset = D.nodesOffset) (hnc : D'.nodesCount = D.nodesCount)
    (hfo : D'.fieldsOffset = D.fieldsOffset) (hfc : D'.fieldsCount = D.fieldsCount) (hr : D'.root = D.root)
    (hN : ∀ i, i < D.nodesCount → SameBytes D.mem D'.mem (D.nodeAddr i) 72)
    (hF : ∀ k, k < D.fieldsCount → SameBytes D.mem D'.mem (D.fieldAddr k) 32) : DescSame D D' := by
  have ha : ∀ i, D'.nodeAddr i = D.nodeAddr i := by
    intro i; unfold Descriptor.nodeAddr; rw [hb, hno]
  have hf : ∀ k, D'.fieldAddr k = D.fieldAddr k := by
    intro k; unfold Descriptor.fieldAddr; rw [hb, hfo]
  refine ⟨hb, hs, hno, hnc, hfo, hfc, hr, ?_, ?_⟩
  · intro i
    unfold Descriptor.node?
    rw [hnc, ha]
    by_cases hi : i < D.nodesCount
    · rw [if_pos hi, if_pos hi, nodeAt_same (hN i hi)]
    · rw [if_neg hi, if_neg hi]
  · intro k
    unfold Descriptor.field?
    rw [hfc, hf]
    by_cases hk : k < D.fieldsCount
    · rw [if_pos hk, if_pos hk, fieldAt_same (hF k hk)]
    · rw [if_neg hk, if_neg hk]

/-- Agreement on the bytes of a valid descriptor: the descriptor read from `m'` has the
same view as the one read from `m`. -/
theorem descSame_of_agree {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') : DescSame (descriptorAt m d) (descriptorAt m' d) := by
  obtain ⟨_, hfit, hno, _, hnf, _, hff, _⟩ := hv
  have hs : SameBytes m m' d (descriptorAt m d).size := sameBytes_of_agree ha hfit
  have e0 : u64At m' d = u64At m d := u64At_same (sb_sub hs (Nat.le_refl d) (by
    unfold descFixed nodeStride fieldStride at *; omega))
  have hh : SameBytes m m' d 48 := sb_sub hs (Nat.le_refl d) (by
    unfold descFixed nodeStride fieldStride at *; omega)
  have e8 := u64_in hh 8 (by omega)
  have e16 := u64_in hh 16 (by omega)
  have e24 := u64_in hh 24 (by omega)
  have e32 := u64_in hh 32 (by omega)
  have e40 := u64_in hh 40 (by omega)
  have bB : (descriptorAt m' d).base = (descriptorAt m d).base := rfl
  have bS : (descriptorAt m' d).size = (descriptorAt m d).size := e0
  have bNO : (descriptorAt m' d).nodesOffset = (descriptorAt m d).nodesOffset := e8
  have bNC : (descriptorAt m' d).nodesCount = (descriptorAt m d).nodesCount := e16
  have bFO : (descriptorAt m' d).fieldsOffset = (descriptorAt m d).fieldsOffset := e24
  have bFC : (descriptorAt m' d).fieldsCount = (descriptorAt m d).fieldsCount := e32
  have bR : (descriptorAt m' d).root = (descriptorAt m d).root := e40
  have mm : (descriptorAt m d).mem = m := rfl
  have mm' : (descriptorAt m' d).mem = m' := rfl
  have hbase : (descriptorAt m d).base = d := rfl
  clear e0 e8 e16 e24 e32 e40 hh
  generalize descriptorAt m d = D at *
  generalize descriptorAt m' d = D' at *
  subst mm mm' hbase
  unfold descFixed nodeStride fieldStride at *
  refine descSame_of_records D D' bB bS bNO bNC bFO bFC bR ?_ ?_
  · intro i hi
    have hle : 72 * i + 72 ≤ 72 * D.nodesCount := by
      have := Nat.mul_le_mul_left 72 (show i + 1 ≤ D.nodesCount by omega); omega
    apply sb_sub hs <;> unfold Descriptor.nodeAddr nodeStride <;> omega
  · intro k hk
    have hle : 32 * k + 32 ≤ 32 * D.fieldsCount := by
      have := Nat.mul_le_mul_left 32 (show k + 1 ≤ D.fieldsCount by omega); omega
    apply sb_sub hs <;> unfold Descriptor.fieldAddr fieldStride <;> omega

/-! ## Functions of the descriptor view -/

section Same

variable {D D' : Descriptor} (h : DescSame D D')
include h

theorem nodeAddr_same (i : Nat) : D'.nodeAddr i = D.nodeAddr i := by
  unfold Descriptor.nodeAddr; rw [h.base, h.nodesOffset]

theorem fieldAddr_same (k : Nat) : D'.fieldAddr k = D.fieldAddr k := by
  unfold Descriptor.fieldAddr; rw [h.base, h.fieldsOffset]

theorem nodeAddr_fun_same : D'.nodeAddr = D.nodeAddr := funext (nodeAddr_same h)

theorem node_fun_same : D'.node? = D.node? := funext h.node

theorem field_fun_same : D'.field? = D.field? := funext h.field

theorem fieldsOf_same (n : TypeNode) : D'.fieldsOf n = D.fieldsOf n := by
  unfold Descriptor.fieldsOf; simp only [h.field]

theorem fieldsOf_fun_same : D'.fieldsOf = D.fieldsOf := funext (fieldsOf_same h)

theorem desc_same : ∀ g i, D'.desc g i = D.desc g i
  | 0, _ => rfl
  | g + 1, i => by
    simp only [Descriptor.desc, h.node, fieldsOf_same h, desc_same g]

theorem fuel_same : D'.fuel = D.fuel := by unfold Descriptor.fuel; rw [h.nodesCount]

theorem descOf_same (i : Nat) : D'.descOf i = D.descOf i := by
  unfold Descriptor.descOf; rw [fuel_same h, desc_same h]

theorem rootDesc_same : D'.rootDesc = D.rootDesc := by
  unfold Descriptor.rootDesc; rw [h.root, descOf_same h]

theorem info_same : ∀ g i, Builder.info D' g i = Builder.info D g i
  | 0, _ => rfl
  | g + 1, i => by
    simp only [Builder.info, h.node, fieldsOf_same h, info_same g]

theorem nodeValid_same (i : Nat) : D'.NodeValid i ↔ D.NodeValid i := by
  simp only [Descriptor.NodeValid, h.node, info_same h, fuel_same h, h.nodesCount, h.fieldsCount,
    fieldsOf_same h]

theorem noEmptyVector_same : D'.NoEmptyVector ↔ D.NoEmptyVector := by
  simp only [Descriptor.NoEmptyVector, h.node, h.nodesCount]

theorem bitLengthFits_same : D'.BitLengthFits ↔ D.BitLengthFits := by
  simp only [Descriptor.BitLengthFits, h.node]

theorem nodeIndex_same (a : Nat) : D'.nodeIndex a = D.nodeIndex a := by
  unfold Descriptor.nodeIndex; rw [h.base, h.nodesOffset]

theorem nodeIndex_fun_same : D'.nodeIndex = D.nodeIndex := funext (nodeIndex_same h)

theorem isNodeAddr_same (a : Nat) : D'.IsNodeAddr a ↔ D.IsNodeAddr a := by
  simp only [Descriptor.IsNodeAddr, h.nodesCount, nodeAddr_same h]

theorem valueFuel_same : valueFuel D' = valueFuel D := by unfold valueFuel; rw [h.nodesCount]

end Same

/-! ## The descriptor's validity and the `Ctx` -/

/-- The body of `DescriptorValid`, over a descriptor view. -/
def ValidView (d : Nat) (D : Descriptor) : Prop :=
  d % 8 = 0 ∧ Fits d D.size ∧
  descFixed ≤ D.nodesOffset ∧ D.nodesOffset % 8 = 0 ∧
  D.nodesOffset + nodeStride * D.nodesCount ≤ D.fieldsOffset ∧ D.fieldsOffset % 8 = 0 ∧
  D.fieldsOffset + fieldStride * D.fieldsCount ≤ D.size ∧
  D.root < D.nodesCount ∧
  (∀ i, i < D.nodesCount → D.NodeValid i) ∧
  (∃ info, Builder.info D D.fuel D.root = some info ∧ info.levels ≤ Builder.maxLevels) ∧
  (∃ desc, D.rootDesc = some desc ∧ desc.wellFormed = .ok ()) ∧
  D.NoEmptyVector ∧ D.BitLengthFits

theorem descriptorValid_iff (m : Memory) (d : Nat) : DescriptorValid m d ↔ ValidView d (descriptorAt m d) :=
  Iff.rfl

theorem validView_same {D D' : Descriptor} (h : DescSame D D') (d : Nat) : ValidView d D' ↔ ValidView d D := by
  simp only [ValidView, h.size, h.nodesOffset, h.nodesCount, h.fieldsOffset, h.fieldsCount, h.root,
    nodeValid_same h, info_same h, fuel_same h, rootDesc_same h, noEmptyVector_same h, bitLengthFits_same h]

/-- A valid descriptor stays valid when only bytes outside it change. -/
theorem descriptorValid_frame {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') : DescriptorValid m' d :=
  (descriptorValid_iff m' d).mpr ((validView_same (descSame_of_agree hv ha) d).mpr hv)

theorem descriptorBytes_frame {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') : descriptorBytes m' d = descriptorBytes m d := by
  unfold descriptorBytes; rw [(descSame_of_agree hv ha).size]

theorem rootNode_frame {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') : rootNode m' d = rootNode m d := by
  have h := descSame_of_agree hv ha
  unfold rootNode; rw [h.root, h.node]

/-- The `Ctx` fields at `c` agree when its 64 bytes agree. -/
theorem ctx_fields_frame {m m' : Memory} {c : Nat} (hs : SameBytes m m' c 64) :
    ctxNodes m' c = ctxNodes m c ∧ ctxFields m' c = ctxFields m c ∧ ctxWrite m' c = ctxWrite m c ∧
      ctxEnd m' c = ctxEnd m c ∧ ctxSha m' c = ctxSha m c ∧ ctxZero m' c = ctxZero m c :=
  ⟨u64At_same (sb_sub hs (Nat.le_refl c) (by omega)), u64_in hs 8 (by omega), u64_in hs 16 (by omega),
    u64_in hs 24 (by omega), u64_in hs 32 (by omega), u64_in hs 40 (by omega)⟩

theorem shaList_frame {m m' : Memory} {a : Nat} (hs : ShaList m a) (ha : AgreeOn (Within a 88) m m') :
    ShaList m' a := by
  obtain ⟨h8, hf, h0, h1, h2⟩ := hs
  have hb := sameBytes_of_agree ha hf
  refine ⟨h8, hf, ?_, ?_, ?_⟩
  · rw [u64At_same (sb_sub hb (Nat.le_refl a) (by omega))]; exact h0
  · rw [u64_in hb 8 (by omega)]; exact h1
  · rw [u64_in hb 16 (by omega)]; exact h2

theorem zeroTable_frame {m m' : Memory} {a : Nat} (hz : ZeroTable m a) (ha : AgreeOn (Within a (65 * 32)) m m') :
    ZeroTable m' a := by
  obtain ⟨hf, hz⟩ := hz
  have hb := sameBytes_of_agree ha hf
  refine ⟨hf, fun e he => ?_⟩
  rw [bytesAt_same (sb_sub hb (by omega) (by omega))]
  exact hz e he

/-- A `Ctx` filled from a valid descriptor stays one when only bytes outside the shared
reads change: the descriptor, the 64 `Ctx` bytes, the `sha` ByteList and the zero roots. -/
theorem ctxFor_frame {m m' : Memory} {c d : Nat} (hv : DescriptorValid m d) (hc : CtxFor m c d)
    (ha : AgreeOn (Contract.L0.sharedReads m c d) m m') : CtxFor m' c d := by
  have hD := descSame_of_agree hv (ha.mono fun p hp => Or.inl hp)
  obtain ⟨h8, hf, hn, hfl, hsha, hz, hw⟩ := hc
  have hs : SameBytes m m' c 64 := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hf
  obtain ⟨e1, e2, e3, _, e5, e6⟩ := ctx_fields_frame hs
  refine ⟨h8, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, hD.nodesOffset]; exact hn
  · rw [e2, hD.fieldsOffset]; exact hfl
  · rw [e5]; exact shaList_frame hsha (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp)))
  · rw [e6]; exact zeroTable_frame hz (ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp)))
  · rw [e3]; exact hw

/-- The shared reads are the same bytes in `m'`. -/
theorem sharedReads_frame {m m' : Memory} {c d : Nat} (hv : DescriptorValid m d) (hc : CtxFor m c d)
    (ha : AgreeOn (Contract.L0.sharedReads m c d) m m') :
    Contract.L0.sharedReads m' c d = Contract.L0.sharedReads m c d := by
  have hb := descriptorBytes_frame hv (ha.mono fun p hp => Or.inl hp)
  have hs : SameBytes m m' c 64 := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hc.2.1
  obtain ⟨_, _, _, _, e5, e6⟩ := ctx_fields_frame hs
  unfold Contract.L0.sharedReads; rw [hb, e5, e6]

theorem apartFromShared_frame {m m' : Memory} {c d : Nat} (hv : DescriptorValid m d) (hc : CtxFor m c d)
    (ha : AgreeOn (Contract.L0.sharedReads m c d) m m') (w n : Nat) :
    Contract.L0.ApartFromShared m' c d w n ↔ Contract.L0.ApartFromShared m c d w n := by
  have hD := descSame_of_agree hv (ha.mono fun p hp => Or.inl hp)
  have hs : SameBytes m m' c 64 := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hc.2.1
  obtain ⟨_, _, _, _, e5, e6⟩ := ctx_fields_frame hs
  unfold Contract.L0.ApartFromShared; rw [hD.size, e5, e6]

/-- The L0 `Context` survives a change outside the shared reads. -/
theorem context_frame {m m' : Memory} {c d : Nat} (hx : Contract.L0.Context m c d)
    (ha : AgreeOn (Contract.L0.sharedReads m c d) m m') : Contract.L0.Context m' c d :=
  ⟨descriptorValid_frame hx.1 (ha.mono fun p hp => Or.inl hp), ctxFor_frame hx.1 hx.2 ha⟩

/-- The descriptor view of an L0 `Context` after a change outside the shared reads. -/
theorem context_descSame {m m' : Memory} {c d : Nat} (hx : Contract.L0.Context m c d)
    (ha : AgreeOn (Contract.L0.sharedReads m c d) m m') : DescSame (descriptorAt m d) (descriptorAt m' d) :=
  descSame_of_agree hx.1 (ha.mono fun p hp => Or.inl hp)

end Ssz.Proofs.Reference.Frame
