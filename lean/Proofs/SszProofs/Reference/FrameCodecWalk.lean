import SszProofs.Reference.FrameWalk
import SszProofs.Reference.FrameCodec
import SszProofs.Reference.EncodeComposes
import SszProofs.Reference.DecodeStoresMain

/-!
Frame lemmas, part 4b: the walk-level codec references, through the proved links
`EncodeComposes.encodeComposes`, `DecodeStores.decodeComposes` and `DecodeStores.topComposes`.

- Encode: `encodeWalk_frame`, `encodeWalkC_frame`, `serializeSizeWalk_frame`, `serializeWalk_frame` give
  equal results.
- Decode: the links fix the walk's verdict, `pos`, `next` and size, and fix the stores only
  through the images they realize. So `decWalk_frame` and `deTopWalk_frame` give: the same
  refusal, and on acceptance a state with the same `pos` and `next` (the same size).
  `deserializeSizeWalk_frame` gives equal results. The list of stores is not shown equal.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0

/-- `nodeRec` reads the record without the count check: equal for a node of the descriptor. -/
theorem nodeRec_same {D D' : Descriptor} (hD : DescSame D D') {i : Nat} (hi : i < D.nodesCount) :
    nodeRec D' i = nodeRec D i := by
  have h1 : D.node? i = some (nodeRec D i) := by simp [Descriptor.node?, hi, nodeRec]
  have h2 : D'.node? i = some (nodeRec D' i) := by simp [Descriptor.node?, hD.nodesCount, hi, nodeRec]
  rw [hD.node, h1] at h2
  exact (Option.some.inj h2).symm

/-! ## Encode -/

/-- `encodeWalk` of an agreeing slot: the walk's bytes depend only on the type and the value. -/
theorem encodeWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) :
    encodeWalk (descriptorAt m' d) m' i s = encodeWalk (descriptorAt m d) m i s := by
  have hS := h.same
  have hv := h.slotSame.value
  have hN : MerkleSeq.AllValid (descriptorAt m d) := h.valid.2.2.2.2.2.2.2.2.1
  have hne : (descriptorAt m d).NoEmptyVector := h.valid.2.2.2.2.2.2.2.2.2.2.2.1
  have hN' : MerkleSeq.AllValid (descriptorAt m' d) := h.valid'.2.2.2.2.2.2.2.2.1
  have hne' : (descriptorAt m' d).NoEmptyVector := h.valid'.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b, _, _, ⟨dd, v, hd, hsv, hraw⟩, hw, _⟩ :=
    EncodeComposes.encode_all _ m hN hne i h.slot.1 s h.slot.2.1
  obtain ⟨b', _, _, ⟨dd', v', hd', hsv', hraw'⟩, hw', _⟩ :=
    EncodeComposes.encode_all _ m' hN' hne' i (by rw [hS.nodesCount]; exact h.slot.1) s
      (by rw [hv]; exact h.slot.2.1)
  rw [descOf_same hS, hd] at hd'
  rw [hv, hsv] at hsv'
  cases hd'; cases hsv'
  rw [hraw] at hraw'
  cases hraw'
  rw [hw, hw']

/-- `encodeWalkC` of an agreeing slot: it is the reference, which reads the descriptor and
the value. -/
theorem encodeWalkC_frame {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) :
    encodeWalkC (descriptorAt m' d) m' i s = encodeWalkC (descriptorAt m d) m i s := by
  have hS := h.same
  have hv := h.slotSame.value
  rw [(EncodeComposes.encodeComposes m d i s h.valid h.slot.1 h.slot.2.1).1,
    (EncodeComposes.encodeComposes m' d i s h.valid' (by rw [hS.nodesCount]; exact h.slot.1)
      (by rw [hv]; exact h.slot.2.1)).1]
  exact encodeValue_frame hS i s hv

/-- The walk's top slot is the caller's slot. -/
theorem encTop_eq (m : Memory) (d v : Nat) (hr : (descriptorAt m d).root < (descriptorAt m d).nodesCount) :
    Ssz.Reference.topSlot (descriptorAt m d) v = MerkleLinks.topSlot m d v := by
  have h1 : (descriptorAt m d).node? (descriptorAt m d).root = some (nodeRec (descriptorAt m d) (descriptorAt m d).root) := by
    simp [Descriptor.node?, hr, nodeRec]
  unfold Ssz.Reference.topSlot MerkleLinks.topSlot
  simp only [h1, Option.getD_some]
  by_cases hs : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize = 0 <;> simp [hs]

/-- The walk of the caller's valid value at the walk's top slot, with its refusals. -/
theorem encodeWalkC_top_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d)
    (hval : ValueValid m d v x) (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m') :
    encodeWalkC (descriptorAt m' d) m' (descriptorAt m' d).root (Ssz.Reference.topSlot (descriptorAt m' d) v) =
      encodeWalkC (descriptorAt m d) m (descriptorAt m d).root (Ssz.Reference.topSlot (descriptorAt m d) v) := by
  have hA := topAgree hdv hval hda hva
  have hr := hdv.2.2.2.2.2.2.2.1
  have hr' : (descriptorAt m' d).root < (descriptorAt m' d).nodesCount := hA.valid'.2.2.2.2.2.2.2.1
  rw [encTop_eq m d v hr, encTop_eq m' d v hr', topSlot_frame hdv hda, hA.same.root]
  exact encodeWalkC_frame hA

/-- The walk's bytes of the caller's valid value at the walk's top slot. -/
theorem encodeWalk_top_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d)
    (hval : ValueValid m d v x) (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m') :
    encodeWalk (descriptorAt m' d) m' (descriptorAt m' d).root (Ssz.Reference.topSlot (descriptorAt m' d) v) =
      encodeWalk (descriptorAt m d) m (descriptorAt m d).root (Ssz.Reference.topSlot (descriptorAt m d) v) := by
  have hA := topAgree hdv hval hda hva
  have hr := hdv.2.2.2.2.2.2.2.1
  have hr' : (descriptorAt m' d).root < (descriptorAt m' d).nodesCount := hA.valid'.2.2.2.2.2.2.2.1
  rw [encTop_eq m d v hr, encTop_eq m' d v hr', topSlot_frame hdv hda, hA.same.root]
  exact encodeWalk_frame hA

theorem serializeSizeWalk_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d)
    (hval : ValueValid m d v x) (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m')
    (ss : Nat) : serializeSizeWalk (descriptorAt m' d) m' v ss = serializeSizeWalk (descriptorAt m d) m v ss := by
  have hS := descSame_of_agree hdv hda
  unfold serializeSizeWalk
  rw [encodeWalkC_top_frame hdv hval hda hva, hS.root, nodeRec_same hS hdv.2.2.2.2.2.2.2.1]

theorem serializeWalk_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d)
    (hval : ValueValid m d v x) (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m')
    (ss os : Nat) : serializeWalk (descriptorAt m' d) m' v ss os = serializeWalk (descriptorAt m d) m v ss os := by
  have hS := descSame_of_agree hdv hda
  unfold serializeWalk
  rw [encodeWalkC_top_frame hdv hval hda hva, hS.root, nodeRec_same hS hdv.2.2.2.2.2.2.2.1]

/-! ## Decode -/

theorem decode_same {D D' : Descriptor} (hD : DescSame D D') (enc : ByteArray) :
    Reference.decode D' enc = Reference.decode D enc := by
  simp only [Reference.decode, rootDesc_same hD, topImageSize, topImage_same hD, hD.root]

/-- Two runs with the same verdict, and on acceptance the same `pos` and `next`. -/
def SameRun (r r' : Except Nat DState) : Prop :=
  (∀ c, r' = .error c ↔ r = .error c) ∧
    ∀ st, r = .ok st → ∃ st', r' = .ok st' ∧ st'.pos = st.pos ∧ st'.next = st.next

/-- `decWalk` from a cursor `(pos, next)` under the hypotheses of `DecodeComposes`, when `m'`
agrees with `m` on the descriptor and on the encoded bytes `[pos, e)`. -/
theorem decWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {scope pos next e : Nat}
    (hdv : DescriptorValid m d) (hda : AgreeOn (descriptorBytes m d) m m') (hb : SameBytes m m' pos (e - pos))
    (hi : i < (descriptorAt m d).nodesCount) (hpe : pos ≤ e)
    (hform : s.form = formPlace ∨
      ((nodeRec (descriptorAt m d) i).sszSize = 0 ∧ (s.form = formNested ∨ s.form = formTop)))
    (hwf : ∃ dd, (descriptorAt m d).descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hpart : s.form = formPlace → (nodeRec (descriptorAt m d) i).sszSize = 0 → s.p + 16 ≤ next) :
    SameRun (decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩)
      (decWalk (descriptorAt m' d) m' e (valueFuel (descriptorAt m' d)) i s scope ⟨pos, next, []⟩) := by
  have hS := descSame_of_agree hdv hda
  have hdv' := descriptorValid_frame hdv hda
  have hnr := nodeRec_same hS hi
  have hdec := decodeValue_frame hS i s scope pos next e hb
  obtain ⟨e1, o1⟩ := DecodeStores.decodeComposes m d i s scope pos next e hdv hi hpe hform hwf hpart
  obtain ⟨e2, o2⟩ := DecodeStores.decodeComposes m' d i s scope pos next e hdv' (by rw [hS.nodesCount]; exact hi)
    hpe (by rw [hnr]; exact hform) (by rw [descOf_same hS]; exact hwf) (by rw [hnr]; exact hpart)
  refine ⟨fun c => by rw [← e2, ← e1, hdec], fun st hst => ?_⟩
  cases hr : decodeValue (descriptorAt m d) m i s scope pos next e with
  | error c => rw [(e1 c).mp hr] at hst; cases hst
  | ok r =>
    obtain ⟨st1, h1, p1, n1, _⟩ := o1 r hr
    rw [h1] at hst; cases hst
    obtain ⟨st2, h2, p2, n2, _⟩ := o2 r (by rw [hdec]; exact hr)
    exact ⟨st2, h2, p2.trans p1.symm, n2.trans n1.symm⟩

/-- `deTopWalk` on `count` encoded bytes at `start`: the same refusal, and on acceptance the
same size. -/
theorem deTopWalk_frame {m m' : Memory} {d v start count : Nat} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hf : Fits start count) (hb : SameBytes m m' start count) :
    (∀ c, deTopWalk (descriptorAt m' d) m' v start count = .error c ↔
      deTopWalk (descriptorAt m d) m v start count = .error c) ∧
    ∀ st size, deTopWalk (descriptorAt m d) m v start count = .ok (st, size) →
      ∃ st', deTopWalk (descriptorAt m' d) m' v start count = .ok (st', size) := by
  have hS := descSame_of_agree hdv hda
  have hdec : Reference.decode (descriptorAt m' d) (bytesAt m' start count) =
      Reference.decode (descriptorAt m d) (bytesAt m start count) := by
    rw [decode_same hS, bytesAt_same hb]
  obtain ⟨e1, o1⟩ := DecodeStores.topComposes m d v start count hdv hf
  obtain ⟨e2, o2⟩ := DecodeStores.topComposes m' d v start count (descriptorValid_frame hdv hda) hf
  refine ⟨fun c => by rw [← e2, ← e1, hdec], fun st size hst => ?_⟩
  cases hr : Reference.decode (descriptorAt m d) (bytesAt m start count) with
  | error c => rw [(e1 c).mp hr] at hst; cases hst
  | ok p =>
    obtain ⟨val, sz⟩ := p
    obtain ⟨st1, _, h1, _⟩ := o1 val sz hr
    obtain ⟨st2, _, h2, _⟩ := o2 val sz (by rw [hdec]; exact hr)
    rw [h1] at hst; cases hst
    exact ⟨st2, h2⟩

theorem deserializeSizeWalk_frame {m m' : Memory} {d start count : Nat} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hf : Fits start count) (hb : SameBytes m m' start count) (ss : Nat) :
    deserializeSizeWalk (descriptorAt m' d) m' start count ss = deserializeSizeWalk (descriptorAt m d) m start count ss := by
  have hS := descSame_of_agree hdv hda
  obtain ⟨he, ho⟩ := deTopWalk_frame (v := 0) hdv hda hf hb
  unfold deserializeSizeWalk
  rw [hS.root, nodeRec_same hS hdv.2.2.2.2.2.2.2.1]
  split; · rfl
  cases hr : deTopWalk (descriptorAt m d) m 0 start count with
  | error c => rw [(he c).mpr hr]
  | ok p =>
    obtain ⟨st, size⟩ := p
    obtain ⟨st', h'⟩ := ho st size hr
    rw [h']; rfl

/-- `deserializeWalk`: the same refusal, and on acceptance the same size, zero fill and
the same number of passes; the stores come from `deTopWalk` at `v` (see `deTopWalk_frame`). -/
theorem deserializeWalk_frame {m m' : Memory} {d v vs start count : Nat} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hf : Fits start count) (hb : SameBytes m m' start count) (ss : Nat) :
    (∀ c, deserializeWalk (descriptorAt m' d) m' v vs start count ss = .error c ↔
      deserializeWalk (descriptorAt m d) m v vs start count ss = .error c) ∧
    ∀ run, deserializeWalk (descriptorAt m d) m v vs start count ss = .ok run →
      ∃ run', deserializeWalk (descriptorAt m' d) m' v vs start count ss = .ok run' ∧
        run'.size = run.size ∧ run'.zeroFrom = run.zeroFrom ∧ run'.zeroLen = run.zeroLen := by
  have hS := descSame_of_agree hdv hda
  obtain ⟨he0, ho0⟩ := deTopWalk_frame (v := 0) hdv hda hf hb
  obtain ⟨hev, hov⟩ := deTopWalk_frame (v := v) hdv hda hf hb
  unfold deserializeWalk
  rw [hS.root, nodeRec_same hS hdv.2.2.2.2.2.2.2.1]
  split
  · exact ⟨fun _ => Iff.rfl, fun run h => ⟨run, h, rfl, rfl, rfl⟩⟩
  cases h0 : deTopWalk (descriptorAt m d) m 0 start count with
  | error c =>
    rw [(he0 c).mpr h0]
    exact ⟨fun _ => Iff.rfl, fun run h => by cases h⟩
  | ok p =>
    obtain ⟨st, size⟩ := p
    obtain ⟨st0, h0'⟩ := ho0 st size h0
    rw [h0']
    dsimp only
    split
    · exact ⟨fun _ => Iff.rfl, fun run h => by cases h⟩
    cases hv : deTopWalk (descriptorAt m d) m v start count with
    | error c =>
      rw [(hev c).mpr hv]
      exact ⟨fun _ => Iff.rfl, fun run h => by cases h⟩
    | ok q =>
      obtain ⟨stv, sz⟩ := q
      obtain ⟨stv', hv'⟩ := hov stv sz hv
      rw [hv']
      refine ⟨fun c => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun run h => ?_⟩
      cases h
      exact ⟨_, rfl, rfl, rfl, rfl⟩

end Ssz.Proofs.Reference.Frame
