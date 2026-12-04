import SszProofs.Reference.FrameCodec
import SszProofs.Reference.FrameContractRoot
import SszReference.Contract.ssz_encode_value
import SszReference.Contract.ssz_decode_value

/-!
Frame lemmas, part 5c: the contracts of `ssz_encode_value` and `ssz_decode_value`.

Each entry holds in `m'` when `m'` agrees with `m` on the contract's `readable` bytes, and
a result stated at `m'` is the result at `m` (`result_frame : result m' a st m'' → result m a st m''`).
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-! ## `ssz_encode_value` -/

namespace EncodeValueFrame

open Ssz.Contract.EncodeValue

theorem slotAgree {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    SlotAgree m m' a.desc (nodeIndex m a) (slotRef m a) :=
  ⟨he.1.1, he.2.2.2.2.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩

/-- Every value the entry and the result read, the same in `m'`. -/
theorem args_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    DescSame (D m a) (D m' a) ∧ nodeIndex m' a = nodeIndex m a ∧ slotRef m' a = slotRef m a ∧
      out m' a = out m a ∧ writes m' a = writes m a ∧
      encodeValue (D m' a) m' (nodeIndex m' a) (slotRef m' a) = encodeValue (D m a) m (nodeIndex m a) (slotRef m a) ∧
      encodedLength m' a = encodedLength m a := by
  have hA := slotAgree he ha
  have hS := hA.same
  have hi : nodeIndex m' a = nodeIndex m a := nodeIndex_same hS a.node
  have hr : slotRef m' a = slotRef m a :=
    slotAt_same (sb_sub (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) he.2.2.2.1)
      (Nat.le_refl _) (by omega))
  have hc := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) he.2.2.2.2.2.2.1
  have hx := sameBytes_of_agree (ha.mono fun p hp => Or.inl (Or.inr (Or.inl hp))) he.1.2.2.1
  have hw : writes m' a = writes m a := by
    unfold writes; rw [(ctx_fields_frame hx).2.2.1]
  have he' : encodeValue (D m' a) m' (nodeIndex m' a) (slotRef m' a) =
      encodeValue (D m a) m (nodeIndex m a) (slotRef m a) := by
    rw [hi, hr]; exact encodeValue_frame hS _ _ hA.slotSame.value
  refine ⟨hS, hi, hr, u64At_same (sb_sub hc (Nat.le_refl _) (by omega)), hw, he', ?_⟩
  unfold encodedLength; rw [he']

/-- The entry holds in `m'` when `m'` agrees with `m` on `readable m a`: the descriptor, the
`Ctx`, the `sha` header, the zero roots, the slot's 32 bytes, `cursor` and the value's bytes. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    entry m' a := by
  have hA := slotAgree he ha
  obtain ⟨hS, hi, hr, ho, hw, he', hl⟩ := args_frame he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  obtain ⟨hx, hnode, h1, h2, hsv, h3, h4, h5, h6, h7, h8, h9, h10, hlv⟩ := he
  have hAS := apartFromShared_frame hx.1 hx.2 hsh
  have hAV : ∀ w n, ApartFromValue (D m' a) m' (nodeIndex m' a) (slotRef m' a) w n ↔
      ApartFromValue (D m a) m (nodeIndex m a) (slotRef m a) w n := by
    intro w n; rw [hi, hr]; exact hA.apart w n
  refine ⟨context_frame hx hsh, (isNodeAddr_same hS _).mpr hnode, h1, h2, ?_, h3, h4, (hAS _ _).mpr h5, h6,
    (hAV _ _).mpr h7, ?_, ?_, ?_, ?_⟩
  · show SlotValid (D m' a) m' (nodeIndex m' a) (slotRef m' a)
    rw [hi, hr]; exact slotValid_frame_at hA.valid hA.desc hA.slot hA.span
  · rw [he']; exact h8
  · rw [ho, hl]; exact h9
  · rw [hw, ho, hl]
    intro hwt
    obtain ⟨w1, w2, w3, w4⟩ := h10 hwt
    exact ⟨(hAS _ _).mpr w1, w2, w3, (hAV _ _).mpr w4⟩
  · show ((Builder.info (D m' a) (D m' a).fuel (nodeIndex m' a)).map (·.levels)).getD 0 ≤ Builder.maxLevels
    rw [hi, fuel_same hS, info_same hS]; exact hlv

/-- A result stated at `m'` is the result at `m`. -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hr : result m' a st m'') : result m a st m'' := by
  obtain ⟨_, _, _, ho, hw, he', _⟩ := args_frame he ha
  unfold result at hr ⊢
  rw [he', ho, hw] at hr
  exact hr

end EncodeValueFrame

/-! ## `ssz_decode_value` -/

namespace DecodeValueFrame

open Ssz.Contract.DecodeValue

/-- The numbers the entry and the result read, the same in `m'`. -/
theorem nums_frame {m m' : Memory} {a : Args} (hx : Context m a.ctx a.desc) (hsf : Fits a.slot 32)
    (hcf : Fits a.cursor 16) (ha : AgreeOn (readable m a) m m') :
    DescSame (D m a) (D m' a) ∧ nodeIndex m' a = nodeIndex m a ∧ slotRef m' a = slotRef m a ∧
      scope m' a = scope m a ∧ pos m' a = pos m a ∧ next m' a = next m a ∧ endAddr m' a = endAddr m a ∧
      writes m' a = writes m a := by
  have hS := descSame_of_agree hx.1 (ha.mono fun p hp => Or.inl (Or.inl hp))
  have hs := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hsf
  have hc := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hcf
  have hxb := sameBytes_of_agree (ha.mono fun p hp => Or.inl (Or.inr (Or.inl hp))) hx.2.2.1
  obtain ⟨_, _, e3, e4, _, _⟩ := ctx_fields_frame hxb
  refine ⟨hS, nodeIndex_same hS a.node, slotAt_same (sb_sub hs (Nat.le_refl _) (by omega)), u64_in hs 24 (by omega),
    u64At_same (sb_sub hc (Nat.le_refl _) (by omega)), u64_in hc 8 (by omega), e4, ?_⟩
  unfold writes; rw [e3]

theorem reference_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    reference m' a = reference m a := by
  obtain ⟨hx, _, _, hsf, _, hcf, _, hpf, _⟩ := he
  obtain ⟨hS, hi, hr, hsc, hp, hn, he', _⟩ := nums_frame hx hsf hcf ha
  have hb := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))) hpf
  unfold reference
  rw [hi, hr, hsc, hp, hn, he']
  exact decodeValue_frame hS _ _ _ _ _ _ hb

/-- The entry holds in `m'` when `m'` agrees with `m` on `readable m a`: the descriptor, the
`Ctx`, the `sha` header, the zero roots, the slot's 32 bytes, `cursor` and the encoded bytes
`[cursor.pos, ctx.end)`. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    entry m' a := by
  have href := reference_frame he ha
  have hx : Context m a.ctx a.desc := he.1
  obtain ⟨hS, hi, hr, hsc, hp, hn, he', hw⟩ := nums_frame hx he.2.2.2.1 he.2.2.2.2.2.1 ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  have hshp : ∀ p, sharedReads m' a.ctx a.desc p = sharedReads m a.ctx a.desc p :=
    fun p => congrFun (sharedReads_frame hx.1 hx.2 hsh) p
  have hAS := apartFromShared_frame hx.1 hx.2 hsh
  have hin : inPlace m' a = inPlace m a := by unfold inPlace; rw [hS.node, hi]
  have hvr : ∀ p, valueRegion m' a p = valueRegion m a p := by
    intro p; unfold valueRegion; rw [hr, hin, hn]
  have hctx := context_frame hx hsh
  -- The five named parts move to `m` one by one; the entry never unfolds them.
  have hWR : WriteRegion m' a ↔ WriteRegion m a := by
    rw [writeRegion_iff, writeRegion_iff]
    simp only [hr, hp, hn, he', hw, hshp, hin, hvr, href]
  have hNB : NodeBounds m' a ↔ NodeBounds m a := by
    rw [nodeBounds_iff, nodeBounds_iff]
    simp only [hS.node]
  have hWO : WriteOk m' a ↔ WriteOk m a := by
    rw [writeOk_iff, writeOk_iff]
    simp only [hr, hn, hw, href]
  have hMO : MeasureOk m' a ↔ MeasureOk m a := by
    rw [measureOk_iff, measureOk_iff]
    unfold nodeOf
    simp only [hi, hr, hp, hn, he', hw, hS.node]
  have hWA : WriteAligned m' a ↔ WriteAligned m a := by
    rw [writeAligned_iff, writeAligned_iff]
    unfold nodeOf
    simp only [hi, hr, hn, hw, hS.node]
  -- Conjunct by conjunct: a `simp` over the whole entry leaves the two sides different
  -- enough that matching them puts `if`s on memory values in `whnf`.
  have hnr : ((D m' a).node? (nodeIndex m' a)).getD default = ((D m a).node? (nodeIndex m a)).getD default := by
    rw [hS.node, hi]
  obtain ⟨_, hnode, h1, h2, h3, h4, hpe, hpf, hform, hASc, hap1, hap2, hpart, hwr, hwf, hlen, hend, hnb, hsc', hwo,
    hmo, hlv, hwa, hpb, hde⟩ := he
  unfold entry
  refine ⟨hctx, (isNodeAddr_same hS _).mpr hnode, h1, h2, h3, h4, ?_, ?_, ?_, (hAS _ _).mpr hASc, hap1, ?_, ?_,
    hWR.mpr hwr, ?_, ?_, ?_, hNB.mpr hnb, ?_, hWO.mpr hwo, hMO.mpr hmo, ?_, hWA.mpr hwa, ?_, ?_⟩
  · rw [hp, he']; exact hpe
  · rw [hp, he']; exact hpf
  · rw [hr, hnr]; exact hform
  · rw [hp, he']; exact hap2
  · rw [hr, hn, hnr]; exact hpart
  · rw [descOf_same hS, hi]; exact hwf
  · rw [hp, he']; exact hlen
  · rw [he']; exact hend
  · rw [hsc, hnr]; exact hsc'
  · show ((Builder.info (D m' a) (D m' a).fuel (nodeIndex m' a)).map (·.levels)).getD 0 ≤ Builder.maxLevels
    rw [hi, fuel_same hS, info_same hS]; exact hlv
  · unfold nodeOf at hpb ⊢
    rw [hr, hnr]; exact hpb
  · show a.desc + (D m' a).size < 2 ^ 64
    rw [hS.size]; exact hde

/-- A result stated at `m'` is the result at `m`. -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hr : result m' a st m'') : result m a st m'' := by
  have href := reference_frame he ha
  obtain ⟨_, _, _, _, _, _, _, hw⟩ := nums_frame he.1 he.2.2.2.1 he.2.2.2.2.2.1 ha
  unfold result at hr ⊢
  rw [href, hw] at hr
  exact hr

end DecodeValueFrame

end Ssz.Proofs.Reference.Frame
