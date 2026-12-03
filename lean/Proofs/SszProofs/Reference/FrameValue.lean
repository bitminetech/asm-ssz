import SszProofs.Reference.FrameRead

/-!
Frame lemmas, part 2b: slots and values.

For a valid slot (`SlotValid D m i s`) and a memory `m'` that agrees with `m` on the
slot's bytes (`slotSpan D m i s`), read through a view `D'` with `DescSame D D'`:
`slotValue`, `slotSpan`, `SlotFits`, `SlotAligned`, `SlotValid` and `ApartFromValue`
are unchanged (`slot_frame`, `slotValid_frame`, `apartFromValue_frame`). The same for
the caller's value (`readTop_frame`, `valueValid_frame`).
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleSeq Ssz.Contract.L0

/-- What `slot_frame` gives: the four slot functions agree. -/
structure SlotSame (D D' : Descriptor) (m m' : Memory) (i : Nat) (s : SlotRef) : Prop where
  value : slotValue D' m' i s = slotValue D m i s
  span : slotSpan D' m' i s = slotSpan D m i s
  fits : SlotFits D' m' i s = SlotFits D m i s
  aligned : SlotAligned D' m' i s = SlotAligned D m i s

section Slot

variable {D D' : Descriptor} (hD : DescSame D D') (hN : AllValid D) (hne : D.NoEmptyVector) {m m' : Memory}
include hD hN hne

theorem slot_frame (i : Nat) (s : SlotRef) (hv : SlotValid D m i s) (ha : AgreeOn (slotSpan D m i s) m m') :
    SlotSame D D' m m' i s := by
  have hR := readFrame_all hD hN hne (m := m) (m' := m') (valueFuel D)
  have hvf : valueFuel D' = valueFuel D := valueFuel_same hD
  obtain ⟨hi, hsome, _, hfit⟩ := hv
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hn' : D'.node? i = some n := by rw [hD.node]; exact hn
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨p, b, form⟩ := s
  by_cases hf : form = formPlace
  · subst hf
    by_cases hs0 : n.sszSize ≠ 0
    · have hx' : readFixed D m (valueFuel D) i p = some x := by
        simpa [slotValue, hn, hs0, formPlace] using hx
      have hft : p + n.memSize < 2 ^ 64 :=
        (show Fits p n.memSize ∧ p + n.memSize < 2 ^ 64 by simpa [SlotFits, hn, hs0, formPlace] using hfit).2
      have hsp : slotSpan D m i ⟨p, b, formPlace⟩ = Within p n.memSize := by
        funext q; simp [slotSpan, hn, hs0, formPlace]
      rw [hsp] at ha
      have hb := sameBytes_of_agree ha (by omega)
      have e := hR.1 i p x hx' (by rw [msz_of hn]; exact hb)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have l1 : slotValue D' m' i ⟨p, b, formPlace⟩ = readFixed D' m' (valueFuel D') i p := by
          simp [slotValue, hn', hs0, formPlace]
        rw [l1, hvf, e, hx]
      · funext q; simp [slotSpan, hn, hn', hs0, formPlace]
      · simp [SlotFits, hn, hn', hs0, formPlace]
      · simp [SlotAligned, hn, hn', hs0, formPlace]
    · have hss : n.sszSize = 0 := by omega
      have hx' : readPart D m (valueFuel D) i (b + partOffset m p) (2 ^ 64 - (b + partOffset m p)) (partCount m p) =
          some x := by simpa [slotValue, hn, hss, formPlace] using hx
      have hft : Fits p 16 ∧ Fits (b + partOffset m p) (partUsed D m i (b + partOffset m p) (partCount m p)) ∧
          b + partOffset m p + partUsed D m i (b + partOffset m p) (partCount m p) < 2 ^ 64 := by
        simpa [SlotFits, hn, hss, formPlace] using hfit
      have hsp : slotSpan D m i ⟨p, b, formPlace⟩ = fun q => Within p 16 q ∨
          Within (b + partOffset m p) (partUsed D m i (b + partOffset m p) (partCount m p)) q := by
        funext q; simp [slotSpan, hn, hss, formPlace]
      rw [hsp] at ha
      have h16 := sameBytes_of_agree (ha.mono fun q hq => Or.inl hq) hft.1
      have hpu := sameBytes_of_agree (ha.mono fun q hq => Or.inr hq) hft.2.1
      have e1 : partOffset m' p = partOffset m p := u64At_same (sb_sub h16 (Nat.le_refl p) (by omega))
      have e2 : partCount m' p = partCount m p := u64_in h16 8 (by omega)
      obtain ⟨e3, e4⟩ := hR.2.1 i _ _ _ x hx' hpu
      refine ⟨?_, ?_, ?_, ?_⟩
      · have l1 : slotValue D' m' i ⟨p, b, formPlace⟩ = readPart D' m' (valueFuel D') i
            (b + partOffset m' p) (2 ^ 64 - (b + partOffset m' p)) (partCount m' p) := by
          simp [slotValue, hn', hss, formPlace]
        rw [l1, hvf, e1, e2, e3, hx]
      · funext q; simp [slotSpan, hn, hn', hss, formPlace, e1, e2, e4]
      · simp [SlotFits, hn, hn', hss, formPlace, e1, e2, e4]
      · simp [SlotAligned, hn, hn', hss, formPlace, e1]
  · have hx2 := hx
    simp only [slotValue, hn, if_neg hf] at hx2
    split at hx2
    · rename_i hc
      split at hx2
      · rename_i hle
        have hss : n.sszSize = 0 := hc.1
        have h8 := (var_vf D hN i n hn hss).1
        have hft : p + u64At m p < 2 ^ 64 :=
          (show Fits p (u64At m p) ∧ p + u64At m p < 2 ^ 64 by simpa [SlotFits, hn, hf] using hfit).2
        have hsp : slotSpan D m i ⟨p, b, form⟩ = Within p (u64At m p) := by
          funext q; simp [slotSpan, hn, hf]
        rw [hsp] at ha
        have hb := sameBytes_of_agree ha (by omega)
        have e0 : u64At m' p = u64At m p := u64At_same (sb_sub hb (Nat.le_refl p) (by omega))
        have e := hR.2.2.2.2 i p _ x hx2 (by simp [hn]; omega) hb
        refine ⟨?_, ?_, ?_, ?_⟩
        · have l1 : slotValue D' m' i ⟨p, b, form⟩ =
              if n.valueFixed ≤ u64At m' p then readVar D' m' (valueFuel D') i p (u64At m' p) else none := by
            simp [slotValue, hn', hf, hc]
          rw [l1, hvf, e0, if_pos hle, e, hx]
        · funext q; simp [slotSpan, hn, hn', hf, e0]
        · simp [SlotFits, hn, hn', hf, e0]
        · simp [SlotAligned, hn, hn', hf]
      · cases hx2
    · cases hx2

theorem slotValid_frame (i : Nat) (s : SlotRef) (hv : SlotValid D m i s) (ha : AgreeOn (slotSpan D m i s) m m') :
    SlotValid D' m' i s := by
  have h := slot_frame hD hN hne i s hv ha
  obtain ⟨hi, hsome, hal, hfit⟩ := hv
  exact ⟨by rw [hD.nodesCount]; exact hi, by rw [h.value]; exact hsome, by rw [h.aligned]; exact hal,
    by rw [h.fits]; exact hfit⟩

theorem apartFromValue_frame (i : Nat) (s : SlotRef) (hv : SlotValid D m i s)
    (ha : AgreeOn (slotSpan D m i s) m m') (w n : Nat) :
    ApartFromValue D' m' i s w n ↔ ApartFromValue D m i s w n := by
  unfold ApartFromValue; rw [(slot_frame hD hN hne i s hv ha).span]

end Slot

/-! ## Agreement on the bytes of one slot of a valid descriptor in memory -/

/-- The frame of a slot under a valid descriptor at `d`: `m'` agrees with `m` on the
descriptor's bytes and on the slot's bytes. Every slot function is unchanged. -/
theorem slot_frame_at {m m' : Memory} {d i : Nat} {s : SlotRef} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hv : SlotValid (descriptorAt m d) m i s)
    (ha : AgreeOn (slotSpan (descriptorAt m d) m i s) m m') :
    SlotSame (descriptorAt m d) (descriptorAt m' d) m m' i s := by
  have hS := descSame_of_agree hdv hda
  obtain ⟨_, _, _, _, _, _, _, _, hN, _, _, hne, _⟩ := hdv
  exact slot_frame hS hN hne i s hv ha

theorem slotValid_frame_at {m m' : Memory} {d i : Nat} {s : SlotRef} (hdv : DescriptorValid m d)
    (hda : AgreeOn (descriptorBytes m d) m m') (hv : SlotValid (descriptorAt m d) m i s)
    (ha : AgreeOn (slotSpan (descriptorAt m d) m i s) m m') : SlotValid (descriptorAt m' d) m' i s := by
  have hS := descSame_of_agree hdv hda
  obtain ⟨_, _, _, _, _, _, _, _, hN, _, _, hne, _⟩ := hdv
  exact slotValid_frame hS hN hne i s hv ha

end Ssz.Proofs.Reference.Frame
