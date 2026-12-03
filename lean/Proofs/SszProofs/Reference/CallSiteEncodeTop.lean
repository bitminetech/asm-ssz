import SszProofs.Reference.CallSiteBase
import SszProofs.Reference.FrameWalk
import SszProofs.Reference.FrameCodec
import SszProofs.Reference.EncodeWalkLink
import SszProofs.Reference.Composition
import SszProofs.Reference.EncodeComposes
import SszReference.Contract.ssz_encode_value

/-!
Call-site lemmas, part 7a: the call of `ssz_encode_value` on the caller's value by an L2
entry (`ssz_serialize`, both passes, and `ssz_serialize_size`).

The L2 entry has written the `sha` ByteList and the `Ctx` in `scratch` (`scratch + 8` to
`scratch + 160`), on its stack the slot at `sl` with `topSlot` and the cursor at `c` with
`cursor.out = o` (0 when measuring, `serialized + 24` when writing). `TopCall` states the
call memory `m'`; `encodeTop_call` gives (a) the callee's entry, (b) the result in the
caller's terms: `cursor.out` moved by the length of `encodeValue` of the caller's value at
`m`, and its bytes at `o` when writing, (c) the callee's footprint.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeTop

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-- The call memory `m'` of an L2 call of `ssz_encode_value` on the caller's value. -/
structure TopCall (m m' : Memory) (type value scratch sl c : Nat) : Prop where
  valid : DescriptorValid m type
  valOk : ∃ x, ValueValid m type value x
  desc : AgreeOn (descriptorBytes m type) m m'
  val : AgreeOn (valueBytes m type value) m m'
  ctx : CtxFor m' (scratch + scrCtx) type
  sha : ctxSha m' (scratch + scrCtx) = scratch + scrSha
  slot : slotAt m' sl = topSlot (descriptorAt m type) value
  sl8 : sl % 8 = 0
  slFits : Fits sl 32
  c8 : c % 8 = 0
  cFits : Fits c 16
  cSl : Apart c 16 sl 32
  cShared : ApartFromShared m' (scratch + scrCtx) type c 16
  cValue : ∀ p, valueBytes m type value p → ¬Within c 16 p

/-- The arguments of the call. -/
def encArgs (m : Memory) (type scratch sl c : Nat) : Ssz.Contract.EncodeValue.Args :=
  ⟨scratch + scrCtx, (descriptorAt m type).nodeAddr (descriptorAt m type).root, sl, c, type⟩

/-- The encoding of the caller's value: `EncodingFits` gives it, shorter than 2^32 bytes. -/
theorem top_bytes (m : Memory) (type value : Nat) (hv : DescriptorValid m type) (hf : EncodingFits m type value) :
    ∃ bytes, encodeValue (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
      .ok bytes ∧ bytes.size < 2 ^ 32 := by
  obtain ⟨d, w, bytes, ht, hs, hlt⟩ := hf
  unfold typedValue at ht
  cases hd : (descriptorAt m type).rootDesc with
  | none => simp [hd] at ht
  | some d' =>
  cases hw : valueOf m type value with
  | none => simp [hd, hw] at ht
  | some w' =>
  simp only [hd, hw, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  subst h1; subst h2
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := hv.2.2.2.2.2.2.2.1
  have hsv' : slotValue (descriptorAt m type) m (descriptorAt m type).root
      (topSlot (descriptorAt m type) value) = some w' := by
    rw [EncodeWalk.slotValue_top _ _ _ hr]; exact hw
  refine ⟨bytes, ?_, hlt⟩
  rw [Ssz.Proofs.Reference.encode_composes _ m _ d' w' hd hsv']
  unfold Ssz.Reference.serialize; rw [hs]; rfl

/-- The caller's slot agrees: the slot is `topSlot`, which names the caller's value. -/
theorem topSlot_eq (m : Memory) (type value : Nat) (hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount) :
    topSlot (descriptorAt m type) value = MerkleLinks.topSlot m type value := by
  obtain ⟨n, hn⟩ := MerkleLinks.node_some _ _ hr
  have hrec := EncodeComposes.nodeRec_of hn
  unfold topSlot MerkleLinks.topSlot
  dsimp only
  rw [hrec, hn]
  by_cases hs : n.sszSize = 0
  · simp [hs]
  · simp [hs]

section
variable {m m' : Memory} {type value scratch sl c : Nat}

/-- The call of `ssz_encode_value` on the caller's value with `cursor.out = o`. -/
theorem encodeTop_call (hs : TopCall m m' type value scratch sl c) {bytes : ByteArray} {o : Nat}
    (hb : encodeValue (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) = .ok bytes)
    (hlt : bytes.size < 2 ^ 32) (hc : HoldsU64 m' c o) (room : o + bytes.size < 2 ^ 64)
    (hwr : ctxWrite m' (scratch + scrCtx) = 1 →
      ApartFromShared m' (scratch + scrCtx) type o bytes.size ∧ Apart o bytes.size sl 32 ∧ Apart o bytes.size c 16 ∧
        ∀ p, valueBytes m type value p → ¬Within o bytes.size p) :
    Ssz.Contract.EncodeValue.entry m' (encArgs m type scratch sl c) ∧
    (∀ st m'', Ssz.Contract.EncodeValue.result m' (encArgs m type scratch sl c) st m'' →
      st = Status.OK ∧ HoldsU64 m'' c (o + bytes.size) ∧
        (ctxWrite m' (scratch + scrCtx) = 1 → HoldsBytes m'' o bytes)) ∧
    (∀ p, Ssz.Contract.EncodeValue.readable m' (encArgs m type scratch sl c) p →
      descriptorBytes m type p ∨ valueBytes m type value p ∨ Within (scratch + scrSha) 152 p ∨
        Within (ctxZero m' (scratch + scrCtx)) (65 * 32) p ∨ Within sl 32 p ∨ Within c 16 p) ∧
    (∀ p, Ssz.Contract.EncodeValue.writable m' (encArgs m type scratch sl c) p →
      Within c 8 p ∨ (ctxWrite m' (scratch + scrCtx) = 1 ∧ Within o bytes.size p)) := by
  obtain ⟨x, hx⟩ := hs.valOk
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := hs.valid.2.2.2.2.2.2.2.1
  have hts := topSlot_eq m type value hr
  have hA := topAgree hs.valid hx hs.desc hs.val
  rw [← hts] at hA
  have hS := hA.same
  have hbm : encodeValue (descriptorAt m' type) m' (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
      .ok bytes := by
    rw [encodeValue_frame_at hA.valid hA.desc hA.slot hA.span]; exact hb
  have hspan : slotSpan (descriptorAt m' type) m' (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
      valueBytes m type value := by
    rw [hA.slotSame.span, hts]; exact topSpan_eq m type value hr
  have hni : Ssz.Contract.EncodeValue.nodeIndex m' (encArgs m type scratch sl c) = (descriptorAt m type).root := by
    show (descriptorAt m' type).nodeIndex ((descriptorAt m type).nodeAddr (descriptorAt m type).root) = _
    rw [nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.EncodeValue.slotRef m' (encArgs m type scratch sl c) = topSlot (descriptorAt m type) value :=
    hs.slot
  have hD : Ssz.Contract.EncodeValue.D m' (encArgs m type scratch sl c) = descriptorAt m' type := rfl
  have hout : Ssz.Contract.EncodeValue.out m' (encArgs m type scratch sl c) = o := hc.2
  have hwrt : Ssz.Contract.EncodeValue.writes m' (encArgs m type scratch sl c) = decide (ctxWrite m' (scratch + scrCtx) = 1) := rfl
  have hlen : Ssz.Contract.EncodeValue.encodedLength m' (encArgs m type scratch sl c) = bytes.size := by
    unfold Ssz.Contract.EncodeValue.encodedLength
    rw [hni, hsr, hD, hbm]
  have fc : (encArgs m type scratch sl c).ctx = scratch + scrCtx := rfl
  have fs : (encArgs m type scratch sl c).slot = sl := rfl
  have fcu : (encArgs m type scratch sl c).cursor = c := rfl
  have fd : (encArgs m type scratch sl c).desc = type := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ssz.Contract.EncodeValue.entry
    rw [hlen, hout, hwrt, hni, hsr, hD, fc, fs, fcu, fd]
    refine ⟨⟨descriptorValid_frame hs.valid hs.desc, hs.ctx⟩, ?_, hs.sl8, hs.slFits,
      slotValid_frame_at hA.valid hA.desc hA.slot hA.span, hs.c8, hs.cFits, hs.cShared, hs.cSl, ?_,
      ⟨bytes, hbm, hlt⟩, room, ?_, ?_⟩
    · show (descriptorAt m' type).IsNodeAddr _
      rw [isNodeAddr_same hS]; exact ⟨_, hr, rfl⟩
    · unfold ApartFromValue; rw [hspan]; exact hs.cValue
    · intro hw
      obtain ⟨w1, w2, w3, w4⟩ := hwr (of_decide_eq_true hw)
      refine ⟨w1, w2, w3, ?_⟩
      unfold ApartFromValue; rw [hspan]; exact w4
    · rw [fuel_same hS, info_same hS]; exact root_levels_le m type hs.valid
  · intro st m'' hres
    unfold Ssz.Contract.EncodeValue.result at hres
    obtain ⟨b', hb', r1, r2, r3⟩ := hres
    rw [hni, hsr, hD, hbm] at hb'
    cases hb'
    rw [hout] at r2 r3
    exact ⟨r1, r2, fun hw => r3 (by rw [hwrt]; exact decide_eq_true hw)⟩
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · rw [fc, fd] at hp
      rcases hp with hp | hp | hp | hp
      · left; rw [descriptorBytes_frame hs.valid hs.desc] at hp; exact hp
      · right; right; left
        exact within_mono (by unfold scrSha scrCtx; omega) (by unfold scrSha scrCtx; omega) hp
      · right; right; left
        rw [hs.sha] at hp
        exact within_mono (by unfold scrSha; omega) (by unfold scrSha; omega) hp
      · right; right; right; left; exact hp
    · rw [fs] at hp; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
    · rw [fcu] at hp; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))
    · rw [hni, hsr, hD, hspan] at hp; exact Or.inr (Or.inl hp)
  · intro p hp
    rcases hp with hp | ⟨hw, hp⟩
    · rw [fcu] at hp; exact Or.inl hp
    · rw [hout, hlen] at hp
      rw [hwrt] at hw
      exact Or.inr ⟨of_decide_eq_true hw, hp⟩

end

end Ssz.Proofs.Reference.CallSite.EncodeTop
