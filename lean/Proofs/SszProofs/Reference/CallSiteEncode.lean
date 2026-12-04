import SszProofs.Reference.CallSiteEncodeTop
import SszProofs.Reference.FrameContractCodec
import SszProofs.Reference.CallSiteMeasure

/-!
Call-site lemmas, part 7c: `ssz_encode_value` → `ssz_encode_value` (labels 60 and 40 of the
ARM64 file: an element in place, a nested element, a field in place, a variable field).

The parent (`he : EncodeValue.entry m a`, node `i`, slot `s`) calls itself on a child
`(j, t)` (node number and slot reference) with the child slot written on its stack at `sl`
and the same cursor, whose `out` has moved `o` bytes past the parent's first `out`.
`ChildSetup` states the call memory. The walk position enters as `hcb` (the reference's
verdict `ok` for the child, `cb` or `RANGE`), `hcw` (the child's walk bytes `cb`) and
`hroom` (`o + cb.size` at most the parent's walk length): at a call of the walk
`encStep D m (encWalk D m f) i s`, `o` is the size of the walk state before the call. In
write mode the reference has accepted the child (`hwok`).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

abbrev EArgs := Ssz.Contract.EncodeValue.Args
local notation "ED" => Ssz.Contract.EncodeValue.D
local notation "Ei" => Ssz.Contract.EncodeValue.nodeIndex
local notation "Es" => Ssz.Contract.EncodeValue.slotRef
local notation "Eout" => Ssz.Contract.EncodeValue.out
local notation "Elen" => Ssz.Contract.EncodeValue.encodedLength

theorem afv_sub {D : Descriptor} {m : Memory} {i j w n : Nat} {s t : SlotRef}
    (hsub : ∀ p, slotSpan D m j t p → slotSpan D m i s p) (h : ApartFromValue D m i s w n) : ApartFromValue D m j t w n :=
  fun p hp => h p (hsub p hp)

/-- The arguments of the child call. -/
def childArgs (m : Memory) (a : EArgs) (j sl : Nat) : EArgs := ⟨a.ctx, (ED m a).nodeAddr j, sl, a.cursor, a.desc⟩

/-- The call memory of a child call. -/
structure ChildSetup (m m' : Memory) (a : EArgs) (j : Nat) (t : SlotRef) (sl o : Nat) : Prop where
  shared : AgreeOn (sharedReads m a.ctx a.desc) m m'
  span : AgreeOn (slotSpan (descriptorAt m a.desc) m (Ei m a) (Es m a)) m m'
  slot : slotAt m' sl = t
  sl8 : sl % 8 = 0
  slFits : Fits sl 32
  cSl : Apart a.cursor 16 sl 32
  slOut : Ssz.Contract.EncodeValue.writes m a = true → Apart (Eout m a) (Elen m a) sl 32
  cur : HoldsU64 m' a.cursor (Eout m a + o)

section
variable {m m' : Memory} {a : EArgs} {j sl o : Nat} {t : SlotRef}

set_option maxHeartbeats 1000000 in
/-- The child call: (a) its entry at `m'`; (b) when the reference accepts the child, its
result moves `cursor.out` past the child's encoding at `m` and writes it at the parent's
`out + o`, else its status is `RANGE`; (c) its readable bytes are the parent's or the child
slot, its writable bytes the parent's. -/
theorem encode_call (he : Ssz.Contract.EncodeValue.entry m a) (hs : ChildSetup m m' a j t sl o)
    (hcv : SlotValid (descriptorAt m a.desc) m j t)
    (hsub : ∀ p, slotSpan (descriptorAt m a.desc) m j t p → slotSpan (descriptorAt m a.desc) m (Ei m a) (Es m a) p)
    {cb : ByteArray} {ok : Bool} (hcb : encodeValue (descriptorAt m a.desc) m j t = EncodeComposes.verdict ok cb)
    (hcw : encodeWalk (descriptorAt m a.desc) m j t = cb) (hroom : o + cb.size ≤ Elen m a)
    (hjl : Measure.levelsOf (descriptorAt m a.desc) j ≤ Measure.levelsOf (descriptorAt m a.desc) (Ei m a))
    (hwok : Ssz.Contract.EncodeValue.writes m a = true → ok = true) :
    Ssz.Contract.EncodeValue.entry m' (childArgs m a j sl) ∧
    (∀ st m'', Ssz.Contract.EncodeValue.result m' (childArgs m a j sl) st m'' →
      (ok = true → st = Status.OK ∧ HoldsU64 m'' a.cursor (Eout m a + o + cb.size) ∧
        (Ssz.Contract.EncodeValue.writes m a = true → HoldsBytes m'' (Eout m a + o) cb)) ∧
      (ok = false → st = Status.RANGE)) ∧
    (∀ p, Ssz.Contract.EncodeValue.readable m' (childArgs m a j sl) p →
      Ssz.Contract.EncodeValue.readable m a p ∨ Within sl 32 p) ∧
    (∀ p, Ssz.Contract.EncodeValue.writable m' (childArgs m a j sl) p → Ssz.Contract.EncodeValue.writable m a p) := by
  obtain ⟨hx, hnode, h8, hf, hsv, c8, cF, cS, cSl, cV, hwo, hroomP, hw, hlv⟩ := id he
  have hDm : ED m a = descriptorAt m a.desc := rfl
  rw [hDm] at hsv cV hw
  have hA : SlotAgree m m' a.desc (Ei m a) (Es m a) := ⟨hx.1, hsv, hs.shared.mono fun p hp => Or.inl hp, hs.span⟩
  have hC : SlotAgree m m' a.desc j t := hA.sub j t hcv hsub
  have hS := hA.same
  have hsh := hs.shared
  have hctx : SameBytes m m' a.ctx 64 := sameBytes_of_agree (hsh.mono fun p hp => Or.inr (Or.inl hp)) hx.2.2.1
  have hwr : ctxWrite m' a.ctx = ctxWrite m a.ctx := (ctx_fields_frame hctx).2.2.1
  have hcbm : encodeValue (descriptorAt m' a.desc) m' j t = EncodeComposes.verdict ok cb := by
    rw [encodeValue_frame_at hC.valid hC.desc hC.slot hC.span]; exact hcb
  have hni : Ei m' (childArgs m a j sl) = j := by
    show (descriptorAt m' a.desc).nodeIndex ((descriptorAt m a.desc).nodeAddr j) = j
    rw [nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Es m' (childArgs m a j sl) = t := hs.slot
  have hD : ED m' (childArgs m a j sl) = descriptorAt m' a.desc := rfl
  have hout : Eout m' (childArgs m a j sl) = Eout m a + o := hs.cur.2
  have hwrt : Ssz.Contract.EncodeValue.writes m' (childArgs m a j sl) = Ssz.Contract.EncodeValue.writes m a := by
    show decide (ctxWrite m' a.ctx = 1) = decide (ctxWrite m a.ctx = 1)
    rw [hwr]
  have hlen : Elen m' (childArgs m a j sl) = cb.size := by
    unfold Ssz.Contract.EncodeValue.encodedLength
    rw [hni, hsr, hD, encodeWalk_frame hC, hcw]
  have hspanC : slotSpan (descriptorAt m' a.desc) m' j t = slotSpan (descriptorAt m a.desc) m j t := hC.slotSame.span
  have hAV : ∀ w n, ApartFromValue (descriptorAt m a.desc) m (Ei m a) (Es m a) w n →
      ApartFromValue (descriptorAt m' a.desc) m' j t w n := fun w n h =>
    (hC.apart w n).mpr (afv_sub hsub h)
  have hAS := apartFromShared_frame hx.1 hx.2 hsh
  have fc : (childArgs m a j sl).ctx = a.ctx := rfl
  have fs : (childArgs m a j sl).slot = sl := rfl
  have fcu : (childArgs m a j sl).cursor = a.cursor := rfl
  have fd : (childArgs m a j sl).desc = a.desc := rfl
  have hin : Eout m a ≤ Eout m a + o ∧ Eout m a + o + cb.size ≤ Eout m a + Elen m a := ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ssz.Contract.EncodeValue.entry
    rw [hlen, hout, hwrt, hni, hsr, hD, fc, fs, fcu, fd]
    refine ⟨context_frame hx hsh, ?_, hs.sl8, hs.slFits, slotValid_frame_at hC.valid hC.desc hC.slot hC.span, c8, cF,
      (hAS _ _).mpr cS, hs.cSl, hAV _ _ cV, ?_, by omega, ?_, ?_⟩
    · show (descriptorAt m' a.desc).IsNodeAddr _
      rw [isNodeAddr_same hS]; exact ⟨_, hcv.1, rfl⟩
    · intro hwt
      have hok := hwok hwt
      subst hok
      exact ⟨cb, hcbm⟩
    · intro hwt
      obtain ⟨w1, _, w3, w4⟩ := hw hwt
      exact ⟨(hAS _ _).mpr (apartFromShared_mono hin.1 hin.2 w1), apart_mono hin.1 hin.2 (hs.slOut hwt),
        apart_mono hin.1 hin.2 w3, hAV _ _ (apartFromValue_mono hin.1 hin.2 w4)⟩
    · show ((Builder.info (descriptorAt m' a.desc) (descriptorAt m' a.desc).fuel j).map (·.levels)).getD 0 ≤
        Builder.maxLevels
      have hlv' : Measure.levelsOf (descriptorAt m a.desc) (Ei m a) ≤ Builder.maxLevels := hlv
      rw [fuel_same hS, info_same hS]
      exact Nat.le_trans hjl hlv'
  · intro st m'' hres
    unfold Ssz.Contract.EncodeValue.result at hres
    rw [hni, hsr, hD, hcbm] at hres
    cases ok
    · exact ⟨fun h => absurd h (by decide), fun _ => hres⟩
    · obtain ⟨r1, r2, r3⟩ := hres
      rw [hout] at r2 r3
      rw [hwrt] at r3
      exact ⟨fun _ => ⟨r1, by rw [fcu] at r2; exact r2, r3⟩, fun h => absurd h (by decide)⟩
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · left; left
      rw [fc, fd, sharedReads_frame hx.1 hx.2 hsh] at hp; exact hp
    · right; exact hp
    · left; right; right; left; exact hp
    · rw [hni, hsr, hD, hspanC] at hp
      have hp2 : slotSpan (ED m a) m (Ei m a) (Es m a) p := by rw [hDm]; exact hsub p hp
      exact Or.inl (Or.inr (Or.inr (Or.inr hp2)))
  · intro p hp
    rcases hp with hp | ⟨hwt, hp⟩
    · exact Or.inl hp
    · rw [hwrt] at hwt
      rw [hout, hlen] at hp
      exact Or.inr ⟨hwt, within_mono hin.1 hin.2 hp⟩

end

end Ssz.Proofs.Reference.CallSite.EncodeCall
