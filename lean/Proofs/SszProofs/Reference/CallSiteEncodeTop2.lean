import SszProofs.Reference.CallSiteEncodeTop
import SszProofs.Reference.HashTreeRootWalk
import SszReference.Contract.ssz_serialize
import SszReference.Contract.ssz_serialize_size

/-!
Call-site lemmas, part 7b: `ssz_serialize` → `ssz_encode_value` (the measure pass with
`cursor.out = 0`, `ctx.write = 0`, and the write pass with `cursor.out = serialized + 24`,
`ctx.write = 1`) and `ssz_serialize_size` → `ssz_encode_value` (measure only).

`StackSetup` states the L2 call memory: agreement on the caller's readable bytes, the
`Ctx` and `sha` it wrote, the slot and cursor on its stack, and the stack buffers and zero
roots apart from its buffers (ISA facts: the stack and constants are apart from the
arguments). Each lemma gives `TopCall` and then `encodeTop_call`.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeTop

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-- The call memory of an L2 encode call, with `out` the caller's output buffer (`serialized`
or `size`) of `outN` bytes. -/
structure StackSetup (m m' : Memory) (type value scratch out outN sl c : Nat) : Prop where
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
  cDesc : Apart c 16 type (descriptorAt m type).size
  cScratch : Apart c 16 scratch (scratchSize m scratch)
  cZero : Apart c 16 (ctxZero m' (scratch + scrCtx)) (65 * 32)
  cValue : ∀ p, valueBytes m type value p → ¬Within c 16 p
  slOut : Apart sl 32 out outN
  cOut : Apart c 16 out outN
  zeroOut : Apart (ctxZero m' (scratch + scrCtx)) (65 * 32) out outN

section
variable {m m' : Memory} {type value scratch out outN sl c : Nat}

theorem topCall_of (hv : DescriptorValid m type) (hx : ∃ x, ValueValid m type value x)
    (h8 : scratch % 8 = 0) (big : ¬scratchSize m scratch < (rootNode m type).scratch)
    (hs : StackSetup m m' type value scratch out outN sl c) : TopCall m m' type value scratch sl c := by
  have hz := HashTreeRootWalk.scratch_work m type scratch hv h8 big
  unfold scrWorkAt scrLevelAt scrWorkSize scrWork scrLevel at hz
  have hS := descSame_of_agree hv hs.desc
  refine ⟨hv, hx, hs.desc, hs.val, hs.ctx, hs.sha, hs.slot, hs.sl8, hs.slFits, hs.c8, hs.cFits, hs.cSl,
    apartFromShared_mk ?_ ?_ ?_ hs.cZero, hs.cValue⟩
  · rw [hS.size]; exact hs.cDesc
  · exact apart_mono2 (Nat.le_refl c) (Nat.le_refl _) (by unfold scrCtx; omega) (by unfold scrCtx; omega) hs.cScratch
  · rw [hs.sha]
    exact apart_mono2 (Nat.le_refl c) (Nat.le_refl _) (by unfold scrSha; omega) (by unfold scrSha; omega) hs.cScratch

/-- The write pass: the output `[o, o + len)` inside the caller's output buffer is apart from
everything the entry of `ssz_encode_value` names. -/
theorem write_apart (hv : DescriptorValid m type) (h8 : scratch % 8 = 0)
    (big : ¬scratchSize m scratch < (rootNode m type).scratch)
    (hs : StackSetup m m' type value scratch out outN sl c) {o len : Nat} (h1 : out ≤ o) (h2 : o + len ≤ out + outN)
    (hD : Apart out outN type (descriptorAt m type).size) (hSc : Apart out outN scratch (scratchSize m scratch))
    (hV : ∀ p, valueBytes m type value p → ¬Within out outN p) :
    ApartFromShared m' (scratch + scrCtx) type o len ∧ Apart o len sl 32 ∧ Apart o len c 16 ∧
      ∀ p, valueBytes m type value p → ¬Within o len p := by
  have hz := HashTreeRootWalk.scratch_work m type scratch hv h8 big
  unfold scrWorkAt scrLevelAt scrWorkSize scrWork scrLevel at hz
  have hS := descSame_of_agree hv hs.desc
  refine ⟨apartFromShared_mk ?_ ?_ ?_ ?_, apart_mono h1 h2 (apart_comm hs.slOut), apart_mono h1 h2 (apart_comm hs.cOut),
    fun p hp hw => hV p hp (within_mono h1 h2 hw)⟩
  · rw [hS.size]; exact apart_mono h1 h2 hD
  · exact apart_mono2 h1 h2 (by unfold scrCtx; omega) (by unfold scrCtx; omega) hSc
  · rw [hs.sha]; exact apart_mono2 h1 h2 (by unfold scrSha; omega) (by unfold scrSha; omega) hSc
  · exact apart_mono h1 h2 (apart_comm hs.zeroOut)

end

/-! ## `ssz_serialize` → `ssz_encode_value` -/

section
variable {m m' : Memory} {a : Ssz.Contract.Serialize.Args} {sl c : Nat}

abbrev SerSetup (m m' : Memory) (a : Ssz.Contract.Serialize.Args) (sl c : Nat) : Prop :=
  StackSetup m m' a.type a.value a.scratch a.serialized (Ssz.Contract.Serialize.outSize m a) sl c

/-- The walk of the caller's value is shorter than 2^57 bytes: the value ends at or below
address 2^56 (environment), and the walk is at most as long as the value's extent. -/
theorem top_len {m : Memory} {type value : Nat} (hv : DescriptorValid m type) (hx : ∃ x, ValueValid m type value x)
    (hend : value + valueExtent m type value ≤ 2 ^ 56) :
    ∃ bytes ok, encodeValue (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
        EncodeComposes.verdict ok bytes ∧
      encodeWalk (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) = bytes ∧
      bytes.size ≤ 2 ^ 56 := by
  obtain ⟨bytes, ok, h1, h2, _, h4⟩ := top_enc m type value hv hx
  exact ⟨bytes, ok, h1, h2, by omega⟩

/-- The measure pass of `ssz_serialize`: `cursor.out = 0`, `ctx.write = 0`. `bytes` are the
walk's bytes and `ok` the reference's verdict: status 0 and the length when it accepts,
`RANGE` when it refuses. -/
theorem serialize_measure (he : Ssz.Contract.Serialize.entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hs : SerSetup m m' a sl c) (hc : HoldsU64 m' c 0) (hw0 : ctxWrite m' (a.scratch + scrCtx) = 0) :
    ∃ bytes ok, encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
        (topSlot (descriptorAt m a.type) a.value) = EncodeComposes.verdict ok bytes ∧ bytes.size ≤ 2 ^ 56 ∧
      Ssz.Contract.EncodeValue.entry m' (encArgs m a.type a.scratch sl c) ∧
      (∀ st m'', Ssz.Contract.EncodeValue.result m' (encArgs m a.type a.scratch sl c) st m'' →
        (ok = true → st = Status.OK ∧ HoldsU64 m'' c bytes.size) ∧ (ok = false → st = Status.RANGE)) := by
  obtain ⟨bytes, ok, hb, hwalk, hlt⟩ := top_len he.1.1 he.1.2 he.2.2.2.2.2.2.2.2.2
  have T := topCall_of he.1.1 he.1.2 he.2.1.1 big hs
  obtain ⟨e1, e2, _, _⟩ := encodeTop_call T hb hwalk hc (by omega) (fun h => by rw [hw0] at h; cases h)
    (fun h => by rw [hw0] at h; cases h)
  refine ⟨bytes, ok, hb, hlt, e1, fun st m'' h => ?_⟩
  have := e2 st m'' h
  rw [Nat.zero_add] at this
  exact ⟨fun hk => ⟨(this.1 hk).1, (this.1 hk).2.1⟩, this.2⟩

/-- The write pass of `ssz_serialize`: `cursor.out = serialized + 24`, `ctx.write = 1`, after
the measure pass accepted and the size check `24 + len ≤ serialized.size` passed. -/
theorem serialize_write (he : Ssz.Contract.Serialize.entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hs : SerSetup m m' a sl c) {bytes : ByteArray}
    (hb : encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlot (descriptorAt m a.type) a.value) =
      .ok bytes)
    (fits : 24 + bytes.size ≤ Ssz.Contract.Serialize.outSize m a)
    (hc : HoldsU64 m' c (a.serialized + 24)) :
    Ssz.Contract.EncodeValue.entry m' (encArgs m a.type a.scratch sl c) ∧
      (∀ st m'', Ssz.Contract.EncodeValue.result m' (encArgs m a.type a.scratch sl c) st m'' →
        st = Status.OK ∧ HoldsU64 m'' c (a.serialized + 24 + bytes.size) ∧
          (ctxWrite m' (a.scratch + scrCtx) = 1 → HoldsBytes m'' (a.serialized + 24) bytes)) ∧
      (∀ p, Ssz.Contract.EncodeValue.writable m' (encArgs m a.type a.scratch sl c) p →
        Within c 8 p ∨ Ssz.Contract.Serialize.writable m a p) := by
  obtain ⟨_, hsb, s8, s24, sF, hSS, hSI, _⟩ := id he
  obtain ⟨bytes0, ok, hb0, hwalk, _⟩ := top_len he.1.1 he.1.2 he.2.2.2.2.2.2.2.2.2
  rw [hb] at hb0
  obtain ⟨hok, hbe⟩ := EncodeComposes.verdict_ok_inj hb0.symm
  subst hok; subst hbe
  have T := topCall_of he.1.1 he.1.2 hsb.1 big hs
  have hwa := write_apart he.1.1 hsb.1 big hs (o := a.serialized + 24) (len := bytes0.size) (by omega) (by omega)
    hSI.1 hSS hSI.2
  obtain ⟨e1, e2, _, e4⟩ := encodeTop_call T (ok := true) hb hwalk hc (by omega) (fun _ => rfl) (fun _ => hwa)
  refine ⟨e1, fun st m'' h => (e2 st m'' h).1 rfl, fun p hp => ?_⟩
  rcases e4 p hp with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (within_mono (by omega) (by omega) h))

end

/-! ## `ssz_serialize_size` → `ssz_encode_value` -/

section
variable {m m' : Memory} {a : Ssz.Contract.SerializeSize.Args} {sl c : Nat}

/-- The only call of `ssz_serialize_size`: `cursor.out = 0`, `ctx.write = 0`. `bytes` are the
walk's bytes and `ok` the reference's verdict. -/
theorem serializeSize_call (he : Ssz.Contract.SerializeSize.entry m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hs : StackSetup m m' a.type a.value a.scratch a.size 8 sl c) (hc : HoldsU64 m' c 0)
    (hw0 : ctxWrite m' (a.scratch + scrCtx) = 0) :
    ∃ bytes ok, encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
        (topSlot (descriptorAt m a.type) a.value) = EncodeComposes.verdict ok bytes ∧ bytes.size ≤ 2 ^ 56 ∧
      Ssz.Contract.EncodeValue.entry m' (encArgs m a.type a.scratch sl c) ∧
      (∀ st m'', Ssz.Contract.EncodeValue.result m' (encArgs m a.type a.scratch sl c) st m'' →
        (ok = true → st = Status.OK ∧ HoldsU64 m'' c bytes.size) ∧ (ok = false → st = Status.RANGE)) ∧
      (∀ p, Ssz.Contract.EncodeValue.writable m' (encArgs m a.type a.scratch sl c) p → Within c 8 p) := by
  obtain ⟨bytes, ok, hb, hwalk, hlt⟩ := top_len he.1.1 he.1.2 he.2.2.2.2.2.2.2.2
  have T := topCall_of he.1.1 he.1.2 he.2.1.1 big hs
  obtain ⟨e1, e2, _, e4⟩ := encodeTop_call T hb hwalk hc (by omega) (fun h => by rw [hw0] at h; cases h)
    (fun h => by rw [hw0] at h; cases h)
  refine ⟨bytes, ok, hb, hlt, e1, fun st m'' h => ?_, fun p hp => ?_⟩
  · have := e2 st m'' h
    rw [Nat.zero_add] at this
    exact ⟨fun hk => ⟨(this.1 hk).1, (this.1 hk).2.1⟩, this.2⟩
  · rcases e4 p hp with h | ⟨h, _⟩
    · exact h
    · rw [hw0] at h; cases h

end

end Ssz.Proofs.Reference.CallSite.EncodeTop
