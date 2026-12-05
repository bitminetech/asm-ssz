import SszProofs.ARM64.ssz_serialize_size.Run

/-!
`ssz_serialize_size` and `ssz_serialize`: the first (measuring) call of `ssz_encode_value`
at `o0 + 200` (`call1`), with `ctx.write = 0` and `cursor.out = 0`. After it the cursor
holds the encoding length; every other byte outside the callee's stack is as at the BL.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The length of the walk of the caller's value: the encoding length when the reference
accepts. -/
def encLen (m : Bytes) (t v : Nat) : Nat :=
  (Ssz.Reference.encodeWalk (descriptorAt m t) m (descriptorAt m t).root
      (Ssz.Reference.topSlot (descriptorAt m t) v)).size

/-- The step bound of one call of `ssz_encode_value` on an encoding of `n` bytes. -/
def encSteps (n : Nat) : Nat := 128 * (2 * 12 * n + 1)

theorem encLen_eq {m : Bytes} {t v : Nat} {bytes : ByteArray}
    (hb : Ssz.Reference.encodeWalk (descriptorAt m t) m (descriptorAt m t).root
      (Ssz.Reference.topSlot (descriptorAt m t) v) = bytes) : encLen m t v = bytes.size := by
  unfold encLen; rw [hb]

/-- The callee's own step bound, against the length of the encoding. -/
theorem callee_steps {mc : Bytes} {ac : EncodeValue.Args} {n : Nat} {evs : List Event}
    (ent : EncodeValue.entry mc ac) (hl : EncodeValue.encodedLength mc ac = n)
    (st : evs.length ≤ ssz_encode_value.stepBound mc ac) : evs.length ≤ encSteps n := by
  have hE : Ssz.Proofs.Reference.CallSite.EncodeLevels.encMeasure mc ac ≤ 12 := by
    have := ent.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold Ssz.Proofs.Reference.CallSite.EncodeLevels.encMeasure Ssz.Proofs.Reference.CallSite.Measure.levelsOf
    exact this
  unfold ssz_encode_value.stepBound at st
  rw [hl, Nat.mul_assoc 2] at st
  have h1 : Ssz.Proofs.Reference.CallSite.EncodeLevels.encMeasure mc ac * n ≤ 12 * n := Nat.mul_le_mul_right _ hE
  unfold encSteps
  rw [Nat.mul_assoc 2]
  generalize Ssz.Proofs.Reference.CallSite.EncodeLevels.encMeasure mc ac * n = X at st h1
  generalize 12 * n = Y at h1 ⊢
  omega

/-- The encoded length of the callee's call on the caller's value is the length of the walk. -/
theorem len_top {m m' : Bytes} {type value scratch sl c : Nat}
    (T : EncodeTop.TopCall m m' type value scratch sl c) {bytes : ByteArray}
    (hwalk : Ssz.Reference.encodeWalk (descriptorAt m type) m (descriptorAt m type).root
      (Ssz.Reference.topSlot (descriptorAt m type) value) = bytes) :
    EncodeValue.encodedLength m' (EncodeTop.encArgs m type scratch sl c) = bytes.size := by
  obtain ⟨x, hx⟩ := T.valOk
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := T.valid.2.2.2.2.2.2.2.1
  have hts := EncodeTop.topSlot_eq m type value hr
  have hA := Ssz.Proofs.Reference.Frame.topAgree T.valid hx T.desc T.val
  rw [← hts] at hA
  have hS := hA.same
  have hni : EncodeValue.nodeIndex m' (EncodeTop.encArgs m type scratch sl c) = (descriptorAt m type).root := by
    show (descriptorAt m' type).nodeIndex ((descriptorAt m type).nodeAddr (descriptorAt m type).root) = _
    rw [Ssz.Proofs.Reference.Frame.nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  have hsr : EncodeValue.slotRef m' (EncodeTop.encArgs m type scratch sl c) =
      Ssz.Reference.topSlot (descriptorAt m type) value := T.slot
  have hD : EncodeValue.D m' (EncodeTop.encArgs m type scratch sl c) = descriptorAt m' type := rfl
  unfold EncodeValue.encodedLength
  rw [hni, hsr, hD, Ssz.Proofs.Reference.Frame.encodeWalk_frame hA, hwalk]

theorem bl_tgt {o0 : Nat} (h : Off o0) : BitVec.ofNat 64 (o0 + 200) + blO o0 = BitVec.ofNat 64 3632 := by
  rcases h with rfl | rfl <;> rfl

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

/-- The first call of `ssz_encode_value`: the measure pass. `bytes` are the walk's bytes and `ok` the
reference's verdict: on acceptance X0 is 0 and the cursor holds the length, else X0 is `RANGE`. -/
theorem call1 (hEnc : EncEqual) (h : Off o0) (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m)
    (big : ¬scratchSize m sc < (rootNode m t).scratch) {u : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e W) u) (so : SetOut o0 e.base e.state u)
    {out outN : Nat} (hoF : out + outN ≤ 2 ^ 64) (hon : 0 < outN)
    (hoW : ∀ p, Ssz.Layout.Within out outN p → W p) :
    ∃ bytes ok f evs, Ssz.Reference.encodeValue (descriptorAt m t) m (descriptorAt m t).root
        (Ssz.Reference.topSlot (descriptorAt m t) v) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes ∧
      Ssz.Reference.encodeWalk (descriptorAt m t) m (descriptorAt m t).root
        (Ssz.Reference.topSlot (descriptorAt m t) v) = bytes ∧
      Ssz.Reference.encodeWalkC (descriptorAt m t) m (descriptorAt m t).root
        (Ssz.Reference.topSlot (descriptorAt m t) v) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes ∧
      bytes.size ≤ 2 ^ 56 ∧
      Seg e.base e.sha (ret e) u f (mkEvent e.sha (.bl (blO o0)) u :: evs) ∧
      COut e R W (o0 + 200) (blO o0) (mB e) (encA m t sc e) u f evs ∧
      evs.length ≤ encSteps bytes.size ∧
      (ok = true → (f.readReg64 (.gpr 0#5)).toNat = Status.OK ∧
        HoldsU64 (fun p => f.mem.read8 p) (curN e.state) bytes.size) ∧
      (ok = false → (f.readReg64 (.gpr 0#5)).toNat = Status.RANGE) ∧
      (∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
        f.mem.read8 p = (memF e.base e.state).read8 p) := by
  have hmc : (fun p => u.mem.read8 p) = mB e := by funext p; rw [so.mem, memB_eq]
  obtain ⟨bytes, ok, hb, hwalk, hwc, _⟩ := EncodeTop.top_enc m t v L.tv.1 L.tv.2
  have hlt : bytes.size ≤ 2 ^ 56 := by
    have := L.ve; have := ‹bytes.size ≤ valueExtent m t v›; omega
  have T := EncodeTop.topCall_of L.tv.1 L.tv.2 L.sb.1 big (stack_setup L A big hoF hon hoW)
  have hw0 := ctxWrite_b L A big
  obtain ⟨e1, e2, e3, e4⟩ := EncodeTop.encodeTop_call T hb hwalk (cur_b L A big) (by omega)
    (fun h' => by rw [show sc + scrCtx = sc + 96 from rfl, hw0] at h'; cases h')
    (fun h' => by rw [show sc + scrCtx = sc + 96 from rfl, hw0] at h'; cases h')
  have hl0 := len_top T hwalk
  rw [← hmc] at e1 e2 e3 e4 hl0
  have hz : ctxZero (fun p => u.mem.read8 p) (sc + scrCtx) = e.base.toNat + 8400 := by
    rw [hmc]; exact ctxZero_b L A big
  have tgt : u.pc + blO o0 = e.base + BitVec.ofNat 64 3632 := by
    rw [so.pc, BitVec.add_assoc, bl_tgt h]
  obtain ⟨f, evs, sg, co⟩ := call_enc hEnc L A big c so.pc (by zp) (c200 h) tgt so.sp so.x0 so.x1 so.x2 so.x3 e1 hz
    e3 (fun p hp => by
      rcases e4 p hp with h' | ⟨h', _⟩
      · exact Or.inl h'
      · rw [hmc, show sc + scrCtx = sc + 96 from rfl, hw0] at h'; cases h')
  have rs := co.res
  have r2 := e2 _ _ rs
  have steps := callee_steps e1 hl0 co.steps
  have hcur : ok = true → HoldsU64 (fun p => f.mem.read8 p) (curN e.state) bytes.size := fun hk => by
    have := (r2.1 hk).2.1
    rw [Nat.zero_add] at this
    exact this
  rw [hmc] at co
  refine ⟨bytes, ok, f, evs, hb, hwalk, hwc, hlt, sg, co, steps, fun hk => ⟨(r2.1 hk).1, hcur hk⟩, r2.2,
    fun p hn hs => ?_⟩
  rw [co.kept p (fun hw => ?_) hs, so.mem, memB_eq]
  rcases hw with hw | ⟨hw, _⟩
  · exact hn hw
  · have : EncodeValue.writes (mB e) (encA m t sc e) = false := by
      unfold EncodeValue.writes; rw [show (encA m t sc e).ctx = sc + 96 from rfl, ctxWrite_b L A big]; rfl
    rw [this] at hw; cases hw

end

end Ssz.ARM64.ssz_serialize_size
