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

/-- The length of the encoding of the caller's value (0 when the reference refuses). -/
def encLen (m : Bytes) (t v : Nat) : Nat :=
  match Ssz.Reference.encodeValue (descriptorAt m t) m (descriptorAt m t).root
      (Ssz.Reference.topSlot (descriptorAt m t) v) with
  | .ok b => b.size
  | .error _ => 0

/-- The step bound of one call of `ssz_encode_value` on an encoding of `n` bytes. -/
def encSteps (n : Nat) : Nat := 128 * (2 * 12 * n + 1)

theorem encLen_eq {m : Bytes} {t v : Nat} {bytes : ByteArray}
    (hb : Ssz.Reference.encodeValue (descriptorAt m t) m (descriptorAt m t).root
      (Ssz.Reference.topSlot (descriptorAt m t) v) = .ok bytes) : encLen m t v = bytes.size := by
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

/-- The encoded length at a call, from the callee's result and the caller's terms. -/
theorem len_of_res {mc mf : Bytes} {ac : EncodeValue.Args} {st n : Nat}
    (r : EncodeValue.result mc ac st mf) (hc : HoldsU64 mf ac.cursor (EncodeValue.out mc ac + n)) :
    EncodeValue.encodedLength mc ac = n := by
  unfold EncodeValue.result at r
  obtain ⟨bs, hbs, _, hu, _⟩ := r
  have e1 := hu.2; have e2 := hc.2
  have e3 : EncodeValue.encodedLength mc ac = bs.size := by unfold EncodeValue.encodedLength; rw [hbs]
  omega

theorem bl_tgt {o0 : Nat} (h : Off o0) : BitVec.ofNat 64 (o0 + 200) + blO o0 = BitVec.ofNat 64 0 := by
  rcases h with rfl | rfl <;> rfl

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

/-- The first call of `ssz_encode_value`: the measure pass. -/
theorem call1 (h : Off o0) (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m)
    (big : ¬scratchSize m sc < (rootNode m t).scratch) {u : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e W) u) (so : SetOut o0 e.base e.state u)
    {out outN : Nat} (hoF : out + outN ≤ 2 ^ 64) (hon : 0 < outN)
    (hoW : ∀ p, Ssz.Layout.Within out outN p → W p) :
    ∃ bytes f evs, Ssz.Reference.encodeValue (descriptorAt m t) m (descriptorAt m t).root
        (Ssz.Reference.topSlot (descriptorAt m t) v) = .ok bytes ∧ bytes.size < 2 ^ 32 ∧
      Seg e.base e.sha (ret e) u f (mkEvent e.sha (.bl (blO o0)) u :: evs) ∧
      COut e R W (o0 + 200) (blO o0) (mB e) (encA m t sc e) u f evs ∧
      evs.length ≤ encSteps bytes.size ∧
      HoldsU64 (fun p => f.mem.read8 p) (curN e.state) bytes.size ∧
      (∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
        f.mem.read8 p = (memF e.base e.state).read8 p) := by
  have hmc : (fun p => u.mem.read8 p) = mB e := by funext p; rw [so.mem, memB_eq]
  obtain ⟨bytes, hb, hlt⟩ := EncodeTop.top_bytes m t v L.tv.1 L.ef
  have T := EncodeTop.topCall_of L.tv.1 L.tv.2 L.sb.1 big (stack_setup L A big hoF hon hoW)
  have hw0 := ctxWrite_b L A big
  obtain ⟨e1, e2, e3, e4⟩ := EncodeTop.encodeTop_call T hb hlt (cur_b L A big) (by omega)
    (fun h' => by rw [show sc + scrCtx = sc + 96 from rfl, hw0] at h'; cases h')
  rw [← hmc] at e1 e2 e3 e4
  have hz : ctxZero (fun p => u.mem.read8 p) (sc + scrCtx) = e.base.toNat + 8336 := by
    rw [hmc]; exact ctxZero_b L A big
  have tgt : u.pc + blO o0 = e.base + BitVec.ofNat 64 0 := by
    rw [so.pc, BitVec.add_assoc, bl_tgt h]
  obtain ⟨f, evs, sg, co⟩ := call_enc L A big c so.pc (by zp) (c200 h) tgt so.sp so.x0 so.x1 so.x2 so.x3 e1 hz
    e3 (fun p hp => by
      rcases e4 p hp with h' | ⟨h', _⟩
      · exact Or.inl h'
      · rw [hmc, show sc + scrCtx = sc + 96 from rfl, hw0] at h'; cases h')
  obtain ⟨st, rs⟩ := co.res
  obtain ⟨_, hcur, _⟩ := e2 st _ rs
  rw [Nat.zero_add] at hcur
  have hl : EncodeValue.encodedLength (fun p => u.mem.read8 p) (encA m t sc e) = bytes.size := by
    apply len_of_res rs
    have ho : EncodeValue.out (fun p => u.mem.read8 p) (encA m t sc e) = 0 := by
      rw [hmc]; exact (cur_b L A big).2
    rw [ho, Nat.zero_add]; exact hcur
  have steps := callee_steps e1 hl co.steps
  rw [hmc] at co
  refine ⟨bytes, f, evs, hb, hlt, sg, co, steps, hcur, fun p hn hs => ?_⟩
  rw [co.kept p (fun hw => ?_) hs, so.mem, memB_eq]
  rcases hw with hw | ⟨hw, _⟩
  · exact hn hw
  · have : EncodeValue.writes (mB e) (encA m t sc e) = false := by
      unfold EncodeValue.writes; rw [show (encA m t sc e).ctx = sc + 96 from rfl, ctxWrite_b L A big]; rfl
    rw [this] at hw; cases hw

end

end Ssz.ARM64.ssz_serialize_size
