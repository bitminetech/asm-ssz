import SszProofs.RISCV64.ssz_serialize.Setup

/-! The callee `ssz_encode_value` at the call: its arguments, its contract entry at the
call memory, its result, and its readable and writable bytes in the caller's terms
(`CallSite.EncodeTop.topCall_of`, `encodeTop_call`). -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.EncodeTop (encArgs topCall_of encodeTop_call)

local notation "ofN" => BitVec.ofNat 64

/-- The callee's arguments. -/
def calleeA (m : Bytes) (a : Args) (P : Pub) : Ssz.Contract.EncodeValue.Args :=
  encArgs m a.type a.scratch (slN P) (slN P + 32)

/-- The callee's `encodedLength` at a top call is the length of the walk's bytes. -/
theorem encLen_top {m m' : Bytes} {type value scratch sl c : Nat} {bytes : ByteArray}
    (T : Ssz.Proofs.Reference.CallSite.EncodeTop.TopCall m m' type value scratch sl c)
    (hwalk : Ssz.Reference.encodeWalk (descriptorAt m type) m (descriptorAt m type).root
      (Ssz.Reference.topSlot (descriptorAt m type) value) = bytes) :
    Ssz.Contract.EncodeValue.encodedLength m' (encArgs m type scratch sl c) = bytes.size := by
  obtain ⟨x, hx⟩ := T.valOk
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := T.valid.2.2.2.2.2.2.2.1
  have hts := Ssz.Proofs.Reference.CallSite.EncodeTop.topSlot_eq m type value hr
  have hA := Ssz.Proofs.Reference.Frame.topAgree T.valid hx T.desc T.val
  rw [← hts] at hA
  have hS := hA.same
  have hni : Ssz.Contract.EncodeValue.nodeIndex m' (encArgs m type scratch sl c) = (descriptorAt m type).root := by
    show (descriptorAt m' type).nodeIndex ((descriptorAt m type).nodeAddr (descriptorAt m type).root) = _
    rw [Ssz.Proofs.Reference.Frame.nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.EncodeValue.slotRef m' (encArgs m type scratch sl c) =
      Ssz.Reference.topSlot (descriptorAt m type) value := T.slot
  have hD : Ssz.Contract.EncodeValue.D m' (encArgs m type scratch sl c) = descriptorAt m' type := rfl
  unfold Ssz.Contract.EncodeValue.encodedLength
  rw [hni, hsr, hD, Ssz.Proofs.Reference.Frame.encodeWalk_frame hA, hwalk]

/-- The callee's encoding of the caller's value: `bytes` are the walk's bytes and `ok` the
reference's verdict (the bytes, or the refusal `RANGE`). -/
structure CalleeFacts (m : Bytes) (a : Args) (P : Pub) (mc : Bytes) (bytes : ByteArray) (ok : Bool) : Prop where
  enc : Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
    (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes
  walk : Ssz.Reference.encodeWalkC (descriptorAt m a.type) m (descriptorAt m a.type).root
    (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes
  walkB : Ssz.Reference.encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
    (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = bytes
  lt : bytes.size ≤ 2 ^ 56
  len : Ssz.Contract.EncodeValue.encodedLength mc (calleeA m a P) = bytes.size
  entry : Ssz.Contract.EncodeValue.entry mc (calleeA m a P)
  result : ∀ st m'', Ssz.Contract.EncodeValue.result mc (calleeA m a P) st m'' →
    (ok = true → st = Status.OK ∧ HoldsU64 m'' (slN P + 32) bytes.size) ∧ (ok = false → st = Status.RANGE)
  reads : ∀ p, Ssz.Contract.EncodeValue.readable mc (calleeA m a P) p →
    descriptorBytes m a.type p ∨ valueBytes m a.type a.value p ∨ Within (a.scratch + scrSha) 152 p ∨
      Within (ctxZero mc (a.scratch + scrCtx)) (65 * 32) p ∨ Within (slN P) 32 p ∨ Within (slN P + 32) 16 p
  writes : ∀ p, Ssz.Contract.EncodeValue.writable mc (calleeA m a P) p → Within (slN P + 32) 8 p

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

theorem callee (hp : P.nScr ≤ P.scr) : ∃ bytes ok, CalleeFacts m a P (mcOf base e a P) bytes ok := by
  have ent := g.ent
  have V := pubv g
  have hv := ent.1.1
  have big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch := by
    have : (rootNode m a.type).scratch = nScr m a := by
      have hr := hv.2.2.2.2.2.2.2.1
      unfold rootNode; simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl
    rw [this]; unfold scratchSize; have := V.2.2.2.2.1; have := V.2.2.2.2.2.1; unfold scr at *; omega
  have S := setup g W hp
  have T := topCall_of hv ent.1.2 ent.2.1.1 big S
  obtain ⟨bytes, ok, hb, hwalk, hwc, hext⟩ := Ssz.Proofs.Reference.CallSite.EncodeTop.top_enc m a.type a.value hv ent.1.2
  have hend := ent.2.2.2.2.2.2.2.2.2
  have hlt : bytes.size ≤ 2 ^ 56 := by omega
  have hc : HoldsU64 (mcOf base e a P) (slN P + 32) 0 := by
    refine ⟨by decide, ?_⟩
    have : slN P + 32 = (P.sp - ofN 112).toNat := by
      have h1 := slN_eq g W; have := spBig W; rw [h1]; bv_omega
    rw [this]; exact w_cur W
  have hw0 : ctxWrite (mcOf base e a P) (a.scratch + scrCtx) = 0 := by
    unfold ctxWrite scrCtx; rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact w_write W
  have hlen : Ssz.Contract.EncodeValue.encodedLength (mcOf base e a P) (calleeA m a P) = bytes.size :=
    encLen_top T hwalk
  obtain ⟨e1, e2, e3, e4⟩ := encodeTop_call T hb hwalk hc (by omega) (fun h => by rw [hw0] at h; cases h)
    (fun h => by rw [hw0] at h; cases h)
  refine ⟨bytes, ok, hb, hwc, hwalk, hlt, hlen, e1, fun st m'' h => ?_, e3, fun p hp => ?_⟩
  · have := e2 st m'' h
    rw [Nat.zero_add] at this
    exact ⟨fun hk => ⟨(this.1 hk).1, (this.1 hk).2.1⟩, this.2⟩
  · rcases e4 p hp with h | ⟨h, _⟩
    · exact h
    · rw [hw0] at h; cases h

end

end Ssz.RISCV64.ssz_serialize
