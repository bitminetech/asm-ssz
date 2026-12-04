import SszProofs.RISCV64.ssz_deserialize_size.Setup
import SszProofs.Reference.CallSiteEncodeLevels

/-! The callee `ssz_decode_value` at the call of `DE_TOP` in measure mode: its arguments,
its entry, its result as the walk's verdict, its footprint in the caller's terms and its
rank (at most 22 frames, so it runs within the bound `4384 − 160 = 4224`). -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.Contract.L0 (sharedReads)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup deSlot topArgs Verdict)

local notation "ofN" => BitVec.ofNat 64

/-- The callee's arguments (the `room` is not used in measure mode: 0). -/
def calleeA (m : Bytes) (a : Args) (P : Pub) : Ssz.Contract.DecodeValue.Args :=
  topArgs m a.type (a.scratch + 96) (slN P) (slN P + 32) 0

/-- The callee's bound: 22 frames. -/
def cBound : Nat := 4224

/-- The callee in the caller's terms. -/
structure CalleeFacts (m : Bytes) (a : Args) (P : Pub) (mc : Bytes) : Prop where
  entry : Ssz.Contract.DecodeValue.entry mc (calleeA m a P)
  result : ∀ status m'', Ssz.Contract.DecodeValue.result mc (calleeA m a P) status m'' →
    Verdict (Ssz.Reference.decWalk (descriptorAt m a.type) m (startOf m a + countOf m a)
        (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
        (deSlot (descriptorAt m a.type) 0) (countOf m a)
        (Ssz.Proofs.Reference.CallSite.DecodeTop.deState (descriptorAt m a.type) 0 (startOf m a))) status m''
      (slN P + 32) (Ssz.Contract.DecodeValue.writes mc (calleeA m a P) = true)
      (Ssz.Reference.decodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
        (deSlot (descriptorAt m a.type) 0) (countOf m a) (startOf m a) (u64At mc (slN P + 40))
        (startOf m a + countOf m a))
  reads : ∀ p, Ssz.Contract.DecodeValue.readable mc (calleeA m a P) p →
    sharedReads mc (a.scratch + 96) a.type p ∨ Within (slN P) 32 p ∨ Within (slN P + 32) 16 p ∨
      Within (startOf m a) (countOf m a) p
  writes : ∀ p, Ssz.Contract.DecodeValue.writable mc (calleeA m a P) p → Within (slN P + 32) 16 p
  rank : ssz_decode_value.frameBytes * ssz_decode_value.rank mc (calleeA m a P) ≤ cBound

theorem callee {m mc : Bytes} {a : Args} {P : Pub}
    (S : TopSetup m mc a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a) 0 (u64At mc (slN P + 40)))
    (hw0 : ctxWrite mc (a.scratch + 96) = 0) : CalleeFacts m a P mc := by
  obtain ⟨he, hr, hrd, hwr⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.top_measure S hw0 S.bounds.2.2 0
  refine ⟨he, hr, hrd, hwr, ?_⟩
  obtain ⟨hS, hi, hsl, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.top_nums (room := 0) S
  have hl : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (Ssz.Contract.DecodeValue.D mc (calleeA m a P))
      (Ssz.Contract.DecodeValue.nodeIndex mc (calleeA m a P)) ≤ Builder.maxLevels :=
    (Ssz.Proofs.Reference.CallSite.EncodeLevels.dec_levels he).2
  have hj : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := S.valid.2.2.2.2.2.2.2.1
  have hnr : Ssz.Reference.nodeRec (Ssz.Contract.DecodeValue.D mc (calleeA m a P))
      (Ssz.Contract.DecodeValue.nodeIndex mc (calleeA m a P)) =
      Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root := by
    have h1 : (Ssz.Contract.DecodeValue.D mc (calleeA m a P)).node?
        (Ssz.Contract.DecodeValue.nodeIndex mc (calleeA m a P)) =
        some (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root) := by
      unfold calleeA; rw [hi]
      show (descriptorAt mc a.type).node? _ = _
      rw [hS.node, Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hj]
    have h2 := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt (D := Ssz.Contract.DecodeValue.D mc (calleeA m a P))
      (i := Ssz.Contract.DecodeValue.nodeIndex mc (calleeA m a P)) (by
        unfold Ssz.Contract.DecodeValue.D calleeA; rw [hi]
        show (descriptorAt m a.type).root < (descriptorAt mc a.type).nodesCount
        rw [hS.nodesCount]; exact hj)
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  have hx : Ssz.Proofs.Reference.CallSite.DecodeBounds.extra (Ssz.Contract.DecodeValue.D mc (calleeA m a P))
      (Ssz.Contract.DecodeValue.nodeIndex mc (calleeA m a P)) (Ssz.Contract.DecodeValue.slotRef mc (calleeA m a P)) = 0 := by
    unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
    rw [if_neg]
    intro ⟨h1, h2, _⟩
    rw [hnr] at h2
    unfold calleeA at h1; rw [hsl] at h1
    unfold deSlot at h1
    rw [if_neg (by intro h; exact h h2)] at h1
    exact absurd h1 (by decide)
  unfold ssz_decode_value.rank Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank
  rw [hx]
  unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.frames ssz_decode_value.frameBytes cBound
  have hm : Builder.maxLevels = 12 := rfl
  omega

end Ssz.RISCV64.ssz_deserialize_size
