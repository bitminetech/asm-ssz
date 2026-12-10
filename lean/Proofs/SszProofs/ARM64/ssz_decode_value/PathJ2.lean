import SszProofs.ARM64.ssz_decode_value.PathJ1

/-!
Group (b), label 35 (7108 to 7272), the walk side: the state `bitSt` of an accepted `BitList`
part, its stores, and the walk of the part after the delimiter byte (`LIMIT` or accepted).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Layout (u64At byteAt bytesAt roundUp8)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec partRefWrite)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt step_part)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk state of an accepted `BitList` part with delimiter bit `d` and `data` data bytes. -/
def bitSt (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (d data : Nat) : DState :=
  let c := stp.next
  let st1 := ({ stp with pos := stp.pos + scope m a }.store (partRefWrite r c b (d + 8 * (scope m a - 1)))).store
    (c, bytesAt m stp.pos data)
  let st2 := if d = 0 then st1 else st1.store
    (c + data - 1, ⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩)
  { st2 with next := c + roundUp8 data }

/-- The cleared delimiter byte store. -/
def clrW (m : Bytes) (stp : DState) (d data : Nat) : Nat × ByteArray :=
  (stp.next + data - 1, ⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩)

theorem bitSt_writes (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (d data : Nat) (h : stp.writes = []) :
    (bitSt m a r b stp d data).writes =
      [] ++ [partRefWrite r stp.next b (d + 8 * (scope m a - 1))] ++ [(stp.next, bytesAt m stp.pos data)] ++
        (if d = 0 then [] else [clrW m stp d data]) := by
  simp only [bitSt, Ssz.Reference.DState.store, h, clrW]
  split <;> simp

theorem bitSt_pos (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (d data : Nat) :
    (bitSt m a r b stp d data).pos = stp.pos + scope m a := by
  simp only [bitSt, Ssz.Reference.DState.store]
  split <;> rfl

theorem bitSt_next (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (d data : Nat) :
    (bitSt m a r b stp d data).next = stp.next + roundUp8 data := by
  simp only [bitSt, Ssz.Reference.DState.store]

section
variable {m : Bytes} {a : Args}

theorem bits_part_ok {r b : Nat} {stp : DState}
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindBitList)
    (htr : ¬ endAddr m a < stp.pos + scope m a) (h0 : scope m a ≠ 0)
    (hl0 : ¬ (byteAt m (stp.pos + scope m a - 1)).toNat = 0)
    (hlim : ¬ (nd m a).length < Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1)) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bitSt m a r b stp (Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat)
        ((Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1) + 7) / 8))) := by
  rw [bits_part hp hk]
  unfold decBitList
  rw [if_neg htr, if_neg h0]
  dsimp only
  rw [if_neg hl0, if_neg hlim]
  rfl

theorem bits_part_lim {r b : Nat} {stp : DState}
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindBitList)
    (htr : ¬ endAddr m a < stp.pos + scope m a) (h0 : scope m a ≠ 0)
    (hl0 : ¬ (byteAt m (stp.pos + scope m a - 1)).toNat = 0)
    (hlim : (nd m a).length < Nat.log2 (byteAt m (stp.pos + scope m a - 1)).toNat + 8 * (scope m a - 1)) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.error Ssz.Status.LIMIT) := by
  rw [bits_part hp hk]
  unfold decBitList
  rw [if_neg htr, if_neg h0]
  dsimp only
  rw [if_neg hl0, if_pos hlim]

end

end Ssz.ARM64.ssz_decode_value
