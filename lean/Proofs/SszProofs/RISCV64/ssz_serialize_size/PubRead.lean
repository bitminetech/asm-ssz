import SszProofs.RISCV64.ssz_encode_value.Spec
import SszProofs.RISCV64.ssz_encode_value.CallRun
import SszProofs.Reference.CallSiteEncodeTop

/-! For the public trace of the L2 callers of `ssz_encode_value`: the bytes that fix the
callee's trace (`pubRead`) at a top call lie in the caller's descriptor, the first three
`Ctx` words, the first three slot words, `cursor.out` and the caller's value; and a word
that holds the same number in two memories has the same bytes there. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.Contract.L0
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.EncodeTop (TopCall encArgs topSlot_eq)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

/-- The callee's trace bytes at a top call. -/
theorem pubRead_top {m m' : Crypto.Baseline.Memory} {type value scratch sl c : Nat}
    (hs : TopCall m m' type value scratch sl c) (p : Crypto.Baseline.Address)
    (hp : ssz_encode_value.pubRead m' (encArgs m type scratch sl c) p) :
    descriptorBytes m type p ∨ Within (scratch + scrCtx) 24 p ∨ Within sl 24 p ∨ Within c 8 p ∨
      valueBytes m type value p := by
  obtain ⟨x, hx⟩ := hs.valOk
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := hs.valid.2.2.2.2.2.2.2.1
  have hts := topSlot_eq m type value hr
  have hA := topAgree hs.valid hx hs.desc hs.val
  rw [← hts] at hA
  have hS := hA.same
  have hspan : slotSpan (descriptorAt m' type) m' (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
      valueBytes m type value := by
    rw [hA.slotSame.span, hts]; exact topSpan_eq m type value hr
  have hni : Ssz.Contract.EncodeValue.nodeIndex m' (encArgs m type scratch sl c) = (descriptorAt m type).root := by
    show (descriptorAt m' type).nodeIndex ((descriptorAt m type).nodeAddr (descriptorAt m type).root) = _
    rw [nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.EncodeValue.slotRef m' (encArgs m type scratch sl c) = topSlot (descriptorAt m type) value :=
    hs.slot
  rcases hp with h | h | h | h | h
  · left
    show Within type (descriptorAt m type).size p
    have h' : Within type (descriptorAt m' type).size p := h
    rwa [hS.size] at h'
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · right; right; right; right
    have h' : slotSpan (descriptorAt m' type) m' (Ssz.Contract.EncodeValue.nodeIndex m' (encArgs m type scratch sl c))
      (Ssz.Contract.EncodeValue.slotRef m' (encArgs m type scratch sl c)) p := h
    rw [hni, hsr, hspan] at h'
    exact h'

/-- Two memories whose word at `x` holds the same number agree on its bytes. -/
theorem word_bytes {M1 M2 : Memory} {x v : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h1 : u64At (fun p => M1.read8 p) x = v) (h2 : u64At (fun p => M2.read8 p) x = v) :
    ∀ p : Crypto.Baseline.Address, Within x 8 p → M1.read8 p = M2.read8 p := by
  intro p hp
  unfold Within at hp
  have e1 := Ssz.RISCV64.ssz_encode_value.read64_of_u64 h1
  have e2 := Ssz.RISCV64.ssz_encode_value.read64_of_u64 h2
  have hpe : p = ofN x + ofN (p.toNat - x) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hpe]
  exact Ssz.RISCV64.ssz_encode_value.bytes_of_read64 (e1.trans e2.symm) (by omega)

end Ssz.RISCV64.ssz_serialize_size
