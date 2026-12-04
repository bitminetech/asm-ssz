import SszProofs.X86_64.ssz_encode_value.Delim3

/-! A `BitList` part from offset 0xf0 to label 90. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem bits_run {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (k6 : (nd m a).kind = kindBitList)
    (P : AtP e m a u 248 r b) :
    ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (W0 m a) ∧ n ≤ 25 + (W0 m a).size := by
  obtain ⟨tr1, t1, p1, hb1, pc1, rdi1, rcx1, fl1, out1⟩ := h.bits_copy hrb k6 P
  have hw := h.w0_bits hrb k6
  set o := ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8) with ho
  have os : o.size = (partCount m r + 7) / 8 := by
    rw [ho, ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add]
  have dl := Ssz.Proofs.Reference.CallSite.EncodeChild.delim_size o (partCount m r)
  rw [← hw] at dl
  have Dl : AtDelim e m a t1 o (partCount m r) := ⟨hb1, pc1, by rw [os]; exact rdi1, rcx1, fl1, out1⟩
  have hn1 : (6 + if writes m a then (partCount m r + 7) / 8 + 7 else 5) ≤ 13 + (W0 m a).size := by
    split <;> omega
  by_cases hc : partCount m r % 8 = 0
  · obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := h.delim_zero hw hc Dl
    exact ⟨_, _, _, p1.append p2, d2, by omega⟩
  · obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := h.delim_bit hw hc (by omega) Dl
    exact ⟨_, _, _, p1.append p2, d2, by omega⟩

end Setup

end Ssz.X86_64.ssz_encode_value
