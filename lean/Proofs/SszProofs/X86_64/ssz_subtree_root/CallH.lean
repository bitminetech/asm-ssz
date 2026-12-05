import SszProofs.X86_64.ssz_subtree_root.Start2
import SszProofs.X86_64.ssz_level_root.CallHRun2
import SszProofs.X86_64.MerkleRecCall
import SszProofs.X86_64.ssz_level_leaf.CallRAdm

/-! A `call` of `ssz_hash_pair` in the loops of `ssz_subtree_root` (offsets 0x11f, 0x1af,
0x1d2) through `ssz_hash_pair.equal`: from a `Core` state with RDI = ctx, RSI = `left`,
RDX = `right`, RCX = `h`, to the instruction after the `call`, with `h` the hash of the two
nodes and every other byte off the stack and off the `sha` input kept. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The step bound of `ssz_hash_pair`. -/
abbrev hpSteps : Nat := 38 + Crypto.X86_64.callSteps 64

theorem target_hp (link : Link) (j : Nat) (d : Val)
    (h : BitVec.ofNat 64 (st.offset + j) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 hash_pair.offset) :
    pcAt link j + BitVec.ofNat 64 5 + d = link.base + BitVec.ofNat 64 hash_pair.offset := by
  unfold pcAt pcOf; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The shared bytes the hash calls and the leaf calls need, agreeing with the entry memory. -/
theorem l0agree {M : Mem} (keep : ∀ p, ¬stack e p → ¬writable m a p → M.read p = m p) :
    L0Agree m (fun p => M.read p) a.ctx a.desc := by
  obtain ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wS, oS, lS, _, _, _, cA, _, zA, _⟩ := h.entry
  have cf := h.ctxFits
  have shaS := hx.2.2.2.2.2.1
  have zf := h.zeroFits
  have nw : ∀ p, sharedReads m a.ctx a.desc p → ¬shaInput m a.ctx p → ¬writable m a p := by
    intro p hp ns w
    rcases w with w | w | w | w
    · exact ssz_level_leaf.shared_not oS hp w
    · exact ssz_level_leaf.shared_not wS hp w
    · have w' : Within a.level 96 p := by unfold walkBytes Within at w; unfold Within; omega
      exact ssz_level_leaf.shared_not lS hp w'
    · exact ns w
  have ok : ∀ p, sharedReads m a.ctx a.desc p → ¬shaInput m a.ctx p → M.read p = m p := fun p hp ns =>
    keep p (h.readable_not_stack (Or.inl hp)) (nw p hp ns)
  unfold Apart at cA zA
  refine ⟨fun p hp => ok p (Or.inl hp) (h.sha.1 p hp), fun i hi => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · have hw : Within a.ctx 64 (addr (a.ctx + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    exact ok _ (Or.inr (Or.inl hw)) (by unfold shaInput Within; rw [toNat_ofNat_lt (by omega)]; omega)
  · have sf : ctxSha m a.ctx + 88 ≤ 2 ^ 64 := shaS.2.1
    have hw : Within (ctxSha m a.ctx) 88 (addr (ctxSha m a.ctx + i)) := by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    exact ok _ (Or.inr (Or.inr (Or.inl hw))) (by unfold shaInput Within; rw [toNat_ofNat_lt (by omega)]; omega)
  · refine ok p (Or.inr (Or.inr (Or.inr hp))) ?_
    unfold shaInput Within; unfold Within at hp; omega

end Setup

end Ssz.X86_64.ssz_subtree_root
