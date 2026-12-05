import SszProofs.Reference.CallSiteHashTreeRoot2

/-!
`HashTreeRootCall.Setup` carries over to a memory that agrees on the caller's
readable bytes and on the shared reads of the `Ctx` (`setup_frame`).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Crypto.Baseline Ssz.Layout Ssz.Contract.L0 Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite

theorem setup_frame {m mc m2 : Memory} {a : Ssz.Contract.HashTreeRoot.Args} {slot : Nat}
    (hs : HashTreeRootCall.Setup m mc a slot) (hv : DescriptorValid m a.type)
    (h2 : AgreeOn (fun p => Ssz.Contract.HashTreeRoot.readable m a p ∨
      sharedReads mc (HashTreeRootCall.ctxOf a) a.type p) mc m2) :
    HashTreeRootCall.Setup m m2 a slot := by
  have hv' : DescriptorValid mc a.type := descriptorValid_frame hv (hs.agree.mono fun p hp => Or.inl hp)
  have hS : AgreeOn (sharedReads mc (HashTreeRootCall.ctxOf a) a.type) mc m2 := h2.mono fun p hp => Or.inr hp
  have hc : SameBytes mc m2 (HashTreeRootCall.ctxOf a) 64 :=
    sameBytes_of_agree (hS.mono fun p hp => Or.inr (Or.inl hp)) hs.ctx.2.1
  obtain ⟨_, _, _, _, e5, e6⟩ := ctx_fields_frame hc
  refine ⟨fun p hp => (h2 p (Or.inl hp)).trans (hs.agree p hp), ctxFor_frame hv' hs.ctx hS, ?_, ?_, ?_,
    hs.slot8, hs.slotFits, hs.slotScratch⟩
  · rw [e5]; exact hs.sha
  · rw [e6]; exact hs.zeroScratch
  · rw [e6]; exact hs.zeroRoot

theorem zero_frame {m mc m2 : Memory} {a : Ssz.Contract.HashTreeRoot.Args} {slot : Nat}
    (hs : HashTreeRootCall.Setup m mc a slot)
    (h2 : AgreeOn (fun p => Ssz.Contract.HashTreeRoot.readable m a p ∨
      sharedReads mc (HashTreeRootCall.ctxOf a) a.type p) mc m2) :
    ctxZero m2 (HashTreeRootCall.ctxOf a) = ctxZero mc (HashTreeRootCall.ctxOf a) := by
  have hc : SameBytes mc m2 (HashTreeRootCall.ctxOf a) 64 :=
    sameBytes_of_agree (h2.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hs.ctx.2.1
  exact (ctx_fields_frame hc).2.2.2.2.2

end Ssz.ARM64.ssz_hash_tree_root
