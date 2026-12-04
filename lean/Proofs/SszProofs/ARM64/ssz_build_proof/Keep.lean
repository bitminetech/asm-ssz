import SszProofs.Reference.CallSiteBuildProof4

/-!
`ssz_build_proof`: the call setup is kept through both passes. Every call of the function
(`ssz_value_level`, `ssz_subtree_root`, `ssz_child_level`) needs `BuildProofCall.Setup m M a`
at its call memory `M`. `setup_keep`: the setup holds at `M'` when `M'` agrees with `M` on
`SetKeep`: the caller's readable bytes, the `sha` header (`scratch + 8`, 24 bytes), the
`Ctx` (`scratch + 96`, 64 bytes) and the zero roots. The `sha` input bytes, which
`ssz_subtree_root` writes, may change.
-/

namespace Ssz.ARM64.ssz_build_proof

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.BuildProofCall

/-- The bytes every call setup reads: the readable bytes, the `sha` header, the `Ctx`,
the zero roots at `z`. -/
def SetKeep (m : Memory) (a : BArgs) (z : Nat) (p : Address) : Prop :=
  Ssz.Contract.BuildProof.readable m a p ∨ Within (a.scratch + scrSha) 24 p ∨ Within (ctxOf a) 64 p ∨
    Within z (65 * 32) p

theorem setup_keep {m M M' : Memory} {a : BArgs} (he : Ssz.Contract.BuildProof.entry m a) (hs : Setup m M a)
    (ha : AgreeOn (SetKeep m a (ctxZero M (ctxOf a))) M M') :
    Setup m M' a ∧ ctxZero M' (ctxOf a) = ctxZero M (ctxOf a) := by
  have F := facts he hs
  have hvM := F.context.1
  have hdA : AgreeOn (descriptorBytes M a.type) M M' := ha.mono fun p hp => by
    left; left; rw [F.descBytes] at hp; exact hp
  have hD := descSame_of_agree hvM hdA
  obtain ⟨h8, hf, hn, hfl, hsha, hz, hw⟩ := hs.ctx
  have hsb : SameBytes M M' (ctxOf a) 64 :=
    sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hf
  obtain ⟨e1, e2, e3, _, e5, e6⟩ := ctx_fields_frame hsb
  have hsh := hs.sha
  have shaH : ShaList M' (ctxSha M' (ctxOf a)) := by
    rw [e5, hsh]
    rw [hsh] at hsha
    obtain ⟨s8, sf, s0, s1, s2⟩ := hsha
    have hb : SameBytes M M' (a.scratch + scrSha) 24 :=
      sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) (by unfold Fits at sf; omega)
    refine ⟨s8, sf, ?_, ?_, ?_⟩
    · rw [u64At_same (sb_sub hb (Nat.le_refl _) (by omega))]; exact s0
    · rw [u64_in hb 8 (by omega)]; exact s1
    · rw [u64_in hb 16 (by omega)]; exact s2
  have ctxM : CtxFor M' (ctxOf a) a.type := by
    refine ⟨h8, hf, ?_, ?_, shaH, ?_, ?_⟩
    · rw [e1, hD.nodesOffset]; exact hn
    · rw [e2, hD.fieldsOffset]; exact hfl
    · rw [e6]; exact zeroTable_frame hz (ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp)))
    · rw [e3]; exact hw
  refine ⟨⟨fun p hp => ?_, ctxM, by rw [e5]; exact hsh, by rw [e6]; exact hs.zeroScratch,
    by rw [e6]; exact hs.zeroBranch⟩, e6⟩
  rw [ha p (Or.inl hp)]; exact hs.agree p hp

end Ssz.ARM64.ssz_build_proof
