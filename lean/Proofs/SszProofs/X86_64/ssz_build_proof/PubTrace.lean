import SszProofs.X86_64.ssz_build_proof.PubCallV

/-! `publicTrace` of `ssz_build_proof` (x86-64) from the one open piece, the level loop
(`LevelsPair`): every other piece is proved (`Pr.head`, `Pr.ctx`, `Pr.top`, `Pr.seg0`, `Pr.seg1`,
the exits and `Pieces.pair99`).

Open: `∀ pr P f, LevelsPair e₁ e₂ m₁ m₂ a P f` (see `PubPieces.lean`). Done for it so far: the mixin turn
(`PubMix.lean`), the tree loop pieces (`PubTree.lean`), label 38 (`PubSeg38.lean`), label 31, the block after the child
call. Blocked on `SubLvEq` (`PubSubLv.lean`): `ssz_subtree_root` is called several times on one `Level` and
its walk fields after a call are not pinned by its contract; see the handoff. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference

/-- **`ssz_build_proof` on x86-64: public trace**, from the level loop of both runs. -/
theorem publicTrace_of_levels
    (L : ∀ {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}, Pr e₁ e₂ m₁ m₂ a → ∀ P f, LevelsPair e₁ e₂ m₁ m₂ a P f) :
    spec.PublicTrace machine :=
  publicTrace_of ⟨fun pr => pr.head, fun pr => pr.ctx, fun pr P => pr.top P, L, fun pr => pr.seg0,
    fun pr => pr.seg1⟩

end Ssz.X86_64.ssz_build_proof
