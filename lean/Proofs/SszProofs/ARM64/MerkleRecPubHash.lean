import SszProofs.ARM64.MerkleRecPub
import SszProofs.ARM64.ssz_hash_pair.Call

/-!
Two calls of `ssz_hash_pair` with the same placement, SP and arguments and the same
`ctx.sha` pointer (`bufOf`) have walks with `SameEv`: their asm-ssz events are
`bodyTrace` and `tailTrace` of these values, and their `crypto_sha256` events are
6264 in both.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract

theorem SameEv.cons2 {sha : BitVec 64} {ev₁ ev₂ : Event} {a b : List Event} (he : ev₁ = ev₂)
    (h : SameEv sha a b) : SameEv sha (ev₁ :: a) (ev₂ :: b) := by
  subst he; exact SameEv.cons ev₁ h

theorem hash_same {e₁ e₂ : Env} {mh₁ mh₂ : Bytes} {ha : Ssz.Contract.HashPair.Args}
    (he₁ : Ssz.Contract.HashPair.entry mh₁ ha) (he₂ : Ssz.Contract.HashPair.entry mh₂ ha)
    (A₁ : ssz_hash_pair.Adm e₁ mh₁ ha) (A₂ : ssz_hash_pair.Adm e₂ mh₂ ha)
    (hb : e₁.base = e₂.base) (hs : e₁.sha = e₂.sha) (hsp : e₁.state.sp = e₂.state.sp)
    (hbuf : ssz_hash_pair.bufOf mh₁ ha = ssz_hash_pair.bufOf mh₂ ha)
    {g₁ g₂ : State} {evs₁ evs₂ : List Event}
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state g₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state g₂ evs₂) :
    SameEv e₁.sha evs₁ evs₂ := by
  obtain ⟨t₁, s₁, wk₁, len₁, in₁, -⟩ := ssz_hash_pair.call he₁ A₁
  obtain ⟨t₂, s₂, wk₂, len₂, in₂, -⟩ := ssz_hash_pair.call he₂ A₂
  obtain ⟨-, rfl⟩ := w₁.unique wk₁.1
  obtain ⟨-, rfl⟩ := w₂.unique wk₂.1
  have hB : ssz_hash_pair.bodyTrace e₁.base e₁.sha e₁.state.sp (BitVec.ofNat 64 ha.ctx) (BitVec.ofNat 64 ha.left)
      (BitVec.ofNat 64 ha.right) (BitVec.ofNat 64 ha.out) (ssz_hash_pair.bufOf mh₁ ha) =
      ssz_hash_pair.bodyTrace e₂.base e₂.sha e₂.state.sp (BitVec.ofNat 64 ha.ctx) (BitVec.ofNat 64 ha.left)
      (BitVec.ofNat 64 ha.right) (BitVec.ofNat 64 ha.out) (ssz_hash_pair.bufOf mh₂ ha) := by
    rw [hb, hs, hsp, hbuf]
  have hT : ssz_hash_pair.tailTrace e₁.base e₁.state.sp = ssz_hash_pair.tailTrace e₂.base e₂.state.sp := by
    rw [hb, hsp]
  rw [hB, hT]
  refine SameEv.append (SameEv.append (SameEv.refl _ _) ?_) (SameEv.refl _ _)
  exact SameEv.sha_events (by rw [len₁, len₂]) in₁ (fun ev h => by rw [hs]; exact in₂ ev h)

end Ssz.ARM64.MerkleRec
