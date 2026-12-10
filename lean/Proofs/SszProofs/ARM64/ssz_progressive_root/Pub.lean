import SszProofs.ARM64.ssz_progressive_root.PubPre

/-!
`MerkleRec.ProgPubStep` for `ssz_progressive_root` (`prog_pub`): two runs from entries that agree
on `RdP`, with the same placement and SP, have walks with `SameEv`.

Each run is the head, then either the zero path (`run_zero`), or the first loop and the zeroing
of `out` (`pre_B`), the second loop (`fold_loop_two`: each subtree call by the induction
hypothesis `PubS`, each hash call by `hash_same`) and the end. The own events of the straight
parts are functions of the placement, SP, argument registers and the public numbers `count`,
`lo`, `depth`, equal in both runs.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- `LvE` of the two final memories is `LvEq`. -/
theorem lvEq_of {a : ProgressiveRoot.Args} {f₁ f₂ : Arm64.State}
    (h : ∀ i, i < 80 → f₁.mem.read8 (addr (a.level + i)) = f₂.mem.read8 (addr (a.level + i))) :
    LvEq a.level f₁ f₂ := by
  intro p hp
  have hp' : p = addr (a.level + (p.toNat - a.level)) := by
    unfold Ssz.Layout.Within at hp
    apply BitVec.eq_of_toNat_eq
    show _ = (BitVec.ofNat 64 (a.level + (p.toNat - a.level))).toNat
    rw [BitVec.toNat_ofNat]
    have := p.isLt
    omega
  have hi : p.toNat - a.level < 80 := by unfold Ssz.Layout.Within at hp; omega
  have := h _ hi
  rw [← hp'] at this
  exact this

theorem prog_pub : ProgPubStep := by
  intro m₁ a he₁ ihP e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ adm₁ adm₂ hb hs hsp agree w₁ w₂
  have A₁ := adm_of adm₁
  have A₂ := adm_of adm₂
  have P : P2 e₁ e₂ m₁ m₂ a := ⟨he₁, he₂, A₁, A₂, hb, hs, hsp, agree⟩
  have hout : (BitVec.ofNat 64 a.out) = BitVec.ofNat 64 a.out := rfl
  by_cases hz : cnt m₁ a ≤ lo m₁ a
  · have hz₂ : cnt m₂ a ≤ lo m₂ a := by rw [P.cnt, P.lo]; exact hz
    obtain ⟨fin₁, W₁, lz₁⟩ := run_zero he₁ A₁ hz
    obtain ⟨fin₂, W₂, lz₂⟩ := run_zero he₂ A₂ hz₂
    obtain ⟨hf₁, rfl⟩ := w₁.unique W₁.1
    subst hf₁
    obtain ⟨hf₂, rfl⟩ := w₂.unique W₂.1
    subst hf₂
    refine ⟨SameEv.of_eq ?_, ?_⟩
    · rw [P.headTr, hb, hsp, P.S0]
    · exact lvEq_of (fun i hi => by rw [lz₁ i hi, lz₂ i hi]; exact P.lvEq0 i hi)
  · have hlt : lo m₁ a < cnt m₁ a := by omega
    have hlt₂ : lo m₂ a < cnt m₂ a := by rw [P.cnt, P.lo]; exact hlt
    obtain ⟨v₁, g₁, m'₁, k₁, sgP₁, cB₁, so₁, FS₁, hdk₁, hlok₁, hkm₁, hm32₁, hsl₁, hlt'₁, hle'₁, lvb₁⟩ :=
      pre_B he₁ A₁ hlt
    obtain ⟨v₂, g₂, m'₂, k₂, sgP₂, cB₂, so₂, FS₂, hdk₂, hlok₂, hkm₂, hm32₂, hsl₂, hlt'₂, hle'₂, lvb₂⟩ :=
      pre_B he₂ A₂ hlt₂
    rw [P.cnt, P.lo, P.dp] at hsl₂
    have hmm := (Prod.mk.inj (hsl₁.symm.trans hsl₂)).2
    have hm' : m'₂ = m'₁ := by omega
    subst hm'
    have hkk : k₂ = k₁ := by have := P.dp; omega
    subst hkk
    have lv0 : LvE a (fun p => g₁.mem.read8 p) (fun p => g₂.mem.read8 p) := fun i hi => by
      show g₁.mem.read8 _ = g₂.mem.read8 _
      rw [lvb₁ i hi, lvb₂ i hi]; exact P.lvEq0 i hi
    obtain ⟨u₁, u₂, evsF₁, evsF₂, b₁, b₂, sgF₁, sgF₂, FF₁, FF₂, seF, lvF⟩ :=
      fold_loop_two P ihP cB₁ cB₂ so₁ so₂ (k := k₂) hdk₁ (m'₂ - k₂) m'₂ (spineLo m'₂) (2 * m'₂) zeroNode zeroNode g₁ g₂
        rfl hkm₁ hm32₁ rfl rfl hlt'₁ FS₁ FS₂ lv0
    obtain ⟨fin₁, wT₁, hmT₁, -⟩ := tail he₁ A₁ (Ctx.trans cB₁ FF₁.ctx fl18) FF₁.pc
    obtain ⟨fin₂, wT₂, hmT₂, -⟩ := tail he₂ A₂ (Ctx.trans cB₂ FF₂.ctx fl18) FF₂.pc
    obtain ⟨hf₁, rfl⟩ := w₁.unique ((sgP₁.trans sgF₁).walk wT₁).1
    subst hf₁
    obtain ⟨hf₂, rfl⟩ := w₂.unique ((sgP₂.trans sgF₂).walk wT₂).1
    subst hf₂
    refine ⟨SameEv.append (SameEv.append (SameEv.of_eq ?_) seF) (SameEv.of_eq ?_), ?_⟩
    · rw [P.headTr, hb, hsp, P.S0, P.cnt, P.lo, P.dp]
    · rw [hb, P.S0]
    · exact lvEq_of (fun i hi => by rw [hmT₁, hmT₂]; exact lvF i hi)

/-- The public trace step of `ssz_progressive_root` (the name `MerkleRecPubMain` imports). -/
theorem progPub : Ssz.ARM64.MerkleRec.ProgPubStep := prog_pub

end Ssz.ARM64.ssz_progressive_root
