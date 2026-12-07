import SszProofs.ARM64.ssz_hash_tree_root.PTLeaf.PubAgree
import SszProofs.ARM64.MerkleRecPubHash
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Equal
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Equal
import SszProofs.ARM64.ssz_hash_tree_root.PubTDef
/-!
`MerkleRec.LeafPubStep` for `ssz_level_leaf` (`leaf_pubT`): two runs from entries that
agree on `RdLn`, with the same placement and SP, have walks with `SameEv`.

Each run is the head (`enterTrace` and `headTr`, functions of the base, SP and the
`level` argument), then by the mode of `level` (the same in both runs):
- packed: the exact walk `pkTr` (`packed_x`), a function of the base, SP, the
  arguments, `level.a`, `level.b` and the index word;
- otherwise: `c1Tr`, the BL to `ssz_child_level` and its callee (equal events by
  `public_narrow`: the call memories agree on `RdCn`, `rdC_call`), `midTr`, the BL to
  `ssz_level_root` and its callee (`SameEv` by the induction hypothesis: the same child
  slot, `childOf_same`, and call memories that agree on `RdRn`, `rdR_call`), and the
  epilogue.
-/

namespace Ssz.ARM64.ssz_level_leaf.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

/-- The `EqualAt` of `ssz_level_root` at every measure (the jointT induction is proved). -/
theorem ihRoot_all (m : Bytes) (a : LevelLeaf.Args) : IHRoot m a :=
  fun e' m' a' he' _ adm' => (jointT Ssz.ARM64.ssz_subtree_root.T.subStep leafStep _).1
    e' m' a' he' (Nat.lt_succ_self _) adm'

theorem headTr_eq (base : BitVec 64) {s₁ s₂ : State} (h1 : S0 s₁ = S0 s₂) (h2 : rL s₁ = rL s₂) :
    headTr base s₁ = headTr base s₂ := by
  unfold headTr; rw [h1, h2]

set_option maxHeartbeats 4000000 in
theorem leaf_pubT : LeafPubStepT := by
  intro m₁ a he₁ ih e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ adm₁ adm₂ hb hs hsp agree w₁ w₂
  have A₁ := adm_of adm₁
  have A₂ := adm_of adm₂
  obtain ⟨u₁, sgH₁, c0₁, ho₁⟩ := head he₁ A₁
  obtain ⟨u₂, sgH₂, c0₂, ho₂⟩ := head he₂ A₂
  have hS : S0 e₁.state = S0 e₂.state := by rw [S0_eq, S0_eq, hsp]
  have hL : rL e₁.state = rL e₂.state := by
    show e₁.state.readReg64 (.gpr 1#5) = e₂.state.readReg64 (.gpr 1#5)
    rw [reg1 A₁, reg1 A₂]
  have hLs := L_sameL he₁ agree
  have hIs := idx_sameL he₁ agree
  have hH : enterTrace e₁.base 832 e₁.state.sp 96 ++ headTr e₁.base e₁.state =
      enterTrace e₂.base 832 e₂.state.sp 96 ++ headTr e₂.base e₂.state := by
    rw [hb, hsp, headTr_eq e₂.base hS hL]
  by_cases hp : (LevelLeaf.L m₁ a).mode = modePacked
  · have hp₂ : (LevelLeaf.L m₂ a).mode = modePacked := by rw [hLs]; exact hp
    obtain ⟨fin₁, wk₁⟩ := packed_x he₁ A₁ hp c0₁ ho₁
    obtain ⟨fin₂, wk₂⟩ := packed_x he₂ A₂ hp₂ c0₂ ho₂
    obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk wk₁).1
    obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk wk₂).1
    apply SameEv.of_eq
    rw [hH, hLs, hIs, hb, hS]
  · have hp₂ : (LevelLeaf.L m₂ a).mode ≠ modePacked := by rw [hLs]; exact hp
    obtain ⟨_, t₁, evsC₁, sg1₁, co₁, tpc₁, tsp₁, tm₁, entC₁, admC₁, cw₁⟩ := child_call_x he₁ A₁ hp c0₁ ho₁
    obtain ⟨_, t₂, evsC₂, sg1₂, co₂, tpc₂, tsp₂, tm₂, entC₂, admC₂, cw₂⟩ := child_call_x he₂ A₂ hp₂ c0₂ ho₂
    obtain ⟨k₁, sg2₁, mo₁⟩ := child_mid_x he₁ A₁ hp co₁
    obtain ⟨k₂, sg2₂, mo₂⟩ := child_mid_x he₂ A₂ hp₂ co₂
    obtain ⟨g₁, evsR₁, sg3₁, ro₁, entR₁, meas₁, admR₁, rw₁⟩ := child_root_x he₁ A₁ hp (ihRoot_all m₁ a) mo₁
    obtain ⟨g₂, evsR₂, sg3₂, ro₂, entR₂, -, admR₂, rw₂⟩ := child_root_x he₂ A₂ hp₂ (ihRoot_all m₂ a) mo₂
    obtain ⟨fin₁, wT₁, -, -, -⟩ := tail he₁ A₁ (frame_notW he₁ A₁ (Wc := LevelLeaf.writable m₁ a)
      (fun p hp => notStack A₁ (Or.inr hp)) (Bnd m₁ a)) ro₁.ctx ro₁.pc
    obtain ⟨fin₂, wT₂, -, -, -⟩ := tail he₂ A₂ (frame_notW he₂ A₂ (Wc := LevelLeaf.writable m₂ a)
      (fun p hp => notStack A₂ (Or.inr hp)) (Bnd m₂ a)) ro₂.ctx ro₂.pc
    obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk (sg1₁.walk (sg2₁.walk (sg3₁.walk wT₁)))).1
    obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk (sg1₂.walk (sg2₂.walk (sg3₂.walk wT₂)))).1
    rw [childOf_same he₁ agree] at entR₂ admR₂ rw₂
    refine SameEv.append (SameEv.of_eq hH) (SameEv.append ?_ (SameEv.append (SameEv.of_eq (by rw [hb, hS]))
      (SameEv.append ?_ (SameEv.of_eq (by rw [hb, hS])))))
    -- the call of `ssz_child_level`
    · refine SameEv.append (SameEv.of_eq (by rw [hb, hS])) ?_
      have ne : t₁.pc + 0xfffffffffffffe50#64 ≠ e₁.sha := by
        have h : t₁.pc + 0xfffffffffffffe50#64 = e₁.base + BitVec.ofNat 64 544 := by rw [tpc₁]; bv_omega
        rw [h]; exact local_ne_sha (by decide) A₁.placed
      refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0xfffffffffffffe50#64) t₁ =
          mkEvent e₂.sha (.bl 0xfffffffffffffe50#64) t₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [tpc₁, tpc₂, hb]) (by rw [tsp₁, tsp₂, hS]) ne) ?_
      apply SameEv.of_eq
      exact ssz_child_level.T.public_narrow entC₁ entC₂ (ssz_child_level.adm_of admC₁) (ssz_child_level.adm_of admC₂)
        hb (by rw [callee_sp, callee_sp, tsp₁, tsp₂, hS]) (rdC_call he₁ A₁ A₂ hsp agree tm₁ tm₂) cw₁ cw₂
    -- the call of `ssz_level_root`
    · have ne : k₁.pc + 0x000000000000002c#64 ≠ e₁.sha := by
        have h : k₁.pc + 0x000000000000002c#64 = e₁.base + BitVec.ofNat 64 1056 := by rw [mo₁.pc]; bv_omega
        rw [h]; exact local_ne_sha (by decide) A₁.placed
      refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0x000000000000002c#64) k₁ =
          mkEvent e₂.sha (.bl 0x000000000000002c#64) k₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [mo₁.pc, mo₂.pc, hb]) (by rw [mo₁.ctx.sp, mo₂.ctx.sp]; exact hS) ne) ?_
      exact ih _ _ entR₁ meas₁
        (calleeEnv e₁.base e₁.sha (.bl 0x000000000000002c#64) k₁ (rootT (rootLv (fun p => k₁.mem.read8 p)
          (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1 (LeafCall.childOf m₁ a).2))))
        (calleeEnv e₂.base e₂.sha (.bl 0x000000000000002c#64) k₂ (rootT (rootLv (fun p => k₂.mem.read8 p)
          (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1 (LeafCall.childOf m₁ a).2))))
        (fun p => k₂.mem.read8 p) g₁ g₂ evsR₁ evsR₂ entR₂ admR₁ admR₂ hb hs
        (by rw [callee_sp, callee_sp, mo₁.ctx.sp, mo₂.ctx.sp]; exact hS)
        (rdR_call he₁ he₂ A₁ A₂ hp agree mo₁ mo₂) rw₁ rw₂

end Ssz.ARM64.ssz_level_leaf.T
namespace Ssz.ARM64.MerkleRec

theorem leaf_pubT : LeafPubStepT := Ssz.ARM64.ssz_level_leaf.T.leaf_pubT

end Ssz.ARM64.MerkleRec
