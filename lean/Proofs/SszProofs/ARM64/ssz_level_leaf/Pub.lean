import SszProofs.ARM64.ssz_level_leaf.Equal
import SszProofs.ARM64.ssz_level_leaf.PubChildG
import SszProofs.ARM64.ssz_level_leaf.PubAgree
import SszProofs.ARM64.MerkleRecPubHash

/-!
`MerkleRec.LeafPubStep` for `ssz_level_leaf` (`leaf_pub`): two runs from entries that
agree on `RdL`, with the same placement and SP, have walks with `SameEv`.

Each run is the head (`enterTrace` and `headTr`, functions of the base, SP and the
`level` argument), then by the mode of `level` (the same in both runs):
- packed: the exact walk `pkTr` (`packed_x`), a function of the base, SP, the
  arguments, `level.a`, `level.b` and the index word;
- otherwise: `c1Tr`, the BL to `ssz_child_level` and its callee (equal events by
  `public_narrow`: the call memories agree on `RdC`, `rdC_call`), `midTr`, the BL to
  `ssz_level_root` and its callee (`SameEv` by the induction hypothesis: the same child
  slot, `childOf_same`, and call memories that agree on `RdR`, `rdR_call`), and the
  epilogue.
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

theorem headTr_eq (base : BitVec 64) {s₁ s₂ : State} (h1 : S0 s₁ = S0 s₂) (h2 : rL s₁ = rL s₂) :
    headTr base s₁ = headTr base s₂ := by
  unfold headTr; rw [h1, h2]

set_option maxHeartbeats 4000000 in
theorem leaf_pub (IR : ∀ (m : Bytes) (a : LevelLeaf.Args), IHRoot m a) : LeafPubStep := by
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
  have hH : enterTrace e₁.base 976 e₁.state.sp 96 ++ headTr e₁.base e₁.state =
      enterTrace e₂.base 976 e₂.state.sp 96 ++ headTr e₂.base e₂.state := by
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
    have hgs : childGap (LevelLeaf.D m₂ a) (LevelLeaf.L m₂ a) (LevelLeaf.idx m₂ a) =
        childGap (LevelLeaf.D m₁ a) (LevelLeaf.L m₁ a) (LevelLeaf.idx m₁ a) := by
      rw [hLs, hIs]; exact Ssz.Proofs.Reference.Frame.childGap_same (slot12 he₁ agree).same _ _
    -- the call of `ssz_child_level`
    have callEq : SameEv e₁.sha (mkEvent e₁.sha (.bl 0xfffffffffffffe10#64) t₁ :: evsC₁)
        (mkEvent e₂.sha (.bl 0xfffffffffffffe10#64) t₂ :: evsC₂) := by
      have ne : t₁.pc + 0xfffffffffffffe10#64 ≠ e₁.sha := by
        have h : t₁.pc + 0xfffffffffffffe10#64 = e₁.base + BitVec.ofNat 64 624 := by rw [tpc₁]; bv_omega
        rw [h]; exact local_ne_sha (by decide) A₁.placed
      refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0xfffffffffffffe10#64) t₁ =
          mkEvent e₂.sha (.bl 0xfffffffffffffe10#64) t₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [tpc₁, tpc₂, hb]) (by rw [tsp₁, tsp₂, hS]) ne) ?_
      apply SameEv.of_eq
      exact ssz_child_level.public_narrow entC₁ entC₂ (ssz_child_level.adm_of admC₁) (ssz_child_level.adm_of admC₂)
        hb (by rw [callee_sp, callee_sp, tsp₁, tsp₂, hS]) (rdC_call he₁ A₁ A₂ hsp agree tm₁ tm₂) cw₁ cw₂
    by_cases hg : childGap (LevelLeaf.D m₁ a) (LevelLeaf.L m₁ a) (LevelLeaf.idx m₁ a) = true
    · have hg₂ : childGap (LevelLeaf.D m₂ a) (LevelLeaf.L m₂ a) (LevelLeaf.idx m₂ a) = true := by rw [hgs]; exact hg
      obtain ⟨fin₁, wk₁, -, -, -⟩ := gap_pub_x he₁ A₁ hp hg co₁
      obtain ⟨fin₂, wk₂, -, -, -⟩ := gap_pub_x he₂ A₂ hp₂ hg₂ co₂
      obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk (sg1₁.walk wk₁)).1
      obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk (sg1₂.walk wk₂)).1
      refine SameEv.append (SameEv.of_eq hH) (SameEv.append (SameEv.append (SameEv.of_eq (by rw [hb, hS])) callEq)
        (SameEv.of_eq (by rw [hb, hS])))
    · have hg' : childGap (LevelLeaf.D m₁ a) (LevelLeaf.L m₁ a) (LevelLeaf.idx m₁ a) = false := by simpa using hg
      have hg₂' : childGap (LevelLeaf.D m₂ a) (LevelLeaf.L m₂ a) (LevelLeaf.idx m₂ a) = false := by rw [hgs]; exact hg'
      obtain ⟨f₀₁, sg0₁, ck₁⟩ := cl_ok hg' co₁
      obtain ⟨f₀₂, sg0₂, ck₂⟩ := cl_ok hg₂' co₂
      obtain ⟨k₁, sg2₁, mo₁⟩ := child_mid_x he₁ A₁ hp hg' ck₁
      obtain ⟨k₂, sg2₂, mo₂⟩ := child_mid_x he₂ A₂ hp₂ hg₂' ck₂
      obtain ⟨g₁, evsR₁, sg3₁, ro₁, entR₁, meas₁, admR₁, rw₁⟩ := child_root_x he₁ A₁ hp hg' (IR m₁ a) mo₁
      obtain ⟨g₂, evsR₂, sg3₂, ro₂, entR₂, -, admR₂, rw₂⟩ := child_root_x he₂ A₂ hp₂ hg₂' (IR m₂ a) mo₂
      obtain ⟨u₁', sgb₁, cb₁, jb₁⟩ := step_b (ret := e₁.state.readReg64 (x 30)) (d := 1176) ro₁.ctx ro₁.pc (by decide)
        i1164 (by decide)
      obtain ⟨u₂', sgb₂, cb₂, jb₂⟩ := step_b (ret := e₂.state.readReg64 (x 30)) (d := 1176) ro₂.ctx ro₂.pc (by decide)
        i1164 (by decide)
      obtain ⟨fin₁, wT₁, -, -, -⟩ := tail he₁ A₁ (frame_notW he₁ A₁ (Wc := LevelLeaf.writable m₁ a)
        (fun p hp => notStack A₁ (Or.inr hp)) (Bnd m₁ a)) cb₁ jb₁.pc
      obtain ⟨fin₂, wT₂, -, -, -⟩ := tail he₂ A₂ (frame_notW he₂ A₂ (Wc := LevelLeaf.writable m₂ a)
        (fun p hp => notStack A₂ (Or.inr hp)) (Bnd m₂ a)) cb₂ jb₂.pc
      obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk (sg1₁.walk (sg0₁.walk (sg2₁.walk (sg3₁.walk (sgb₁.walk wT₁)))))).1
      obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk (sg1₂.walk (sg0₂.walk (sg2₂.walk (sg3₂.walk (sgb₂.walk wT₂)))))).1
      rw [childOf_same he₁ agree] at entR₂ admR₂ rw₂
      have rootEq : SameEv e₁.sha (mkEvent e₁.sha (.bl 0x0000000000000038#64) k₁ :: evsR₁)
          (mkEvent e₂.sha (.bl 0x0000000000000038#64) k₂ :: evsR₂) := by
        have ne : k₁.pc + 0x0000000000000038#64 ≠ e₁.sha := by
          have h : k₁.pc + 0x0000000000000038#64 = e₁.base + BitVec.ofNat 64 1216 := by rw [mo₁.pc]; bv_omega
          rw [h]; exact local_ne_sha (by decide) A₁.placed
        refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0x0000000000000038#64) k₁ =
            mkEvent e₂.sha (.bl 0x0000000000000038#64) k₂ by
          rw [← hs]; exact mkEvent_bl_congr (by rw [mo₁.pc, mo₂.pc, hb]) (by rw [mo₁.ctx.sp, mo₂.ctx.sp]; exact hS) ne) ?_
        exact ih _ _ entR₁ meas₁
          (calleeEnv e₁.base e₁.sha (.bl 0x0000000000000038#64) k₁ (tR (rootLv (fun p => k₁.mem.read8 p)
            (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1 (LeafCall.childOf m₁ a).2))))
          (calleeEnv e₂.base e₂.sha (.bl 0x0000000000000038#64) k₂ (tR (rootLv (fun p => k₂.mem.read8 p)
            (LeafCall.lrArgs a (LeafCall.childOf m₁ a).1 (LeafCall.childOf m₁ a).2))))
          (fun p => k₂.mem.read8 p) g₁ g₂ evsR₁ evsR₂ entR₂ admR₁ admR₂ hb hs
          (by rw [callee_sp, callee_sp, mo₁.ctx.sp, mo₂.ctx.sp]; exact hS)
          (rdR_call he₁ he₂ A₁ A₂ hp hg' agree mo₁ mo₂) rw₁ rw₂
      refine SameEv.append (SameEv.of_eq hH) (SameEv.append (SameEv.append (SameEv.of_eq (by rw [hb, hS])) callEq)
        (SameEv.append (SameEv.of_eq (by rw [hb, hS])) (SameEv.append (SameEv.of_eq (by rw [hb, hS]))
          (SameEv.append rootEq (SameEv.append (SameEv.of_eq (by rw [hb]; exact congrArg (fun S => [pev e₂.base 1164 S]) hS))
            (SameEv.of_eq (by rw [hb, hS])))))))

end Ssz.ARM64.ssz_level_leaf

namespace Ssz.ARM64.MerkleRec

theorem leaf_pub (IR : ∀ (m : Ssz.ARM64.Contract.Bytes) (a : Ssz.Contract.LevelLeaf.Args),
    Ssz.ARM64.ssz_level_leaf.IHRoot m a) : LeafPubStep :=
  Ssz.ARM64.ssz_level_leaf.leaf_pub IR

end Ssz.ARM64.MerkleRec
