import SszProofs.ARM64.ssz_build_proof.PubMixL
import SszProofs.ARM64.ssz_build_proof.PubCallS3
import SszProofs.ARM64.ssz_level_root.PubAgree
import SszProofs.Reference.FrameProof

/-!
`ssz_build_proof` public trace: the left mixin turn of both runs, for pass 0, pass 1 with mixin 1
(`mix_left_x`) and pass 1 with mixin 2 (`mix_left2_x`: the call of `ssz_active_fields_word` has
equal events, `af_same`). `Pr.mixLeft`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState afArgs)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The left mixin turn of both runs. -/
theorem Pr.mixLeft (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State} (SA : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : Mx e₁ m₁ a P lv w i s used acc₁ t₁ u₁) (h₂ : Mx e₂ m₂ a P lv w i s used acc₂ t₂ u₂)
    (hmx : P = 1 → (refL m₁ a i s).mixin = 1 ∨ (refL m₁ a i s).mixin = 2)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 3680) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 3680)
    (lv₀ : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      Cr e₁ m₁ a P lv w i s (used + 1)
        (acc₁ ++ [Ssz.Reference.walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) g₁ ∧
      Cr e₂ m₂ a P lv w i s (used + 1)
        (acc₂ ++ [Ssz.Reference.walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 3808 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 3808 ∧ LvAll lv g₁ g₂ := by
  have V := pr.vals
  have rr := refL_two SA
  have bn : brNode m₂ a used = brNode m₁ a used := by
    unfold brNode; rw [dN_same pr]
  have wf : Ssz.Reference.walkMixinWord (descriptorAt m₂ a.type) (refL m₂ a i s) =
      Ssz.Reference.walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s) := by
    rw [rr, walkMixinWord_frame SA]
  by_cases hA : P = 0 ∨ (refL m₁ a i s).mixin = 1
  · have hm1₁ : P = 1 → (refL m₁ a i s).mixin = 1 := fun hP => by
      rcases hA with h | h
      · omega
      · exact h
    have hm1₂ : P = 1 → (refL m₂ a i s).mixin = 1 := fun hP => by rw [rr]; exact hm1₁ hP
    have L : mlTr e₂.base e₂.state lv (brNode m₂ a used) P = mlTr e₁.base e₁.state lv (brNode m₁ a used) P := by
      rw [bn]; unfold mlTr; rw [V.base, V.S0]
    obtain ⟨g₁, q₁, C₁, p₁, k₁⟩ := mix_left_x pr.he₁ pr.A₁ big₁
      (wd := Ssz.Reference.walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s))
      (fun hP => by
        unfold Ssz.Reference.walkMixinWord; rw [if_pos (by rw [hm1₁ hP]; rfl)]) h₁ hm1₁ pc₁
    obtain ⟨g₂, q₂, C₂, p₂, k₂⟩ := mix_left_x pr.he₂ pr.A₂ big₂
      (wd := Ssz.Reference.walkMixinWord (descriptorAt m₂ a.type) (refL m₂ a i s))
      (fun hP => by
        unfold Ssz.Reference.walkMixinWord; rw [if_pos (by rw [hm1₂ hP]; rfl)]) h₂ hm1₂ pc₂
    rw [L] at q₂
    rw [wf] at C₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, p₁, p₂, fun k hk => by rw [k₁ k hk, k₂ k hk]; exact lv₀ k hk⟩
  · have hP1 : P = 1 := by
      rcases h₁.cr.p01 with h | h
      · exact absurd (Or.inl h) hA
      · exact h
    subst hP1
    have hm2 : (refL m₁ a i s).mixin = 2 := by
      rcases hmx rfl with h | h
      · exact absurd (Or.inr h) hA
      · exact h
    have hm2₂ : (refL m₂ a i s).mixin = 2 := by rw [rr]; exact hm2
    obtain ⟨v₁, G₁, E₁, g₁, T₁, S1, S2, pcA₁, spA₁, mA₁, kA₁, agA₁, entA₁, admA₁, cwA₁, hsA₁, C₁, p₁, k₁⟩ :=
      mix_left2_x pr.he₁ pr.A₁ big₁ h₁ hm2 pc₁
    obtain ⟨v₂, G₂, E₂, g₂, S3, S4, S5, pcA₂, spA₂, mA₂, kA₂, agA₂, entA₂, admA₂, cwA₂, hsA₂, C₂, p₂, k₂⟩ :=
      mix_left2_x pr.he₂ pr.A₂ big₂ h₂ hm2₂ pc₂
    have hS : S0 e₂.state = S0 e₁.state := V.S0
    have la : (levelAt (fun p => v₂.mem.read8 p) lv).a = (levelAt (fun p => v₁.mem.read8 p) lv).a := by
      show u64At (fun p => v₂.mem.read8 p) (lv + 16) = u64At (fun p => v₁.mem.read8 p) (lv + 16)
      apply u64At_same
      intro j hj
      show v₂.mem.read8 (addr (lv + 16 + j)) = v₁.mem.read8 (addr (lv + 16 + j))
      rw [mA₁, mA₂, show lv + 16 + j = lv + (16 + j) by omega]
      exact (lv₀ (16 + j) (by omega)).symm
    have hargs : afArgs a (fun p => v₂.mem.read8 p) lv (brNode m₂ a used) =
        afArgs a (fun p => v₁.mem.read8 p) lv (brNode m₁ a used) := by
      simp only [afArgs, la, bn]
    rw [hargs] at entA₂ admA₂
    have same : ∀ p, ActiveFieldsWord.readable (fun q => v₁.mem.read8 q)
        (afArgs a (fun p => v₁.mem.read8 p) lv (brNode m₁ a used)) p → v₁.mem.read8 p = v₂.mem.read8 p := by
      intro p hp
      rcases hsA₁ p hp with ⟨hr, e1⟩ | ⟨hN, e1⟩
      · rw [e1, agA₂ p (readable_two pr.he₁ pr.he₂ pr.ag hr)]; exact pr.ag p hr
      · have hN₂ : SetKeepN m₂ a (e₂.base.toNat + 9648) p := by
          rw [← pr.base]; exact SetKeepN.of_two pr.he₁ pr.he₂ pr.ag hN
        rw [e1, kA₂ p hN₂.keep]
        exact mC_sameN pr big₁ big₂ hN
    have hsp : (calleeEnv e₁.base e₁.sha (.bl 0xfffffffffffff9e0#64) v₁ 0).state.sp =
        (calleeEnv e₂.base e₂.sha (.bl 0xfffffffffffff9e0#64) v₂ 0).state.sp := by
      rw [callee_sp, callee_sp, spA₁, spA₂, hS]
    have evs : E₁ = E₂ := Ssz.ARM64.ssz_level_root.af_same entA₁ entA₂ (ssz_active_fields_word.adm_of admA₁)
      (ssz_active_fields_word.adm_of admA₂) pr.base hsp same cwA₁ cwA₂
    have neA : v₁.pc + 0xfffffffffffff9e0#64 ≠ e₁.sha := by
      have h : v₁.pc + 0xfffffffffffff9e0#64 = e₁.base + BitVec.ofNat 64 2160 := by rw [pcA₁]; bv_omega
      rw [h]; exact local_ne_sha (by decide) pr.A₁.placed
    have hbl : mkEvent e₁.sha (.bl 0xfffffffffffff9e0#64) v₁ = mkEvent e₂.sha (.bl 0xfffffffffffff9e0#64) v₂ := by
      rw [← pr.sha]
      exact mkEvent_bl_congr (by rw [pcA₁, pcA₂, pr.base]) (by rw [spA₁, spA₂, hS]) neA
    have L : ml2Tr e₂.base e₂.state lv = ml2Tr e₁.base e₁.state lv := by unfold ml2Tr; rw [V.base, V.S0]
    have L2 : [pev e₂.base 3732 (S0 e₂.state)] = [pev e₁.base 3732 (S0 e₁.state)] := by rw [V.base, V.S0]
    rw [L] at S3
    rw [L2] at S5
    rw [wf] at C₂
    refine ⟨g₁, g₂, (Two.of_eq T₁ S3).trans ((show Two e₁ e₂ v₁ G₁ v₂ G₂ from ⟨_, _, S1, S4, SameEv.cons2 hbl (SameEv.of_eq evs)⟩).trans
      (Two.of_eq S2 S5)), C₁, C₂, p₁, p₂, fun k hk => ?_⟩
    rw [k₁ k hk, k₂ k hk]; exact lv₀ k hk

end

end Ssz.ARM64.ssz_build_proof
