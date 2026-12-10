import SszProofs.ARM64.ssz_subtree_root.Fin
import SszProofs.ARM64.MerkleRec

/-!
`ssz_subtree_root` under the induction: from the `EqualAt` of `ssz_level_leaf` at every
smaller measure, `EqualAt` of `ssz_subtree_root` with the cumulative stack bound
`subStack` and the step bound `subSteps` (`sub_step`, the `SubStep` of `MerkleRec`).
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem good_bTr (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) (bTr e.base (S0 e.state) (rL e.state)) := by
  have d := S0_dist he A
  have hF := level_fit he
  apply good_of_own
  intro ev hev
  simp only [bTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_pev d
  · exact ownOk_frame he A (c := 112) (by omega)
  · exact ownOk_rd he A (N := a.level + 0) (by rw [← rL_add A 0]) (by omega)
      (fun p hp => Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega)))

theorem good_pevs (he : SubtreeRoot.entry m a) (A : Adm e m a) {evs : List Event}
    (h : ∀ ev ∈ evs, ∃ o, ev = pev e.base o (S0 e.state)) :
    Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs := by
  apply good_of_own
  intro ev hev
  obtain ⟨o, rfl⟩ := h ev hev
  exact ownOk_pev (S0_dist he A)

/-- The loop start: `Inv` of the state after the setup with the frontier and `h` it holds. -/
theorem start_inv (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {s1 : State}
    (so : SOut e m a s1) :
    Inv e m a s1 (fun i => rootAt (fun p => s1.mem.read8 p) (slot a i)) := by
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have hF := level_fit he
  have h11 := he.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Ssz.Layout.Apart at h11; unfold levelSize at h11
  have keep : ∀ p, (Ssz.Layout.Within a.level 80 p ∨ Ssz.Layout.Within a.work 8 p) → s1.mem.read8 p = m p := by
    intro p hp
    have hr : SubtreeRoot.readable m a p ∨ SubtreeRoot.writable m a p := by
      rcases hp with hp | hp
      · exact Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega)))
      · exact Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; rw [hlw, hhN] at hlws; omega)))
    have ns := notStack A hr
    rw [so.out p (fun h => ns (local_stack he A h)) (fun hm h => by
      have := lws_ge he hz hm
      unfold levelSize at this
      rcases hp with hp | hp <;> unfold Ssz.Layout.Within at hp h <;> rw [hlw, hhN] at h hlws <;> omega),
      m0_byte he A ns]
  refine ⟨?_, ?_, so.lwz, so.l112, fun i _ => rfl⟩
  · rw [levelAt_same (m₁ := m) (fun i hi => keep _ (Or.inl (by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))]
    exact he.2.1.2
  · show u64At _ _ = u64At _ _
    apply u64At_same
    intro i hi
    exact keep _ (Or.inr (by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))

theorem sub_step (he : SubtreeRoot.entry m a) (adm : subM.admissible e m a) (ih : IHLeaf m a) :
    EqualAt subSpec stSub subM e m a := by
  have A := adm_of adm
  obtain ⟨u, sgH, c0, ho⟩ := head he A
  have gH := good_head he A
  have lenH : (enterTrace e.base 1424 e.state.sp 128 ++ headTr e.base e.state).length = 15 := by
    simp [enterTrace, headTr]
  have hsub := Ssz.Proofs.Reference.CallSite.ProgressiveBounds.steps_sub_leaf cst K (subLv m a)
  have csub : cst.sub = 256 := rfl
  by_cases hz : cnt m a ≤ lo m a
  · obtain ⟨fin, evs, w, G, len, rt, x0, res, kept⟩ := zero_path he A hz c0 ho
    refine sub_finish (sgH.walk w) (gH.append G) ?_ rt x0 res kept
    rw [List.length_append, lenH]
    unfold stSub
    omega
  · have hz' : lo m a < cnt m a := by omega
    obtain ⟨t1, evsA, sgA, cA, ao, lenA, hevA⟩ := setup_a he A hz' c0 ho
    obtain ⟨f, sgB, cB, bo⟩ := setup_b he A cA ho ao
    obtain ⟨s1, evsC, sgC, c1, so, lenC, gC⟩ := setup_c he A hz' cB ho bo ho.mem
    have L0 : LSt e m a s1 s1 0 (fun i => rootAt (fun p => s1.mem.read8 p) (slot a i))
        (rootAt (fun p => s1.mem.read8 p) (hN m a)) :=
      ⟨Ctx.start c1.linked c1.running, so.pc, by rw [so.x26], start_inv he A hz' so, rfl⟩
    obtain ⟨u2, evsL, sgL, L2, gL, lenL⟩ := leaf_loop he A hz' ih c1 so (mm m a - 0) 0 _ _ s1 rfl (Nat.zero_le _) L0
    obtain ⟨u3, sgS, C3⟩ := close_start he A hz' c1 so L2
    obtain ⟨u4, evsK, sgK, C4, gK, lenK⟩ := close_loop he A hz' c1 so (dp m a - 0) 0 false _ u3 rfl
      (Nat.zero_le _) C3
    obtain ⟨fin, evsF, wF, gF, lenF, FO⟩ := fin_part he A hz' c1 so C4
    refine sub_finish (sgH.walk (sgA.walk (sgB.walk (sgC.walk (sgL.walk (sgS.walk (sgK.walk wF)))))))
      (gH.append ((good_pevs he A hevA).append ((good_bTr he A).append (gC.append (gL.append
        ((good_closeStart he A).append (gK.append gF))))))) ?_ FO.rt FO.x0 ?_ FO.kept
    · simp only [Nat.sub_zero] at lenL lenK
      have hmK : mm m a ≤ K := by
        have h1 := mm_le m a
        have h2 := cnt_lt m a
        have : K = 2 ^ 64 := rfl
        omega
      have hd := dp_le he
      have m1 := Nat.mul_le_mul_right (Ssz.Proofs.Reference.CallSite.ProgressiveBounds.leafStepsP cst K (subLv m a) + cst.loop) hmK
      have m2 : dp m a * 6325 ≤ (K + 64) * (cst.hp + cst.hash) := by
        have : cst.hp + cst.hash = 6325 := rfl
        rw [this]
        exact Nat.mul_le_mul_right _ (by have : K = 2 ^ 64 := rfl; omega)
      simp only [List.length_append, lenH, bTr, closeStartTr, List.length_cons, List.length_nil]
      unfold stSub Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subStepsP Ssz.Proofs.Reference.CallSite.ProgressiveBounds.subBody
      omega
    · refine (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk m a _ _
        (fun i => rootAt (fun p => s1.mem.read8 p) (slot a i)) (rootAt (fun p => s1.mem.read8 p) (hN m a))).mpr
        ⟨rfl, ?_, FO.walk, FO.wsz⟩
      rw [FO.out]
      unfold subtreeWalk
      rw [if_neg hz]

end

/-- The step of `ssz_subtree_root` in the joint induction. -/
theorem subStep : SubStep := fun _ _ _ he adm ih => sub_step he adm ih

end Ssz.ARM64.ssz_subtree_root
