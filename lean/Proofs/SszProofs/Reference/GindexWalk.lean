import SszProofs.Reference.GindexRel
import SszReference.Contract.ssz_get_generalized_index

/-!
The node walk `Reference.gindexWalk`, which mirrors the loop of the assembly, equals
the reference `Reference.getGeneralizedIndex` on every valid descriptor
(`gindexWalk_eq`), so the contract result of `ssz_get_generalized_index` can be
stated through the walk (`result_iff_walk`).
-/
namespace Ssz.Proofs.Reference.GindexWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.GindexArith
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.GindexStep Ssz.Proofs.Reference.GindexRel

/-- The walk from a state that stands for type `d` at index `A` agrees with EthLib's
path resolution from `d`, spliced onto `A`. -/
theorem run_eq (D : Descriptor) (hN : AllValid D) : ∀ (steps : List Nat) (st : GState) (d : EthLib.Serialization.Ssz.Desc)
    (A : Nat), Inv D st d A → (∀ x ∈ steps, x < 2 ^ 64) →
    (∀ R, EthLib.Serialization.Ssz.getGeneralizedIndex d (steps.map toStep) = .ok R →
      1 ≤ R ∧ ∃ st', gindexRun D st steps = .ok st' ∧ Rel st'.index st'.over (cat A R)) ∧
    (∀ e, EthLib.Serialization.Ssz.getGeneralizedIndex d (steps.map toStep) = .error e →
      gindexRun D st steps = .error (codeOf e))
  | [], st, d, A, hinv, hsteps => by
    refine ⟨fun R h => ?_, fun e h => ?_⟩
    · simp [EthLib.Serialization.Ssz.getGeneralizedIndex] at h
      subst h
      exact ⟨Nat.le_refl _, st, rfl, by rw [cat_one]; exact hinv.2.1⟩
    · simp [EthLib.Serialization.Ssz.getGeneralizedIndex] at h
  | s :: rest, st, d, A, hinv, hsteps => by
    have hsr := step_rel D hN st d A hinv s rest.isEmpty (hsteps s (List.mem_cons_self ..))
    rcases hsr with ⟨e, hre, hw⟩ | ⟨idx, hre, hi, hlast, hnot⟩ | ⟨idx, child, st', hre, hi, hw, hinv'⟩
    · have hg : EthLib.Serialization.Ssz.getGeneralizedIndex d ((s :: rest).map toStep) = .error e := by
        simp [EthLib.Serialization.Ssz.getGeneralizedIndex, hre, bind, Except.bind]
      have hr : gindexRun D st (s :: rest) = .error (codeOf e) := by simp [gindexRun, hw]
      refine ⟨fun R h => (by rw [hg] at h; cases h), fun e' h => (by rw [hg] at h; cases h; exact hr)⟩
    · cases rest with
      | nil =>
        obtain ⟨st', hw, hrel⟩ := hlast rfl
        simp only [List.isEmpty_nil] at hw
        have hg : EthLib.Serialization.Ssz.getGeneralizedIndex d ((s :: []).map toStep) = .ok idx := by
          simp [EthLib.Serialization.Ssz.getGeneralizedIndex, hre, bind, Except.bind, pure, Except.pure]
        have hr : gindexRun D st [s] = .ok st' := by simp [gindexRun, hw]
        refine ⟨fun R h => ?_, fun e h => (by rw [hg] at h; cases h)⟩
        rw [hg] at h; cases h
        exact ⟨hi, st', hr, hrel⟩
      | cons s' rest' =>
        have hw := hnot rfl
        simp only [List.isEmpty_cons] at hw
        have hg : EthLib.Serialization.Ssz.getGeneralizedIndex d ((s :: s' :: rest').map toStep) =
            .error .noPartsMixin := by
          simp [EthLib.Serialization.Ssz.getGeneralizedIndex, hre, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw]
        have hr : gindexRun D st (s :: s' :: rest') = .error Status.NO_PARTS_MIXIN := by
          simp [gindexRun, hw]
        refine ⟨fun R h => (by rw [hg] at h; cases h), fun e h => ?_⟩
        rw [hg] at h; cases h; exact hr
    · obtain ⟨ih1, ih2⟩ := run_eq D hN rest st' child (cat A idx) hinv' (fun x hx => hsteps x (List.mem_cons_of_mem _ hx))
      have hrun : gindexRun D st (s :: rest) = gindexRun D st' rest := by simp [gindexRun, hw]
      cases hc : EthLib.Serialization.Ssz.getGeneralizedIndex child (rest.map toStep) with
      | error e =>
        have hg : EthLib.Serialization.Ssz.getGeneralizedIndex d ((s :: rest).map toStep) = .error e := by
          simp [EthLib.Serialization.Ssz.getGeneralizedIndex, hre, hc, bind, Except.bind]
        refine ⟨fun R h => (by rw [hg] at h; cases h), fun e' h => ?_⟩
        rw [hg] at h; cases h
        rw [hrun]; exact ih2 e hc
      | ok R' =>
        obtain ⟨hR', st'', hr, hrel⟩ := ih1 R' hc
        have hg : EthLib.Serialization.Ssz.getGeneralizedIndex d ((s :: rest).map toStep) = .ok (cat idx R') := by
          simp [EthLib.Serialization.Ssz.getGeneralizedIndex, hre, hc, bind, Except.bind,
            concat_eq idx R' hi hR']
        refine ⟨fun R h => ?_, fun e h => (by rw [hg] at h; cases h)⟩
        rw [hg] at h; cases h
        refine ⟨cat_pos idx R' hi, st'', by rw [hrun]; exact hr, ?_⟩
        rw [← cat_assoc A idx R' hi hR']
        exact hrel

/-- On a valid descriptor, the node walk is the reference of `ssz_get_generalized_index`. -/
theorem gindexWalk_eq (m : Memory) (d : Nat) (hv : DescriptorValid m d) (desc : EthLib.Serialization.Ssz.Desc)
    (hdesc : (descriptorAt m d).rootDesc = some desc) (steps : List Nat) (hsteps : ∀ x ∈ steps, x < 2 ^ 64) :
    gindexWalk (descriptorAt m d) steps = Reference.getGeneralizedIndex desc steps := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  have hinv : Inv (descriptorAt m d) ⟨(descriptorAt m d).root, 1, false, false⟩ desc 1 :=
    ⟨Nat.le_refl _, Or.inl ⟨by simp, by simp⟩, Or.inr ⟨rfl, _, hdesc⟩⟩
  obtain ⟨h1, h2⟩ := run_eq _ hN steps _ desc 1 hinv hsteps
  unfold gindexWalk Reference.getGeneralizedIndex
  cases hg : EthLib.Serialization.Ssz.getGeneralizedIndex desc (steps.map toStep) with
  | error e =>
    rw [h2 e hg]; rfl
  | ok R =>
    obtain ⟨hR, st', hr, hrel⟩ := h1 R hg
    rw [hr]
    rw [one_cat R hR] at hrel
    simp only [withCodes]
    by_cases hlt : R < 2 ^ 64
    · have hx : st'.index = R ∧ st'.over = false := by
        rcases hrel with ⟨hix, hov⟩ | ⟨hov, hbig⟩
        · rw [Nat.mod_eq_of_lt hlt] at hix
          exact ⟨hix, by rw [hov]; simpa using hlt⟩
        · omega
      rw [hx.2, if_pos hlt]
      simp [hx.1, show ¬2 ^ 64 ≤ R by omega]
    · have hov : st'.over = true := by
        rcases hrel with ⟨hix, hov⟩ | ⟨hov, hbig⟩
        · rw [hov]; simp; omega
        · exact hov
      rw [hov, if_neg hlt]
      simp [show 2 ^ 64 ≤ R by omega]

/-- The contract result of `ssz_get_generalized_index` through the node walk. -/
theorem result_iff_walk (m : Memory) (a : Contract.GetGeneralizedIndex.Args) (hv : DescriptorValid m a.type)
    (status : Nat) (m' : Memory) :
    Contract.GetGeneralizedIndex.spec.result m a status m' ↔
      match gindexWalk (descriptorAt m a.type) (pathSteps m a.path) with
      | .ok index => status = Status.OK ∧ u64At m' a.gindex = index
      | .error c => status = c := by
  obtain ⟨desc, hdesc, _⟩ := hv.2.2.2.2.2.2.2.2.2.2.1
  have href : Contract.GetGeneralizedIndex.reference m a = gindexWalk (descriptorAt m a.type) (pathSteps m a.path) := by
    unfold Contract.GetGeneralizedIndex.reference
    rw [hdesc]
    exact (gindexWalk_eq m a.type hv desc hdesc _ (by
      intro x hx
      simp only [pathSteps, List.mem_map, List.mem_range] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact u64_lt _ _)).symm
  rw [Contract.GetGeneralizedIndex.spec_result]
  unfold Contract.GetGeneralizedIndex.result
  rw [href]
  cases gindexWalk (descriptorAt m a.type) (pathSteps m a.path) <;> exact Iff.rfl

end Ssz.Proofs.Reference.GindexWalk
