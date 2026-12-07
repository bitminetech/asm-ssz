import SszProofs.X86_64.ssz_encode_value.PubTwoTail

/-! `PubStepN` from the two-run pieces (`pubStepN_of_pieces`).

`TwoPieces` lists the pieces the assembly uses. `body_two`: both runs reach label 90 or label 280
with equal observations (dispatch, then the paths of `Setup.body_partial`, `part_run`, `run60`).
`pubAtN_of_pieces`: the tails and the `ret`, and the unique finished run of each call. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody PartAt partBody elemPre elemSlot InSpan)
set_option maxHeartbeats 4000000

/-- The pieces the assembly of `PubStepN` uses. -/
structure TwoPieces : Prop where
  disp : TwoDispatch
  leaf : TwoLeaf
  vec : TwoVec
  partHead : TwoPartHead
  partKinds : TwoPartKinds
  bits : TwoBits
  at60 : TwoAt60
  basic : TwoBasic
  elemExit : TwoElemExit
  elemLoop : TwoElemLoop
  fields : TwoFields
  varRun : TwoVarRun

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Both runs at label 90 with the walk's bytes, when the reference accepts. -/
theorem Pr.fin_of_done (P : Pr e₁ e₂ m₁ m₂ a) (acc : Accepts m₁ a) {t₁ t₂ : Cpu}
    (d₁ : Done e₁ m₁ a t₁ (W0 m₁ a)) (d₂ : Done e₂ m₂ a t₂ (W0 m₂ a)) : Fin2 e₁ e₂ m₁ m₂ a t₁ t₂ := by
  refine ⟨doneC_of_accepts d₁ acc, doneC_of_accepts d₂ ?_⟩
  obtain ⟨b, hb⟩ := acc
  exact ⟨b, by rw [P.walkC]; exact hb⟩

theorem fin_of_rest (H : TwoPieces) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {t₁ t₂ : Cpu}
    (R : Rest2 e₁ e₂ m₁ m₂ a t₁ t₂) : ∃ y₁ y₂, Two e₁ e₂ t₁ y₁ t₂ y₂ ∧ Fin2 e₁ e₂ m₁ m₂ a y₁ y₂ := by
  rcases R with ⟨v, F₁, F₂, hbd⟩ | ⟨ee, c, A, V₁, V₂, hbd, hs⟩
  · exact H.fields e₁ e₂ m₁ m₂ a P ihp v hbd t₁ t₂ F₁ F₂
  · exact H.varRun e₁ e₂ m₁ m₂ a P ihp ee c A hbd hs t₁ t₂ V₁ V₂

theorem finish (H : TwoPieces) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {s₁ s₂ t₁ t₂ : Cpu}
    (T : Two e₁ e₂ s₁ t₁ s₂ t₂) (F : FinRest2 e₁ e₂ m₁ m₂ a t₁ t₂) :
    ∃ y₁ y₂, Two e₁ e₂ s₁ y₁ s₂ y₂ ∧ Fin2 e₁ e₂ m₁ m₂ a y₁ y₂ := by
  rcases F with F | R
  · exact ⟨t₁, t₂, T, F⟩
  · obtain ⟨y₁, y₂, T', F'⟩ := fin_of_rest H P ihp R
    exact ⟨y₁, y₂, T.append T', F'⟩

/-- Label 60 in both runs. -/
theorem two_run60 (H : TwoPieces) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {ee c A : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A) {u₁ u₂ : Cpu}
    (L₁ : At60 e₁ m₁ a u₁ ee c (A % 2 ^ 64)) (L₂ : At60 e₂ m₂ a u₂ ee c (A % 2 ^ 64)) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ FinRest2 e₁ e₂ m₁ m₂ a t₁ t₂ := by
  have hee := P.h₁.elems_lt hbd
  obtain ⟨t₁, t₂, T0, cs⟩ := H.at60 e₁ e₂ m₁ m₂ a P ee c (A % 2 ^ 64) hee u₁ u₂ L₁ L₂
  rcases cs with ⟨hs, V₁, V₂⟩ | ⟨hes, hk, B₁, B₂⟩ | ⟨hes, hk, E₁, E₂⟩
  · exact ⟨t₁, t₂, T0, Or.inr (Or.inr ⟨ee, c, A, V₁, V₂, hbd, hs⟩)⟩
  · obtain ⟨fitb, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_basic_in P.h₁.dv P.h₁.slotValid hbd hes hk
    have fitb' : A + c * (nodeRec (D m₁ a) ee).sszSize < 2 ^ 64 := fitb
    rw [Nat.mod_eq_of_lt (by omega)] at B₁ B₂
    obtain ⟨t₃, t₄, T1, d₁, d₂⟩ := H.basic e₁ e₂ m₁ m₂ a P ee c A hbd hes hk t₁ t₂ B₁ B₂
    exact ⟨t₃, t₄, T0.append T1, Or.inl (P.fin_of_done (P.h₁.accepts_elems_fixed hbd hes) d₁ d₂)⟩
  · have hw : ∀ {e : Env} {m : Bytes}, Setup e m a → encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A →
        (nodeRec (D m a) ee).sszSize ≠ 0 → ¬(nodeRec (D m a) ee).kind ≤ kindBoolean →
        W0 m a = elemPre (D m a) (cw m a) ee A c .empty := by
      intro e m h hbd' hes' hk'
      rw [h.w0_elems hbd', Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp _ hes' hk']; rfl
    have hbd₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems ee c A := by rw [P.body]; exact hbd
    have hee₂ : ee < (D m₂ a).nodesCount := by rw [P.desc.nodesCount]; exact hee
    have hn : nodeRec (D m₂ a) ee = nodeRec (D m₁ a) ee := P.nodeRec hee
    have hes₂ : (nodeRec (D m₂ a) ee).sszSize ≠ 0 := by rw [hn]; exact hes
    have hk₂ : ¬(nodeRec (D m₂ a) ee).kind ≤ kindBoolean := by rw [hn]; exact hk
    rcases Nat.eq_zero_or_pos c with rfl | cpos
    · obtain ⟨t₃, t₄, T1, d₁, d₂⟩ := H.elemExit e₁ e₂ m₁ m₂ a P ee 0 (A % 2 ^ 64) t₁ t₂ E₁ E₂
      have hw' : ∀ {e : Env} {m : Bytes}, Setup e m a → encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee 0 A →
          (nodeRec (D m a) ee).sszSize ≠ 0 → ¬(nodeRec (D m a) ee).kind ≤ kindBoolean →
          W0 m a = elemPre (D m a) (cw m a) ee (A % 2 ^ 64) 0 .empty := by
        intro e m h hbd' hes' hk'
        rw [h.w0_elems hbd', Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp _ hes' hk']
        simp only [elemPre, List.range_zero, List.foldl_nil]
      refine ⟨t₃, t₄, T0.append T1, Or.inl (P.fin_of_done (P.h₁.accepts_elems_fixed hbd hes) ?_ ?_)⟩
      · rw [hw' P.h₁ hbd hes hk]; exact d₁
      · rw [hw' P.h₂ hbd₂ hes₂ hk₂]; exact d₂
    · have f0 := P.h₁.comp_fit hbd hes hk cpos
      rw [Nat.zero_mul, Nat.add_zero] at f0
      have hA : A < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hA] at E₁ E₂
      have hfit : ∀ k ≤ c, A + k * (nodeRec (D m₁ a) ee).memSize < 2 ^ 64 := by
        intro k hk'
        rcases Nat.eq_zero_or_pos k with rfl | kp
        · simpa using hA
        · have f1 := P.h₁.comp_fit hbd hes hk (k := k - 1) (by omega)
          have : (k - 1) * (nodeRec (D m₁ a) ee).memSize + (nodeRec (D m₁ a) ee).memSize =
              k * (nodeRec (D m₁ a) ee).memSize := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel kp]
          omega
      obtain ⟨t₃, t₄, T1, d₁, d₂⟩ := H.elemLoop e₁ e₂ m₁ m₂ a P ihp ee c A hbd hes hk hee hfit 0 t₁ t₂ E₁ E₂
      refine ⟨t₃, t₄, T0.append T1, Or.inl (P.fin_of_done (P.h₁.accepts_elems_fixed hbd hes) ?_ ?_)⟩
      · rw [hw P.h₁ hbd hes hk]; exact d₁
      · rw [hw P.h₂ hbd₂ hes₂ hk₂]; exact d₂

/-- Label 30 in both runs. -/
theorem two_part (H : TwoPieces) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {r b : Nat}
    (hrb : PartAt (slotRef m₁ a) (nd m₁ a) r b) {u₁ u₂ : Cpu} (A₁ : AtPart e₁ m₁ a u₁ r b)
    (A₂ : AtPart e₂ m₂ a u₂ r b) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ FinRest2 e₁ e₂ m₁ m₂ a t₁ t₂ := by
  obtain ⟨t₁, t₂, T0, P₁, P₂, f₁, f₂⟩ := H.partHead e₁ e₂ m₁ m₂ a P r b hrb u₁ u₂ A₁ A₂
  obtain ⟨w0, hbody⟩ := P.h₁.w0_part hrb
  obtain ⟨t₃, t₄, T1, cs⟩ := H.partKinds e₁ e₂ m₁ m₂ a P r b hrb t₁ t₂ P₁ P₂ f₁ f₂
  have T01 := T0.append T1
  rcases cs with ⟨k9, F₁, F₂⟩ | ⟨k4, d₁, d₂⟩ | ⟨k6, Q₁, Q₂⟩ | ⟨k9, k4, k6, L₁, L₂⟩
  · refine ⟨_, _, T01, Or.inr (Or.inl ⟨_, F₁, F₂, ?_⟩)⟩
    rw [hbody]; unfold partBody; rw [if_pos k9]
  · exact ⟨_, _, T01, Or.inl (P.fin_of_done (P.h₁.accepts_byteList hrb k4) d₁ d₂)⟩
  · obtain ⟨t₅, t₆, T2, d₁, d₂⟩ := H.bits e₁ e₂ m₁ m₂ a P r b hrb k6 t₃ t₄ Q₁ Q₂
    exact ⟨_, _, T01.append T2, Or.inl (P.fin_of_done (P.h₁.accepts_bitList hrb k6) d₁ d₂)⟩
  · have hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) =
        .elems (nd m₁ a).element (partCount m₁ r) (b + partOffset m₁ r) := by
      rw [hbody]; unfold partBody; rw [if_neg k9, if_neg k4, if_neg k6]
    obtain ⟨t₅, t₆, T2, F⟩ := two_run60 H P ihp hbd L₁ L₂
    exact ⟨_, _, T01.append T2, F⟩

/-- Every call in both runs: label 90 or label 280 with equal observations. -/
theorem body_two (H : TwoPieces) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) :
    ∃ t₁ t₂, Two e₁ e₂ e₁.cpu t₁ e₂.cpu t₂ ∧ Fin2 e₁ e₂ m₁ m₂ a t₁ t₂ := by
  have hf0 : ∀ (hf : (sl m₁ a).form ≠ 0), (slotRef m₁ a).form ≠ formPlace := fun hf => hf
  obtain ⟨t₁, t₂, T0, cs⟩ := H.disp e₁ e₂ m₁ m₂ a P
  rcases cs with ⟨hf, hk, F₁, F₂⟩ | ⟨hf, hk, P₁, P₂⟩ | ⟨hf, hs, P₁, P₂⟩ | ⟨hf, hs, hk, F₁, F₂⟩ |
    ⟨hf, hs, hv, V₁, V₂⟩ | ⟨hf, hs, hk, hv, Lf₁, Lf₂⟩
  · have hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields (sl m₁ a).p := by
      unfold encBody; rw [if_pos (hf0 hf), if_pos hk]
    obtain ⟨y₁, y₂, T1, F⟩ := H.fields e₁ e₂ m₁ m₂ a P ihp _ hbd t₁ t₂ F₁ F₂
    exact ⟨y₁, y₂, T0.append T1, F⟩
  · obtain ⟨y₁, y₂, T1, F⟩ := two_part H P ihp (Or.inl ⟨hf0 hf, hk, rfl, rfl⟩) P₁ P₂
    exact finish H P ihp (T0.append T1) F
  · obtain ⟨y₁, y₂, T1, F⟩ := two_part H P ihp (Or.inr ⟨hf, hs, rfl, rfl⟩) P₁ P₂
    exact finish H P ihp (T0.append T1) F
  · have hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields (sl m₁ a).p := by
      have hf' : ¬(slotRef m₁ a).form ≠ formPlace := fun c => c hf
      unfold encBody; rw [if_neg hf', if_neg hs, if_pos hk]
    obtain ⟨y₁, y₂, T1, F⟩ := H.fields e₁ e₂ m₁ m₂ a P ihp _ hbd t₁ t₂ F₁ F₂
    exact ⟨y₁, y₂, T0.append T1, F⟩
  · obtain ⟨y₁, y₂, T1, L₁, L₂, hbd⟩ := H.vec e₁ e₂ m₁ m₂ a P hf hs (by rw [hv]; decide) hv t₁ t₂ V₁ V₂
    have pl : (sl m₁ a).p < 2 ^ 64 := u64_lt _ _
    rw [← Nat.mod_eq_of_lt pl] at L₁ L₂
    obtain ⟨z₁, z₂, T2, F⟩ := two_run60 H P ihp hbd L₁ L₂
    exact finish H P ihp ((T0.append T1).append T2) F
  · obtain ⟨y₁, y₂, T1, d₁, d₂⟩ := H.leaf e₁ e₂ m₁ m₂ a P hf hs hk hv t₁ t₂ Lf₁ Lf₂
    exact ⟨y₁, y₂, T0.append T1, P.fin_of_done (P.h₁.accepts_leaf hf hs hk hv) d₁ d₂⟩

/-- The tails and the `ret`: two whole finished runs with equal observations. -/
theorem whole_two (H : TwoPieces) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) :
    ∃ Y₁ F₁ Y₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu Y₁ F₁ ∧ closes 0 Y₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu Y₂ F₂ ∧ closes 0 Y₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (Y₁.map Prod.snd)) (observe e₂.cpu (Y₂.map Prod.snd)) ∧ Y₁.length = Y₂.length := by
  obtain ⟨t₁, t₂, T, D₁, D₂⟩ := body_two H P ihp
  have tail : ∃ W₁ W₂, Two e₁ e₂ t₁ W₁ t₂ W₂ ∧ TailEnd e₁ W₁ ∧ TailEnd e₂ W₂ := by
    generalize hR : encodeWalkC (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = R at D₁
    have D₂' : DoneC e₂ m₂ a t₂ R := by rw [← hR, ← P.walkC]; exact D₂
    cases R with
    | error c =>
      rw [DoneC_err] at D₁ D₂'
      exact tail_ref P D₁.base D₂'.base D₁.rip D₂'.rip
    | ok bytes =>
      rw [DoneC_ok] at D₁ D₂'
      exact tail_done P D₁.base D₂'.base D₁.rip D₂'.rip
  obtain ⟨W₁, W₂, Tl, E₁, E₂⟩ := tail
  obtain ⟨x₁, x₂, n, R₁, R₂, S⟩ := T
  obtain ⟨y₁, y₂, k, Q₁, Q₂, S'⟩ := Tl
  obtain ⟨lW₁, pW₁, rW₁, tW₁⟩ := E₁
  obtain ⟨lW₂, pW₂, rW₂, tW₂⟩ := E₂
  have B₁ := R₁.append Q₁
  have B₂ := R₂.append Q₂
  have retAcc : ∀ W : Cpu, accessList [(W, i975)] = [⟨false, W.regs.get .rsp, 8⟩] := by
    intro W; simp [accessList, accessOf_ret]
  refine ⟨(x₁ ++ y₁) ++ [(W₁.rip, i975)], _, (x₂ ++ y₂) ++ [(W₂.rip, i975)], _,
    B₁.run.append (one_run e₁.link 975 i975 l975 W₁ pW₁ lW₁ tW₁), by rw [B₁.closes 0 _]; rfl,
    B₂.run.append (one_run e₂.link 975 i975 l975 W₂ pW₂ lW₂ tW₂), by rw [B₂.closes 0 _]; rfl, ?_, ?_⟩
  · refine SameObs.run_app' B₁.run B₂.run (SameObs.run_app' R₁.run R₂.run S S') ?_
    have o₁ : observe W₁ (([(W₁.rip, i975)] : List (Val × Instr)).map Prod.snd) = [(W₁, i975)] := rfl
    have o₂ : observe W₂ (([(W₂.rip, i975)] : List (Val × Instr)).map Prod.snd) = [(W₂, i975)] := rfl
    rw [o₁, o₂]
    refine SameObs.of_access P.E ?_ ?_
    · rw [retAcc, retAcc, rW₁, rW₂, P.E.rsp]
    · simp [Machine.calls, callName, i975]
  · simp [R₁.len, R₂.len, Q₁.len, Q₂.len]

/-- `PubAtN` at an entry from the pieces and the induction hypothesis on the levels. -/
theorem pubAtN_of_pieces (H : TwoPieces) (m : Bytes) (a : Args) (ent : Ssz.Contract.EncodeValue.entry m a)
    (ihp : ChildPub m a) : PubAtN m a := by
  intro e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ same ag ex₁ ex₂
  have h₁ : Setup e₁ m a := ⟨ent, adm₁.1, adm₁.2, lv_pos ent⟩
  have h₂ : Setup e₂ m₂ a := ⟨ent₂, adm₂.1, adm₂.2, lv_pos ent₂⟩
  have P : Pr e₁ e₂ m m₂ a := ⟨h₁, h₂, same, ag⟩
  obtain ⟨Y₁, F₁, Y₂, F₂, R₁, c₁, R₂, c₂, S, hl⟩ := whole_two H P ihp
  obtain ⟨T₁, r1, cl₁, rfl⟩ := ex₁
  obtain ⟨T₂, r2, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique r1 cl₁ R₁ c₁
  obtain ⟨rfl, rfl⟩ := finished_unique r2 cl₂ R₂ c₂
  exact ⟨S.1 false, S.1 true, S.2, hl⟩

/-- **`PubStepN`** from the two-run pieces. -/
theorem pubStepN_of_pieces (H : TwoPieces) : PubStepN := by
  intro n ih m a ent hlt
  exact pubAtN_of_pieces H m a ent (fun m' a' ent' lt => ih m' a' ent' (by omega))

end

end Ssz.X86_64.ssz_encode_value
