import SszProofs.X86_64.ssz_level_leaf.PubAgree

/-! `LeafPubStep`: the two-run induction step of `ssz_level_leaf`.

Both runs decompose as ENTER and the pre block (12), `cmp`/`jne` (2), then
- a packed level: the packed path (`packed_x`: `14 + (count + 1) + 1` instructions, the
  count, source and target from the `Level` fields, the index and `out`);
- a level of values: the child block (5), the `ssz_child_level` call (`publicTraceN`,
  agreement `rdC_agree`), the root block (7), the `ssz_level_root` call (the induction
  hypothesis, agreement `rdR_agree`);
then the post part (8) and `ret`. Both runs take the same branch: the mode is a `Level`
field, equal in both memories. After the child call, `test`/`je` (2) take the value path (the
root block and the `ssz_level_root` call) or the gap path (the gap block, four stores, and `jmp`):
`childGap` is a function of the descriptor, the `Level` and the index, equal in both runs. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Reference Ssz.Proofs.Reference.CallSite
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

variable {a : Args}

/-- The two whole runs of `ssz_level_leaf` up to and with `ret`. -/
theorem pair (J : ∀ n, Joint n) (n : Nat) (ih : QP n) {e₁ e₂ : Env} {m₁ m₂ : Bytes}
    (h₁ : Setup e₁ m₁ a (bLeaf m₁ a)) (h₂ : Setup e₂ m₂ a (bLeaf m₂ a))
    (hμ₁ : MeasureP.measure4 (D m₁ a) a.node .leaf < n + 1)
    (hμ₂ : MeasureP.measure4 (D m₂ a) a.node .leaf < n + 1)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length := by
  have ent := h₁.entry
  have hl : e₁.link = e₂.link := E.link
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  have hL := L_same ent ag
  have hI := idx_same ent ag
  have hD := desc_agree ent.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hG : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = childGap (D m₁ a) (L m₁ a) (idx m₁ a) := by
    rw [hL, hI]; exact Frame.childGap_same hD _ _
  -- ENTER, pre, `cmp`/`jne`
  obtain ⟨tr0₁, u₁, P0₁, A0₁, acc0₁, c0₁⟩ := h₁.pre_acc
  obtain ⟨tr0₂, u₂, P0₂, A0₂, acc0₂, c0₂⟩ := h₂.pre_acc
  have S0 : SameObs e₁ e₂ (observe e₁.cpu (tr0₁.map Prod.snd)) (observe e₂.cpu (tr0₂.map Prod.snd)) :=
    SameObs.of_access E (by rw [acc0₁, acc0₂, E.rsp]) (by rw [c0₁, c0₂])
  obtain ⟨tr1₁, v₁, P1₁, A1₁, acc1₁, c1₁⟩ := h₁.dispatch_acc A0₁
  obtain ⟨tr1₂, v₂, P1₂, A1₂, acc1₂, c1₂⟩ := h₂.dispatch_acc A0₂
  have S1 := SameObs.of_access E (acc1₁.trans acc1₂.symm) (c1₁.trans c1₂.symm)
  by_cases hm : (L m₁ a).mode = modePacked
  · -- the packed path
    have hm₂ : (L m₂ a).mode = modePacked := by rw [hL]; exact hm
    rw [if_pos hm] at A1₁
    rw [if_pos hm₂] at A1₂
    obtain ⟨tr2₁, g₁, P2₁, X₁, acc2₁, c2₁⟩ := h₁.packed_x A1₁ hm
    obtain ⟨tr2₂, g₂, P2₂, X₂, acc2₂, c2₂⟩ := h₂.packed_x A1₂ hm₂
    have S2 := SameObs.of_access E (by rw [acc2₁, acc2₂, hL, hI]) (c2₁.trans c2₂.symm)
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := tail_same h₁ h₂ E X₁ X₂
    refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ y₁)), F₁, tr0₂ ++ (tr1₂ ++ (tr2₂ ++ y₂)), F₂,
      P0₁.run.append (P1₁.run.append (P2₁.run.append Ry₁)), by rw [P0₁.closes, P1₁.closes, P2₁.closes]; exact Cy₁,
      P0₂.run.append (P1₂.run.append (P2₂.run.append Ry₂)), by rw [P0₂.closes, P1₂.closes, P2₂.closes]; exact Cy₂,
      SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1
        (SameObs.run_app P2₁.run P2₂.run S2 Sy)), ?_⟩
    simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, Ly, hL, hI]
  · -- a level of values
    have hm₂ : (L m₂ a).mode ≠ modePacked := by rw [hL]; exact hm
    rw [if_neg hm] at A1₁
    rw [if_neg hm₂] at A1₂
    obtain ⟨tr2₁, w₁, P2₁, AC₁, acc2₁, c2₁⟩ := h₁.childb_acc A1₁
    obtain ⟨tr2₂, w₂, P2₂, AC₂, acc2₂, c2₂⟩ := h₂.childb_acc A1₂
    have S2 := SameObs.of_access E (acc2₁.trans acc2₂.symm) (c2₁.trans c2₂.symm)
    -- the `ssz_child_level` call
    obtain ⟨t3₁, f₁, P3₁, AF₁, X3₁, Ad3₁, en3₁⟩ := h₁.call_child_x w₁ AC₁ hm
    obtain ⟨t3₂, f₂, P3₂, AF₂, X3₂, Ad3₂, en3₂⟩ := h₂.call_child_x w₂ AC₂ hm₂
    have spC : SameEnv (cenvC e₁ w₁) (cenvC e₂ w₂) :=
      ⟨hl, by rw [h₁.cenvC_rsp w₁ AC₁, h₂.cenvC_rsp w₂ AC₂, E.rsp], rfl⟩
    have SC := ssz_child_level.publicTraceN en3₁ en3₂ Ad3₁ Ad3₂ spC (rdC_agree h₁ h₂ E ag AC₁ AC₂) X3₁ X3₂
    have S3 := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := callC) (i₂ := callC) SC spC E rfl rfl
      (h₁.cstackC_sub w₁ AC₁) (h₂.cstackC_sub w₂ AC₂)
      (by simp only [callC, accessOf_call]; rw [AC₁.rsp, AC₂.rsp, sp])
      (by simp only [callName, callC]; rw [AC₁.rip, AC₂.rip, hl])
    have l3 : ((w₁.rip, callC) :: t3₁).length = ((w₂.rip, callC) :: t3₂).length := by simp [S3.2]
    -- `test`/`je`
    obtain ⟨bv₁, bg₁⟩ := h₁.branch_acc AF₁
    obtain ⟨bv₂, bg₂⟩ := h₂.branch_acc AF₂
    by_cases hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = true
    · -- the gap path
      have hg₂ : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = true := by rw [hG]; exact hg
      obtain ⟨tr4₁, x₁, P4₁, AG₁, acc4₁, c4₁⟩ := bg₁ hg
      obtain ⟨tr4₂, x₂, P4₂, AG₂, acc4₂, c4₂⟩ := bg₂ hg₂
      have S4 := SameObs.of_access E (acc4₁.trans acc4₂.symm) (c4₁.trans c4₂.symm)
      obtain ⟨tr5₁, g₁, P5₁, X₁, -, -, -, acc5₁, c5₁⟩ := h₁.gap_acc AG₁ hm
      obtain ⟨tr5₂, g₂, P5₂, X₂, -, -, -, acc5₂, c5₂⟩ := h₂.gap_acc AG₂ hm₂
      have S5 := SameObs.of_access E (by rw [acc5₁, acc5₂]) (c5₁.trans c5₂.symm)
      obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := tail_same h₁ h₂ E X₁ X₂
      refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ (((w₁.rip, callC) :: t3₁) ++ (tr4₁ ++ (tr5₁ ++ y₁))))), F₁,
        tr0₂ ++ (tr1₂ ++ (tr2₂ ++ (((w₂.rip, callC) :: t3₂) ++ (tr4₂ ++ (tr5₂ ++ y₂))))), F₂,
        P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append (P5₁.run.append Ry₁))))),
        by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes, P5₁.closes]; exact Cy₁,
        P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append (P5₂.run.append Ry₂))))),
        by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes, P5₂.closes]; exact Cy₂,
        SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1
          (SameObs.run_app P2₁.run P2₂.run S2 (SameObs.run_app P3₁.run P3₂.run S3.1
            (SameObs.run_app P4₁.run P4₂.run S4 (SameObs.run_app P5₁.run P5₂.run S5 Sy))))), ?_⟩
      simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, P4₁.len, P4₂.len,
        P5₁.len, P5₂.len, Ly, l3]
    · -- the value path
      have hg' : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false := by simpa using hg
      have hg₂ : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = false := by rw [hG]; exact hg'
      obtain ⟨tr4₁, f₁', P4₁, AB₁, acc4₁, c4₁⟩ := bv₁ hg'
      obtain ⟨tr4₂, f₂', P4₂, AB₂, acc4₂, c4₂⟩ := bv₂ hg₂
      have S4' := SameObs.of_access E (acc4₁.trans acc4₂.symm) (c4₁.trans c4₂.symm)
      -- the root block
      obtain ⟨tr4₁', x₁, P4₁', AR₁, acc4₁', c4₁'⟩ := h₁.rootb_acc AB₁ hm
      obtain ⟨tr4₂', x₂, P4₂', AR₂, acc4₂', c4₂'⟩ := h₂.rootb_acc AB₂ hm₂
      have S4 := SameObs.of_access E (acc4₁'.trans acc4₂'.symm) (c4₁'.trans c4₂'.symm)
      -- the `ssz_level_root` call
      have rs₁ := h₁.root_setup x₁ AR₁ hm
      have rs₂ := h₂.root_setup x₂ AR₂ hm₂
      have ok₁ := root_ok J n m₁ a ent hμ₁ hm hg' _ rs₁
      have ok₂ := root_ok J n m₂ a h₂.entry hμ₂ hm₂ hg₂ _ rs₂
      have cs₂ := h₂.cstackR_sub x₂ AR₂ _ ok₂.2.1
      obtain ⟨t5₁, g₁, P5₁, X5₁, Ex5₁, Ad5₁, en5₁⟩ := h₁.call_root_x x₁ AR₁ hm hg' _ bRoot stRoot
        (fun mc _ hs => ⟨(root_ok J n m₁ a ent hμ₁ hm hg' mc hs).1, (root_ok J n m₁ a ent hμ₁ hm hg' mc hs).2.1,
          (root_ok J n m₁ a ent hμ₁ hm hg' mc hs).2.2.1⟩)
      obtain ⟨t5₂, g₂, P5₂, X5₂, Ex5₂, Ad5₂, en5₂⟩ := h₂.call_root_x x₂ AR₂ hm₂ hg₂ _ bRoot stRoot
        (fun mc _ hs => ⟨(root_ok J n m₂ a h₂.entry hμ₂ hm₂ hg₂ mc hs).1, (root_ok J n m₂ a h₂.entry hμ₂ hm₂ hg₂ mc hs).2.1,
          (root_ok J n m₂ a h₂.entry hμ₂ hm₂ hg₂ mc hs).2.2.1⟩)
      have hla := la_same ent ag
      have hb : bRoot (mcR x₂) (la m₂ a) = bRoot (mcR x₁) (la m₁ a) := by
        unfold bRoot; rw [ok₂.2.2.2.2.2, ok₁.2.2.2.2.2, childOf_same ent ag, levelsOf_same hD]
      rw [hb] at Ex5₂ Ad5₂ cs₂
      rw [hla] at Ad5₂ en5₂
      have S5 := call_same (s₁ := x₁) (s₂ := x₂) (i₁ := callR) (i₂ := callR) (ih.2.2.2 _ _ en5₁ ok₁.2.2.2.2.1) en5₂
        Ad5₁ Ad5₂ ⟨hl, by rw [h₁.cenvR_rsp x₁ AR₁, h₂.cenvR_rsp x₂ AR₂, E.rsp], rfl⟩
        (rdR_agree h₁ h₂ E ag hm hg' AR₁ AR₂) Ex5₁ Ex5₂ E rfl rfl (h₁.cstackR_sub x₁ AR₁ _ ok₁.2.1) cs₂
        (by simp only [callR, accessOf_call]; rw [AR₁.rsp, AR₂.rsp, sp])
        (by simp only [callName, callR]; rw [AR₁.rip, AR₂.rip, hl])
      have l5 : ((x₁.rip, callR) :: t5₁).length = ((x₂.rip, callR) :: t5₂).length := by simp [S5.2]
      obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := tail_same h₁ h₂ E X5₁ X5₂
      refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ (((w₁.rip, callC) :: t3₁) ++ (tr4₁ ++ (tr4₁' ++
          (((x₁.rip, callR) :: t5₁) ++ y₁)))))), F₁,
        tr0₂ ++ (tr1₂ ++ (tr2₂ ++ (((w₂.rip, callC) :: t3₂) ++ (tr4₂ ++ (tr4₂' ++
          (((x₂.rip, callR) :: t5₂) ++ y₂)))))), F₂,
        P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append (P4₁'.run.append
          (P5₁.run.append Ry₁)))))),
        by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes, P4₁'.closes, P5₁.closes]; exact Cy₁,
        P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append (P4₂'.run.append
          (P5₂.run.append Ry₂)))))),
        by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes, P4₂'.closes, P5₂.closes]; exact Cy₂,
        SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1
          (SameObs.run_app P2₁.run P2₂.run S2 (SameObs.run_app P3₁.run P3₂.run S3.1
            (SameObs.run_app P4₁.run P4₂.run S4' (SameObs.run_app P4₁'.run P4₂'.run S4
              (SameObs.run_app P5₁.run P5₂.run S5.1 Sy)))))), ?_⟩
      simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, P4₁.len, P4₂.len,
        P4₁'.len, P4₂'.len, Ly, l3, l5]

end Ssz.X86_64.ssz_level_leaf

namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.Bounds

/-- **The two-run induction step of `ssz_level_leaf`.** It takes the equality joint induction `J`
(the `ssz_level_root` callee runs under its `EqualAt`). -/
theorem leaf_pub (J : ∀ n, Joint n) : LeafPubStep := by
  intro n ih m₁ a ent₁ hμ e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ E ag ex₁ ex₂
  have hD := desc_agree ent₁.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hμ₂ : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelLeaf.D m₂ a) a.node .leaf < n + 1 := by
    unfold LevelLeaf.D; rw [measure4_same hD]; exact hμ
  have big : ∀ m, LevelLeaf.entry m a → 168 ≤ bLeaf m a := fun m ent => by
    have := (leaf_stackT ent).1
    have hl : 1 ≤ leafLv m a := this
    unfold bLeaf tL; omega
  have h₁ : ssz_level_leaf.Setup e₁ m₁ a (bLeaf m₁ a) := ⟨ent₁, adm₁.1, adm₁.2, big m₁ ent₁⟩
  have h₂ : ssz_level_leaf.Setup e₂ m₂ a (bLeaf m₂ a) := ⟨ent₂, adm₂.1, adm₂.2, big m₂ ent₂⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L⟩ := ssz_level_leaf.pair J n ih h₁ h₂ hμ hμ₂ E ag
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact sameRun_of_obs S L

end Ssz.X86_64.MerkleRec
