import SszProofs.X86_64.ssz_hash_tree_root.PubAgreeR

/-! **`Ssz.X86_64.ssz_hash_tree_root.publicTrace`**: two runs of `ssz_hash_tree_root` on
`alignedMachine` with the same public entry state and the same readable bytes have the same
reads, writes, calls and step count.

Both runs take the same branch at the size check (the size word and the root node's
`scratch` word are readable). The local parts have equal access lists (the block lemmas over
registers that hold public values); the `ssz_value_level` call parts by
`ssz_value_level.sameRunD` (agreement `callV_agree`); the `ssz_level_root` call parts by the
two-run induction at the tight bound with the narrow sets (`MerkleTight.rootPubT`, agreement
`callR_agree`). -/
set_option linter.constructorNameAsVariable false

namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)

variable {a : Args}

/-- From the two exits at label 90: LEAVE and `ret`. -/
theorem tail_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) {g₁ g₂ : Cpu} (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length := by
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, -, -, mW₁, E₁⟩ := h₁.post_x x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, -, -, mW₂, E₂⟩ := h₂.post_x x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run htr member e₁.link 0xf4 retI l_ret W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run htr member e₂.link 0xf4 retI l_ret W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E₁ E₂
    (fun i hi => (leave_plain _ _ i hi).2) (by
      rw [leave_access g₁ x₁.live, leave_access g₂ x₂.live, x₁.rsp, x₂.rsp, sp])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

/-- The two whole runs of `ssz_hash_tree_root` up to and with `ret`. -/
theorem pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (ba₁ : e₁.link.base.toNat % 8 = 0) (ba₂ : e₂.link.base.toNat % 8 = 0)
    (fl₁ : a.type + (descriptorAt m₁ a.type).fieldsOffset < 2 ^ 64)
    (fl₂ : a.type + (descriptorAt m₂ a.type).fieldsOffset < 2 ^ 64) :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length := by
  have hl : e₁.link = e₂.link := E.link
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  have hD := descSame h₁ ag
  have hR := rootAddr_same h₁ ag
  -- the head
  obtain ⟨tr0₁, u₁, P0₁, M₁, acc0₁, c0₁⟩ := h₁.head_x
  obtain ⟨tr0₂, u₂, P0₂, M₂, acc0₂, c0₂⟩ := h₂.head_x
  have S0 : SameObs e₁ e₂ (observe e₁.cpu (tr0₁.map Prod.snd)) (observe e₂.cpu (tr0₂.map Prod.snd)) :=
    SameObs.of_access E (by
      rw [acc0₁, acc0₂, enter_access e₁.cpu h₁.adm.live, enter_access e₂.cpu h₂.adm.live, E.rsp, hR])
      (by rw [c0₁, c0₂])
  simp only [big_same h₁ ag] at M₂
  by_cases hs : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · -- BUFFER_TOO_SMALL
    rw [if_pos hs] at M₁ M₂
    obtain ⟨tr1₁, g₁, P1₁, X₁, -, E1₁⟩ := h₁.err_x M₁
    obtain ⟨tr1₂, g₂, P1₂, X₂, -, E1₂⟩ := h₂.err_x M₂
    have S1 := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E E1₁ E1₂ (fun i hi => by simp at hi; subst hi; rfl)
      (by simp [observe, accessList, movE, accessOf_movImmD])
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := tail_same h₁ h₂ E X₁ X₂
    refine ⟨tr0₁ ++ (tr1₁ ++ y₁), F₁, tr0₂ ++ (tr1₂ ++ y₂), F₂,
      P0₁.run.append (P1₁.run.append Ry₁), by rw [P0₁.closes, P1₁.closes]; exact Cy₁,
      P0₂.run.append (P1₂.run.append Ry₂), by rw [P0₂.closes, P1₂.closes]; exact Cy₂,
      SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1 Sy), ?_⟩
    simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, Ly]
  · have hb₁ : Big m₁ a := hs
    have hb₂ : Big m₂ a := by show ¬_; rw [big_same h₁ ag]; exact hs
    rw [if_neg hs] at M₁ M₂
    -- SETUP_CTX
    obtain ⟨tr1₁, v₁, P1₁, C₁, E1₁⟩ := h₁.ctx_x M₁ hb₁
    obtain ⟨tr1₂, v₂, P1₂, C₂, E1₂⟩ := h₂.ctx_x M₂ hb₂
    have S1 := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E E1₁ E1₂ (fun i hi => (ctx_plain i hi).2) (by
      rw [ctx_access u₁ M₁.live, ctx_access u₂ M₂.live, M₁.rdi, M₂.rdi, M₁.rbp, M₂.rbp])
    -- TOP_SLOT and the arguments
    obtain ⟨tr2₁, w₁, P2₁, V₁, E2₁⟩ := h₁.slot_x C₁ hb₁
    obtain ⟨tr2₂, w₂, P2₂, V₂, E2₂⟩ := h₂.slot_x C₂ hb₂
    have S2 := ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E E2₁ E2₂
      (fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · exact (slot_plain i hi).2
        · exact (arg_plain i hi).2) (by
      rw [observe_append, observe_append, accessList_append, accessList_append, slot_access v₁ C₁.live,
        slot_access v₂ C₂.live, arg_access, arg_access, C₁.rsp, C₂.rsp, C₁.r12, C₂.r12, sp, hR])
    -- the `ssz_value_level` call
    obtain ⟨t3₁, f₁, -, P3₁, AV₁, X3₁, Ad3₁, en3₁⟩ := h₁.call_value_x hb₁ fl₁ w₁ V₁
    obtain ⟨t3₂, f₂, -, P3₂, AV₂, X3₂, Ad3₂, en3₂⟩ := h₂.call_value_x hb₂ fl₂ w₂ V₂
    have hn : slotN e₂ = slotN e₁ := by unfold slotN; rw [E.rsp]
    have hvl : CallSite.HashTreeRootCall.vlArgs m₂ a (slotN e₂) = CallSite.HashTreeRootCall.vlArgs m₁ a (slotN e₁) := by
      unfold CallSite.HashTreeRootCall.vlArgs; rw [hn, hD.root, Frame.nodeAddr_same hD]
    rw [hvl] at Ad3₂ en3₂
    obtain ⟨agV, eP, eF⟩ := callV_agree h₁ h₂ E ag hb₁ hb₂ V₁ V₂
    have ceV : SameEnv (cenvV e₁ w₁) (cenvV e₂ w₂) :=
      ⟨hl, by rw [h₁.cenvV_rsp w₁ V₁, h₂.cenvV_rsp w₂ V₂, E.rsp], rfl⟩
    have SV := ssz_value_level.sameRunD en3₁ en3₂ Ad3₁ Ad3₂ ceV agV eP eF X3₁ X3₂
    have S3 := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := callV) (i₂ := callV) SV ceV E rfl rfl
      (h₁.cstackV_sub w₁ V₁) (h₂.cstackV_sub w₂ V₂)
      (by simp only [callV, accessOf_call]; rw [V₁.rsp, V₂.rsp, sp])
      (by simp only [callName, callV]; rw [V₁.rip, V₂.rip, hl])
    have l3 : ((w₁.rip, callV) :: t3₁).length = ((w₂.rip, callV) :: t3₂).length := by simp [S3.2]
    -- the work size word and the arguments of `ssz_level_root`
    obtain ⟨tr4₁, x₁, P4₁, R₁, E4₁⟩ := h₁.work_x hb₁ AV₁
    obtain ⟨tr4₂, x₂, P4₂, R₂, E4₂⟩ := h₂.work_x hb₂ AV₂
    have S4 := ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E E4₁ E4₂ (fun i hi => (work_plain i hi).2) (by
      rw [work_access f₁ AV₁.live, work_access f₂ AV₂.live, AV₁.rbp, AV₂.rbp])
    -- the `ssz_level_root` call
    obtain ⟨t5₁, g₁, -, P5₁, AR₁, X5₁, Ad5₁, en5₁, F₁, z₁⟩ := h₁.call_root_x hb₁ fl₁ ba₁ x₁ R₁
    obtain ⟨t5₂, g₂, -, P5₂, AR₂, X5₂, Ad5₂, en5₂, F₂, z₂⟩ := h₂.call_root_x hb₂ fl₂ ba₂ x₂ R₂
    have lv : ∀ {m : Bytes} {x : Cpu}, CallSite.HashTreeRootCall.Facts m (mcR x) a →
        lvR (mcR x) (la m a) = CallSite.Measure.levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root :=
      fun F => levelsOf_same F.same _
    have hbR : MerkleTight.bR (mcR x₂) (la m₂ a) = MerkleTight.bR (mcR x₁) (la m₁ a) := by
      unfold MerkleTight.bR; rw [lv F₁, lv F₂, levelsOf_same hD, hD.root]
    have b1 := MerkleTight.bR_le _ _ en5₁
    have cs₂ := h₂.cstackR_sub x₂ R₂ _ (MerkleTight.bR_le _ _ en5₂)
    rw [hbR] at X5₂ Ad5₂ cs₂
    rw [la_same h₁ ag] at Ad5₂ en5₂
    have S5 := call_same (s₁ := x₁) (s₂ := x₂) (i₁ := callR) (i₂ := callR) (MerkleTight.rootPubT _ _ en5₁) en5₂
      Ad5₁ Ad5₂ ⟨hl, by rw [h₁.cenvR_rsp x₁ R₁, h₂.cenvR_rsp x₂ R₂, E.rsp], rfl⟩
      (callR_agree h₁ h₂ E ag hb₁ hb₂ R₁ R₂ F₁ z₁) X5₁ X5₂ E rfl rfl (h₁.cstackR_sub x₁ R₁ _ b1) cs₂
      (by simp only [callR, accessOf_call]; rw [R₁.rsp, R₂.rsp, sp])
      (by simp only [callName, callR]; rw [R₁.rip, R₂.rip, hl])
    have l5 : ((x₁.rip, callR) :: t5₁).length = ((x₂.rip, callR) :: t5₂).length := by simp [S5.2]
    -- `xor; jmp`, then label 90
    obtain ⟨tr6₁, k₁, P6₁, X₁, -, E6₁⟩ := h₁.ok_x AR₁
    obtain ⟨tr6₂, k₂, P6₂, X₂, -, E6₂⟩ := h₂.ok_x AR₂
    have S6 := ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E6₁ E6₂
      (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> rfl)
      (by simp [observe, accessList, zeroD, jmpI, accessOf_binRegReg, accessOf_jmp])
    obtain ⟨y₁, F₁', y₂, F₂', Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := tail_same h₁ h₂ E X₁ X₂
    refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ (((w₁.rip, callV) :: t3₁) ++ (tr4₁ ++ (((x₁.rip, callR) :: t5₁) ++
        (tr6₁ ++ y₁)))))), F₁',
      tr0₂ ++ (tr1₂ ++ (tr2₂ ++ (((w₂.rip, callV) :: t3₂) ++ (tr4₂ ++ (((x₂.rip, callR) :: t5₂) ++
        (tr6₂ ++ y₂)))))), F₂',
      P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append (P5₁.run.append
        (P6₁.run.append Ry₁)))))),
      by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes, P5₁.closes, P6₁.closes]; exact Cy₁,
      P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append (P5₂.run.append
        (P6₂.run.append Ry₂)))))),
      by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes, P5₂.closes, P6₂.closes]; exact Cy₂,
      SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1
        (SameObs.run_app P2₁.run P2₂.run S2 (SameObs.run_app P3₁.run P3₂.run S3.1
          (SameObs.run_app P4₁.run P4₂.run S4 (SameObs.run_app P5₁.run P5₂.run S5.1
            (SameObs.run_app P6₁.run P6₂.run S6 Sy)))))), ?_⟩
    simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, P4₁.len, P4₂.len,
      P6₁.len, P6₂.len, Ly, l3, l5]

/-- **`ssz_hash_tree_root` on x86-64: public trace.** Two runs on `alignedMachine` from
entries with the same public state and memories that agree on the readable bytes have the same
reads, writes, calls and step count. -/
theorem publicTrace : spec.PublicTrace alignedMachine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨⟨A₁, hb₁⟩, al₁⟩ := adm₁
  obtain ⟨⟨A₂, hb₂⟩, al₂⟩ := adm₂
  have h₁ : Setup e₁ m₁ a := ⟨ent₁, A₁, hb₁⟩
  have h₂ : Setup e₂ m₂ a := ⟨ent₂, A₂, hb₂⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L⟩ := pair h₁ h₂ (SameEnv.of_public same) (fun p hp => agree p hp id)
    al₁ al₂ (Ssz.Proofs.Reference.DescriptorEnd.HashTreeRoot.fields_nowrap ent₁)
    (Ssz.Proofs.Reference.DescriptorEnd.HashTreeRoot.fields_nowrap ent₂)
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact sameRun_of_obs S L

end Ssz.X86_64.ssz_hash_tree_root
