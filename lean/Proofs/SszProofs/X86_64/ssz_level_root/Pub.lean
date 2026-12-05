import SszProofs.X86_64.ssz_level_root.PubAgree

/-! `RootPubStep`: the two-run induction step of `ssz_level_root`.

Both runs decompose as head (19), `ssz_subtree_root` call, `cmp`/`je` (2), then either
nothing or the mix block (9) and the `ssz_hash_pair` call, then the post part (8) and `ret`.
The local parts have the same access lists (`head_acc`, `mid_acc`, `mix_acc`, `post_acc`);
the subtree call parts by the induction hypothesis (`call_same`, agreement `rdS_agree`); the
hash call parts by `ssz_hash_pair.publicTrace_ctx` (agreement `ctx_agree`). Both runs take the
same branch: the mix-in flag is a `Level` field, equal in both memories. -/
namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine

/-- `SameObs` over two parts that follow each other. -/
theorem SameObs.run_app {e₁ e₂ : Env} {s₁ s₂ t₁ t₂ : Cpu} {x₁ x₂ y₁ y₂ : List (Val × Instr)}
    (r₁ : Ssz.X86_64.Run e₁.link s₁ x₁ t₁) (r₂ : Ssz.X86_64.Run e₂.link s₂ x₂ t₂)
    (h : SameObs e₁ e₂ (observe s₁ (x₁.map Prod.snd)) (observe s₂ (x₂.map Prod.snd)))
    (k : SameObs e₁ e₂ (observe t₁ (y₁.map Prod.snd)) (observe t₂ (y₂.map Prod.snd))) :
    SameObs e₁ e₂ (observe s₁ ((x₁ ++ y₁).map Prod.snd)) (observe s₂ ((x₂ ++ y₂).map Prod.snd)) := by
  rw [List.map_append, observe_append, Run.final r₁, List.map_append, observe_append, Run.final r₂]
  exact h.append k

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference

variable {a : Args}

/-- From the two exits at label 90: the post part and `ret`. -/
theorem tail_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) {g₁ g₂ : Cpu} (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length := by
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, -, -, mW₁, acc₁, c₁⟩ := h₁.post_acc x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, -, -, mW₂, acc₂, c₂⟩ := h₂.post_acc x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run lr member e₁.link 0x90 retI l_ret W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run lr member e₂.link 0x90 retI l_ret W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (SameObs.of_access E (by rw [acc₁, acc₂, sp]) (by rw [c₁, c₂])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

/-- The two whole runs of `ssz_level_root` up to and with `ret`. -/
theorem pair (n : Nat) (ih : QP n) {e₁ e₂ : Env} {m₁ m₂ : Bytes}
    (h₁ : Setup e₁ m₁ a (bR m₁ a)) (h₂ : Setup e₂ m₂ a (bR m₂ a))
    (hμ₁ : CallSite.Measure.measure (D m₁ a) a.node .root < n + 1)
    (hμ₂ : CallSite.Measure.measure (D m₂ a) a.node .root < n + 1)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) (hL : L m₂ a = L m₁ a) (hlv : lvR m₂ a = lvR m₁ a) :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length := by
  have hl : e₁.link = e₂.link := E.link
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  obtain ⟨tr0₁, u₁, P0₁, A₁, acc0₁, c0₁⟩ := h₁.head_acc
  obtain ⟨tr0₂, u₂, P0₂, A₂, acc0₂, c0₂⟩ := h₂.head_acc
  have S0 : SameObs e₁ e₂ (observe e₁.cpu (tr0₁.map Prod.snd)) (observe e₂.cpu (tr0₂.map Prod.snd)) :=
    SameObs.of_access E (by rw [acc0₁, acc0₂, E.rsp]) (by rw [c0₁, c0₂])
  -- the `ssz_subtree_root` call
  have hrS : rS e₂ = rS e₁ := by unfold rS; rw [E.rsp]
  obtain ⟨eq₁, bb₁, st₁, en₁, mu₁, bv₁⟩ := sub_ok n m₁ a h₁.entry hμ₁ _ _ (h₁.range_setup u₁ A₁)
  obtain ⟨eq₂, bb₂, st₂, en₂, mu₂, bv₂⟩ := sub_ok n m₂ a h₂.entry hμ₂ _ _ (h₂.range_setup u₂ A₂)
  obtain ⟨t1₁, f₁, -, P1₁, Af₁, X₁, Ad₁⟩ := h₁.call_run_x u₁ A₁ bS sbS _ eq₁ bb₁ st₁
  obtain ⟨t1₂, f₂, -, P1₂, Af₂, X₂, Ad₂⟩ := h₂.call_run_x u₂ A₂ bS sbS _ eq₂ bb₂ st₂
  have cs₂ := h₂.cstackS_sub u₂ A₂ _ bb₂
  rw [hrS] at X₂ Ad₂ en₂ bv₂ cs₂
  have S1 := call_same (s₁ := u₁) (s₂ := u₂) (i₁ := callS) (i₂ := callS) (ih.2.1 _ _ en₁ mu₁) en₂ Ad₁ Ad₂
    ⟨hl, by rw [h₁.cenvS_rsp u₁ A₁, h₂.cenvS_rsp u₂ A₂, E.rsp], by
      show bS _ _ = bS _ _; rw [bv₁, bv₂, hlv]⟩
    (rdS_agree h₁ h₂ E ag hL A₁ A₂) X₁ X₂ E rfl rfl (h₁.cstackS_sub u₁ A₁ _ bb₁) cs₂
    (by simp only [callS, accessOf_call]; rw [A₁.rsp, A₂.rsp, sp])
    (by simp only [callName, callS]; rw [A₁.rip, A₂.rip, hl])
  -- `cmp`/`je`
  obtain ⟨tr2₁, P2₁, acc2₁, c2₁⟩ := h₁.mid_acc Af₁
  obtain ⟨tr2₂, P2₂, acc2₂, c2₂⟩ := h₂.mid_acc Af₂
  have S2 := SameObs.of_access E (acc2₁.trans acc2₂.symm) (c2₁.trans c2₂.symm)
  have l1 : (((u₁.rip, callS) :: t1₁)).length = (((u₂.rip, callS) :: t1₂)).length := by simp [S1.2]
  by_cases hm : (L m₁ a).mixin = 0
  · have hm₂ : (L m₂ a).mixin = 0 := by rw [hL]; exact hm
    rw [if_pos hm] at P2₁
    rw [if_pos hm₂] at P2₂
    have x₁ : Exit e₁ {f₁ with rip := pcAt e₁.link 0x80, flags := Flags.sub .q (nv (L m₁ a).mixin) 0 f₁.flags} :=
      ⟨Af₁.live, Af₁.text, by show (Flags.sub _ _ _ _).df = _; rw [df_sub]; exact Af₁.df, rfl, Af₁.rsp, Af₁.saved⟩
    have x₂ : Exit e₂ {f₂ with rip := pcAt e₂.link 0x80, flags := Flags.sub .q (nv (L m₂ a).mixin) 0 f₂.flags} :=
      ⟨Af₂.live, Af₂.text, by show (Flags.sub _ _ _ _).df = _; rw [df_sub]; exact Af₂.df, rfl, Af₂.rsp, Af₂.saved⟩
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := tail_same h₁ h₂ E x₁ x₂
    refine ⟨tr0₁ ++ (((u₁.rip, callS) :: t1₁) ++ (tr2₁ ++ y₁)), F₁, tr0₂ ++ (((u₂.rip, callS) :: t1₂) ++ (tr2₂ ++ y₂)), F₂,
      P0₁.run.append (P1₁.run.append (P2₁.run.append Ry₁)), by rw [P0₁.closes, P1₁.closes, P2₁.closes]; exact Cy₁,
      P0₂.run.append (P1₂.run.append (P2₂.run.append Ry₂)), by rw [P0₂.closes, P1₂.closes, P2₂.closes]; exact Cy₂,
      SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1.1
        (SameObs.run_app P2₁.run P2₂.run S2 Sy)), ?_⟩
    simp only [List.length_append, P0₁.len, P0₂.len, P2₁.len, P2₂.len, Ly, l1]
  · have hm₂ : (L m₂ a).mixin ≠ 0 := by rw [hL]; exact hm
    rw [if_neg hm] at P2₁
    rw [if_neg hm₂] at P2₂
    obtain ⟨tr3₁, v₁, P3₁, AH₁, acc3₁, c3₁⟩ :=
      h₁.mix_acc Af₁ (Flags.sub .q (nv (L m₁ a).mixin) 0 f₁.flags) (by rw [df_sub]; exact Af₁.df)
    obtain ⟨tr3₂, v₂, P3₂, AH₂, acc3₂, c3₂⟩ :=
      h₂.mix_acc Af₂ (Flags.sub .q (nv (L m₂ a).mixin) 0 f₂.flags) (by rw [df_sub]; exact Af₂.df)
    have S3 := SameObs.of_access E (by rw [acc3₁, acc3₂, sp]) (c3₁.trans c3₂.symm)
    obtain ⟨t4₁, g₁, -, P4₁, AG₁, X4₁, eH₁, aH₁⟩ := h₁.hash_run_x AH₁ h₁.ctxApart hm
    obtain ⟨t4₂, g₂, -, P4₂, AG₂, X4₂, eH₂, aH₂⟩ := h₂.hash_run_x AH₂ h₂.ctxApart hm₂
    have hxH : xH e₂ = xH e₁ := by unfold xH; rw [E.rsp]
    rw [hxH] at eH₂ aH₂
    have SH := ssz_hash_pair.publicTrace_ctx eH₁ eH₂ aH₁ aH₂
      ⟨hl, by rw [h₁.cenvH_rsp AH₁, h₂.cenvH_rsp AH₂, E.rsp], rfl⟩ (ctx_agree h₁ h₂ ag AH₁ AH₂) X4₁ X4₂
    have S4 := call_same_run (s₁ := v₁) (s₂ := v₂) (i₁ := callH) (i₂ := callH) SH ⟨hl, by rw [h₁.cenvH_rsp AH₁, h₂.cenvH_rsp AH₂, E.rsp], rfl⟩ E rfl rfl
      (h₁.cstackH_sub AH₁) (h₂.cstackH_sub AH₂)
      (by simp only [callH, accessOf_call]; rw [AH₁.rsp, AH₂.rsp, sp])
      (by simp only [callName, callH]; rw [AH₁.rip, AH₂.rip, hl])
    have l4 : (((v₁.rip, callH) :: t4₁)).length = (((v₂.rip, callH) :: t4₂)).length := by simp [S4.2]
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ :=
      tail_same h₁ h₂ E ⟨AG₁.live, AG₁.text, AG₁.df, AG₁.rip, AG₁.rsp, AG₁.saved⟩
        ⟨AG₂.live, AG₂.text, AG₂.df, AG₂.rip, AG₂.rsp, AG₂.saved⟩
    refine ⟨tr0₁ ++ (((u₁.rip, callS) :: t1₁) ++ (tr2₁ ++ (tr3₁ ++ (((v₁.rip, callH) :: t4₁) ++ y₁)))), F₁,
      tr0₂ ++ (((u₂.rip, callS) :: t1₂) ++ (tr2₂ ++ (tr3₂ ++ (((v₂.rip, callH) :: t4₂) ++ y₂)))), F₂,
      P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append Ry₁)))),
      by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes]; exact Cy₁,
      P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append Ry₂)))),
      by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes]; exact Cy₂,
      SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1.1
        (SameObs.run_app P2₁.run P2₂.run S2 (SameObs.run_app P3₁.run P3₂.run S3
          (SameObs.run_app P4₁.run P4₂.run S4.1 Sy)))), ?_⟩
    simp only [List.length_append, P0₁.len, P0₂.len, P2₁.len, P2₂.len, P3₁.len, P3₂.len, Ly, l1, l4]

end Ssz.X86_64.ssz_level_root

namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Proofs.Reference

/-- **The two-run induction step of `ssz_level_root`.** -/
theorem root_pub : RootPubStep := by
  intro n ih m₁ a ent₁ hμ e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ E ag ex₁ ex₂
  have hD := desc_agree ent₁.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hlv : lvR m₂ a = lvR m₁ a := by unfold lvR LevelRoot.D; exact levelsOf_same hD _
  have hμ₂ : CallSite.Measure.measure (LevelRoot.D m₂ a) a.node .root < n + 1 := by
    unfold LevelRoot.D; rw [measure_same hD]; exact hμ
  have lf : a.level + 96 ≤ 2 ^ 64 := ent₁.2.2.2.1
  have hL : LevelRoot.L m₂ a = LevelRoot.L m₁ a :=
    Frame.levelAt_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega))
  have big : ∀ m, LevelRoot.entry m a → 688 ≤ bR m a := fun m ent => by
    have := (CallSite.Bounds.root_stack .x86_64 ent).1
    have hl : 1 ≤ lvR m a := this
    unfold bR; rw [rootStack_eq]; omega
  have h₁ : ssz_level_root.Setup e₁ m₁ a (bR m₁ a) := ⟨ent₁, adm₁.1, adm₁.2, big m₁ ent₁⟩
  have h₂ : ssz_level_root.Setup e₂ m₂ a (bR m₂ a) := ⟨ent₂, adm₂.1, adm₂.2, big m₂ ent₂⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L⟩ := ssz_level_root.pair n ih h₁ h₂ hμ hμ₂ E ag hL hlv
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact sameRun_of_obs S L

end Ssz.X86_64.MerkleRec
