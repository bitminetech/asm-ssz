import SszProofs.X86_64.ssz_level_root.PubAgree

/-! `RootPubStep`: the two-run induction step of `ssz_level_root`.

Both runs decompose as head (19), dispatch (2), then the `ssz_subtree_root` call and `jmp` (depth
other than 64) or the spine start (1) and the `ssz_progressive_root` call (depth 64), the mixin
dispatch from 0x58, then nothing (mixin 0), the length block, `jmp`, argument block (mixin 1) or the
argument block, `ssz_active_fields_word` call, hash argument block (mixin 2), the `ssz_hash_pair` call
for mixin 1 and 2, then the post part and `ret`. The local parts have the same access lists; the
`ssz_subtree_root` and `ssz_progressive_root` calls follow by the induction hypothesis (`call_same`,
agreement `rdS_agree`, `rdP_agree`), the `ssz_active_fields_word` call by `same_run` (agreement
`af_agree`), the `ssz_hash_pair` call by `ssz_hash_pair.publicTrace_ctx` (agreement `ctx_agree`). Both
runs take the same branch: the depth and the mixin flag are `Level` fields, equal in both memories.
The step takes the equality joint induction `J` of `MerkleRec` (the callees are run under their
`EqualAt`). -/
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
  Ssz.Proofs.Reference.CallSite.MeasureP

variable {a : Args}

/-- The rest of a run of each of the two levels from the states `s₁`, `s₂`: finished runs with
`ret`, the same observations and one length. -/
def Seg (e₁ e₂ : Env) (s₁ s₂ : Cpu) : Prop :=
  ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link s₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
    Ssz.X86_64.Run e₂.link s₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
    SameObs e₁ e₂ (observe s₁ (y₁.map Prod.snd)) (observe s₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length

theorem Seg.cons {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} {s₁ s₂ t₁ t₂ : Cpu} {tr₁ tr₂ : List (Val × Instr)}
    {n₁ n₂ : Nat} (P₁ : RPiece e₁ m₁ a N₁ s₁ t₁ tr₁ n₁) (P₂ : RPiece e₂ m₂ a N₂ s₂ t₂ tr₂ n₂)
    (S : SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd)))
    (hl : tr₁.length = tr₂.length) (K : Seg e₁ e₂ t₁ t₂) : Seg e₁ e₂ s₁ s₂ := by
  obtain ⟨y₁, F₁, y₂, F₂, R₁, C₁, R₂, C₂, Sy, Ly⟩ := K
  exact ⟨tr₁ ++ y₁, F₁, tr₂ ++ y₂, F₂, P₁.run.append R₁, by rw [P₁.closes]; exact C₁,
    P₂.run.append R₂, by rw [P₂.closes]; exact C₂, SameObs.run_app P₁.run P₂.run S Sy,
    by simp only [List.length_append, hl, Ly]⟩

/-- From the two exits at 0xb4: the post part and `ret`. -/
theorem Seg.exit {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) {g₁ g₂ : Cpu} (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂) : Seg e₁ e₂ g₁ g₂ := by
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, -, -, mW₁, acc₁, c₁⟩ := h₁.post_acc x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, -, -, mW₂, acc₂, c₂⟩ := h₂.post_acc x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run lr member e₁.link 0xc4 retI l_ret W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run lr member e₂.link 0xc4 retI l_ret W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (SameObs.of_access E (by rw [acc₁, acc₂, sp]) (by rw [c₁, c₂])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

/-- The `ssz_hash_pair` call from two states at 0xaf, and the exit after it. -/
theorem seg_hash {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) {f₁ f₂ v₁ v₂ : Cpu} {j₁ j₂ : Nat}
    (c₁ : AtH e₁ m₁ a f₁ j₁ v₁) (c₂ : AtH e₂ m₂ a f₂ j₂ v₂) (hm₁ : (L m₁ a).mixin ≠ 0)
    (hm₂ : (L m₂ a).mixin ≠ 0) : Seg e₁ e₂ v₁ v₂ := by
  have hl : e₁.link = e₂.link := E.link
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  obtain ⟨t₁, g₁, -, P₁, AG₁, X₁, eH₁, aH₁⟩ := h₁.hash_run_x c₁ h₁.ctxApart hm₁
  obtain ⟨t₂, g₂, -, P₂, AG₂, X₂, eH₂, aH₂⟩ := h₂.hash_run_x c₂ h₂.ctxApart hm₂
  have hxH : xH e₂ = xH e₁ := by unfold xH; rw [E.rsp]
  rw [hxH] at eH₂ aH₂
  have SH := ssz_hash_pair.publicTrace_ctx eH₁ eH₂ aH₁ aH₂
    ⟨hl, by rw [h₁.cenvH_rsp c₁, h₂.cenvH_rsp c₂, E.rsp], rfl⟩ (ctx_agree h₁ h₂ ag c₁ c₂) X₁ X₂
  have S4 := call_same_run (s₁ := v₁) (s₂ := v₂) (i₁ := callH) (i₂ := callH) SH
    ⟨hl, by rw [h₁.cenvH_rsp c₁, h₂.cenvH_rsp c₂, E.rsp], rfl⟩ E rfl rfl
    (h₁.cstackH_sub c₁) (h₂.cstackH_sub c₂)
    (by simp only [callH, accessOf_call]; rw [c₁.rsp, c₂.rsp, sp])
    (by simp only [callName, callH]; rw [c₁.rip, c₂.rip, hl])
  exact Seg.cons P₁ P₂ S4.1 (by simp [S4.2])
    (Seg.exit h₁ h₂ E ⟨AG₁.live, AG₁.text, AG₁.df, AG₁.rip, AG₁.rsp, AG₁.saved⟩
      ⟨AG₂.live, AG₂.text, AG₂.df, AG₂.rip, AG₂.rsp, AG₂.saved⟩)

/-- From the two joins at 0x58: the mixin dispatch, the mix-in and the exit. -/
theorem seg_d {e₁ e₂ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a (bRoot m₁ a)) (h₂ : Setup e₂ m₂ a (bRoot m₂ a))
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) (hL : L m₂ a = L m₁ a) {f₁ f₂ : Cpu}
    (d₁ : AfterD e₁ m₁ a f₁ 0x58) (d₂ : AfterD e₂ m₂ a f₂ 0x58) : Seg e₁ e₂ f₁ f₂ := by
  have hl : e₁.link = e₂.link := E.link
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  obtain ⟨tr₁, g₁, P₁, hg₁, acc₁, c₁⟩ := h₁.mid d₁
  obtain ⟨tr₂, g₂, P₂, hg₂, acc₂, c₂⟩ := h₂.mid d₂
  have S2 : SameObs e₁ e₂ (observe f₁ (tr₁.map Prod.snd)) (observe f₂ (tr₂.map Prod.snd)) :=
    SameObs.of_access E (by rw [acc₁, acc₂]) (by rw [c₁, c₂])
  have hmx : (L m₂ a).mixin = (L m₁ a).mixin := by rw [hL]
  by_cases hm : (L m₁ a).mixin = 0
  · have hm₂ : (L m₂ a).mixin = 0 := by rw [hmx]; exact hm
    rw [if_pos hm] at P₁ hg₁
    rw [if_pos hm₂] at P₂ hg₂
    exact Seg.cons P₁ P₂ S2 (by rw [P₁.len, P₂.len])
      (Seg.exit h₁ h₂ E ⟨hg₁.live, hg₁.text, hg₁.df, hg₁.rip, hg₁.rsp, hg₁.saved⟩
        ⟨hg₂.live, hg₂.text, hg₂.df, hg₂.rip, hg₂.rsp, hg₂.saved⟩)
  · have hm₂ : (L m₂ a).mixin ≠ 0 := by rw [hmx]; exact hm
    rw [if_neg hm] at P₁ hg₁
    rw [if_neg hm₂] at P₂ hg₂
    have lenP : (if (L m₁ a).mixin = 0 then 3 else 5) = 5 := if_neg hm
    by_cases h1 : (L m₁ a).mixin = 1
    · have h1₂ : (L m₂ a).mixin = 1 := by rw [hmx]; exact h1
      rw [if_pos h1] at hg₁
      rw [if_pos h1₂] at hg₂
      obtain ⟨tr3₁, v₁, P3₁, AH₁, acc3₁, c3₁⟩ := h₁.len_acc hg₁ h1
      obtain ⟨tr3₂, v₂, P3₂, AH₂, acc3₂, c3₂⟩ := h₂.len_acc hg₂ h1₂
      have S3 : SameObs e₁ e₂ (observe g₁ (tr3₁.map Prod.snd)) (observe g₂ (tr3₂.map Prod.snd)) :=
        SameObs.of_access E (by rw [acc3₁, acc3₂, sp]) (by rw [c3₁, c3₂])
      exact Seg.cons P₁ P₂ S2 (by rw [P₁.len, P₂.len])
        (Seg.cons P3₁ P3₂ S3 (by rw [P3₁.len, P3₂.len]) (seg_hash h₁ h₂ E ag AH₁ AH₂ hm hm₂))
    · have h1₂ : ¬(L m₂ a).mixin = 1 := by rw [hmx]; exact h1
      rw [if_neg h1] at hg₁
      rw [if_neg h1₂] at hg₂
      have h2 : (L m₁ a).mixin = 2 := by
        have mx := (LevelWalk.level_mixin _ m₁ a.node a.slot _ h₁.entry.2.1).1
        omega
      have h2₂ : (L m₂ a).mixin = 2 := by rw [hmx]; exact h2
      obtain ⟨tr3₁, v₁, P3₁, AA₁, acc3₁, c3₁⟩ := h₁.af_acc hg₁
      obtain ⟨tr3₂, v₂, P3₂, AA₂, acc3₂, c3₂⟩ := h₂.af_acc hg₂
      have S3 : SameObs e₁ e₂ (observe g₁ (tr3₁.map Prod.snd)) (observe g₂ (tr3₂.map Prod.snd)) :=
        SameObs.of_access E (by rw [acc3₁, acc3₂]) (by rw [c3₁, c3₂])
      obtain ⟨t4₁, f2₁, -, P4₁, hA₁, X₁, eA₁, aA₁⟩ := h₁.active_run_x AA₁ h2
      obtain ⟨t4₂, f2₂, -, P4₂, hA₂, X₂, eA₂, aA₂⟩ := h₂.active_run_x AA₂ h2₂
      have hxH : xH e₂ = xH e₁ := by unfold xH; rw [E.rsp]
      have hA : afArgs m₂ a (xH e₂) = afArgs m₁ a (xH e₁) := by unfold afArgs; rw [hL, hxH]
      rw [hA] at eA₂ aA₂
      have SA := ssz_active_fields_word.same_run eA₁ eA₂ aA₁ aA₂
        ⟨hl, by rw [h₁.cenvA_rsp AA₁, h₂.cenvA_rsp AA₂, E.rsp], rfl⟩ (af_agree h₁ h₂ ag AA₁ AA₂) X₁ X₂
      have S4 := call_same_run (s₁ := v₁) (s₂ := v₂) (i₁ := callA) (i₂ := callA) SA
        ⟨hl, by rw [h₁.cenvA_rsp AA₁, h₂.cenvA_rsp AA₂, E.rsp], rfl⟩ E rfl rfl
        (h₁.cstackA_sub AA₁) (h₂.cstackA_sub AA₂)
        (by simp only [callA, accessOf_call]; rw [AA₁.rsp, AA₂.rsp, sp])
        (by simp only [callName, callA]; rw [AA₁.rip, AA₂.rip, hl])
      obtain ⟨t5₁, w₁, P5₁, AH₁, acc5₁, nc5₁⟩ := h₁.hash_acc hA₁.after hA₁.live hA₁.rip hA₁.text hA₁.df hA₁.rsp
        hA₁.rbx hA₁.r12 hA₁.r13 hA₁.r14 hA₁.fr hA₁.xroot
      obtain ⟨t5₂, w₂, P5₂, AH₂, acc5₂, nc5₂⟩ := h₂.hash_acc hA₂.after hA₂.live hA₂.rip hA₂.text hA₂.df hA₂.rsp
        hA₂.rbx hA₂.r12 hA₂.r13 hA₂.r14 hA₂.fr hA₂.xroot
      have S5 : SameObs e₁ e₂ (observe f2₁ (t5₁.map Prod.snd)) (observe f2₂ (t5₂.map Prod.snd)) :=
        SameObs.of_access E (by rw [acc5₁, acc5₂]) (by
          rw [MerkleRec.calls_none _ _ nc5₁, MerkleRec.calls_none _ _ nc5₂])
      exact Seg.cons P₁ P₂ S2 (by rw [P₁.len, P₂.len])
        (Seg.cons P3₁ P3₂ S3 (by rw [P3₁.len, P3₂.len])
          (Seg.cons P4₁ P4₂ S4.1 (by simp [S4.2])
            (Seg.cons P5₁ P5₂ S5 (by rw [P5₁.len, P5₂.len]) (seg_hash h₁ h₂ E ag AH₁ AH₂ hm hm₂))))

/-- The two whole runs of `ssz_level_root` up to and with `ret`. -/
theorem pair (J : ∀ n, Joint n) (n : Nat) (ih : QP n) {e₁ e₂ : Env} {m₁ m₂ : Bytes}
    (h₁ : Setup e₁ m₁ a (bRoot m₁ a)) (h₂ : Setup e₂ m₂ a (bRoot m₂ a))
    (hμ₁ : measure4 (D m₁ a) a.node .root < n + 1) (hμ₂ : measure4 (D m₂ a) a.node .root < n + 1)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) (hL : L m₂ a = L m₁ a)
    (hlv : rootLv m₂ a = rootLv m₁ a) : Seg e₁ e₂ e₁.cpu e₂.cpu := by
  have hl : e₁.link = e₂.link := E.link
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  obtain ⟨tr0₁, u₁, tr0₂, u₂, P0₁, A₁, P0₂, A₂, S0⟩ := head_same h₁ h₂ E
  obtain ⟨tr1₁, v₁, P1₁, hd1₁, hd2₁, acc1₁, c1₁⟩ := h₁.dispatch_acc A₁
  obtain ⟨tr1₂, v₂, P1₂, hd1₂, hd2₂, acc1₂, c1₂⟩ := h₂.dispatch_acc A₂
  have S1 : SameObs e₁ e₂ (observe u₁ (tr1₁.map Prod.snd)) (observe u₂ (tr1₂.map Prod.snd)) :=
    SameObs.of_access E (by rw [acc1₁, acc1₂]) (by rw [c1₁, c1₂])
  have hdp : (L m₂ a).depth = (L m₁ a).depth := by rw [hL]
  refine Seg.cons P0₁ P0₂ S0 (by rw [P0₁.len, P0₂.len]) (Seg.cons P1₁ P1₂ S1 (by rw [P1₁.len, P1₂.len]) ?_)
  by_cases hd : (L m₁ a).depth = depthSpine
  · have hd₂ : (L m₂ a).depth = depthSpine := by rw [hdp]; exact hd
    have cv₁ := hd2₁ hd
    have cv₂ := hd2₂ hd₂
    obtain ⟨tr2₁, w₁, P2₁, cw₁, acc2₁, c2₁⟩ := h₁.spine_acc cv₁
    obtain ⟨tr2₂, w₂, P2₂, cw₂, acc2₂, c2₂⟩ := h₂.spine_acc cv₂
    have S2 : SameObs e₁ e₂ (observe v₁ (tr2₁.map Prod.snd)) (observe v₂ (tr2₂.map Prod.snd)) :=
      SameObs.of_access E (by rw [acc2₁, acc2₂, sp]) (by rw [c2₁, c2₂])
    have hrP : rP e₂ = rP e₁ := by unfold rP; rw [E.rsp]
    obtain ⟨eq₁, bb₁, st₁, en₁, mu₁, bv₁⟩ := prog_ok J n m₁ a h₁.entry hμ₁ _ _ (h₁.prog_setup w₁ cw₁) hd
    obtain ⟨eq₂, bb₂, st₂, en₂, mu₂, bv₂⟩ := prog_ok J n m₂ a h₂.entry hμ₂ _ _ (h₂.prog_setup w₂ cw₂) hd₂
    obtain ⟨t3₁, f₁, -, P3₁, Af₁, X₁, Ad₁⟩ := h₁.callP_run_x w₁ cw₁ hd bProg stProg _ eq₁ bb₁ st₁
    obtain ⟨t3₂, f₂, -, P3₂, Af₂, X₂, Ad₂⟩ := h₂.callP_run_x w₂ cw₂ hd₂ bProg stProg _ eq₂ bb₂ st₂
    have cs₂ := h₂.cstackP_sub w₂ cw₂ _ bb₂
    rw [hrP] at X₂ Ad₂ en₂ bv₂ cs₂
    have S3 := call_same (s₁ := w₁) (s₂ := w₂) (i₁ := callP) (i₂ := callP) (ih.2.2.1 _ _ en₁ mu₁).toPubAt en₂ Ad₁ Ad₂
      ⟨hl, by rw [h₁.cenvP_rsp w₁ cw₁, h₂.cenvP_rsp w₂ cw₂, E.rsp], by
        show bProg _ _ = bProg _ _; rw [bv₁, bv₂, hlv]⟩
      (rdP_agree h₁ h₂ E ag cw₁ cw₂) X₁ X₂ E rfl rfl (h₁.cstackP_sub w₁ cw₁ _ bb₁) cs₂
      (by simp only [callP, accessOf_call]; rw [cw₁.rsp, cw₂.rsp, sp])
      (by simp only [callName, callP]; rw [cw₁.rip, cw₂.rip, hl])
    exact Seg.cons P2₁ P2₂ S2 (by rw [P2₁.len, P2₂.len]) (Seg.cons P3₁ P3₂ S3.1 (by simp [S3.2])
      (seg_d h₁ h₂ E ag hL Af₁.toD Af₂.toD))
  · have hd₂ : ¬(L m₂ a).depth = depthSpine := by rw [hdp]; exact hd
    have cv₁ := hd1₁ hd
    have cv₂ := hd1₂ hd₂
    have hrS : rS e₂ = rS e₁ := by unfold rS; rw [E.rsp]
    obtain ⟨eq₁, bb₁, st₁, en₁, mu₁, bv₁⟩ := sub_ok J n m₁ a h₁.entry hμ₁ _ _ (h₁.range_setup v₁ cv₁) hd
    obtain ⟨eq₂, bb₂, st₂, en₂, mu₂, bv₂⟩ := sub_ok J n m₂ a h₂.entry hμ₂ _ _ (h₂.range_setup v₂ cv₂) hd₂
    obtain ⟨t3₁, f₁, -, P3₁, Af₁, X₁, Ad₁⟩ := h₁.call_run_x v₁ cv₁ hd bSub stSub _ eq₁ bb₁ st₁
    obtain ⟨t3₂, f₂, -, P3₂, Af₂, X₂, Ad₂⟩ := h₂.call_run_x v₂ cv₂ hd₂ bSub stSub _ eq₂ bb₂ st₂
    have cs₂ := h₂.cstackS_sub v₂ cv₂ _ bb₂
    rw [hrS] at X₂ Ad₂ en₂ bv₂ cs₂
    have S3 := call_same (s₁ := v₁) (s₂ := v₂) (i₁ := callS) (i₂ := callS) (ih.2.1 _ _ en₁ mu₁).toPubAt en₂ Ad₁ Ad₂
      ⟨hl, by rw [h₁.cenvS_rsp v₁ cv₁, h₂.cenvS_rsp v₂ cv₂, E.rsp], by
        show bSub _ _ = bSub _ _; rw [bv₁, bv₂, hlv]⟩
      (rdS_agree h₁ h₂ E ag hL cv₁ cv₂) X₁ X₂ E rfl rfl (h₁.cstackS_sub v₁ cv₁ _ bb₁) cs₂
      (by simp only [callS, accessOf_call]; rw [cv₁.rsp, cv₂.rsp, sp])
      (by simp only [callName, callS]; rw [cv₁.rip, cv₂.rip, hl])
    obtain ⟨tj₁, Pj₁, accj₁, cj₁⟩ := h₁.jmp_acc Af₁
    obtain ⟨tj₂, Pj₂, accj₂, cj₂⟩ := h₂.jmp_acc Af₂
    have Sj : SameObs e₁ e₂ (observe f₁ (tj₁.map Prod.snd)) (observe f₂ (tj₂.map Prod.snd)) :=
      SameObs.of_access E (by rw [accj₁, accj₂]) (by rw [cj₁, cj₂])
    exact Seg.cons P3₁ P3₂ S3.1 (by simp [S3.2]) (Seg.cons Pj₁ Pj₂ Sj (by rw [Pj₁.len, Pj₂.len])
      (seg_d h₁ h₂ E ag hL Af₁.toD Af₂.toD))

end Ssz.X86_64.ssz_level_root

namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.MeasureP

/-- **The two-run induction step of `ssz_level_root`**, from the equality joint induction. -/
theorem root_pub (J : ∀ n, Joint n) : RootPubStep := by
  intro n ih m₁ a ent₁ hμ e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ E ag ex₁ ex₂
  have hD := desc_agree ent₁.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hlv : rootLv m₂ a = rootLv m₁ a := by unfold rootLv LevelRoot.D; exact levelsOf_same hD _
  have hμ₂ : measure4 (LevelRoot.D m₂ a) a.node .root < n + 1 := by
    unfold LevelRoot.D; rw [measure4_same hD]; exact hμ
  have lf : a.level + 96 ≤ 2 ^ 64 := ent₁.2.2.2.1
  have hL : LevelRoot.L m₂ a = LevelRoot.L m₁ a :=
    Frame.levelAt_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega))
  have big : ∀ m, LevelRoot.entry m a → 688 ≤ bRoot m a := fun m ent => by
    have hl : 1 ≤ rootLv m a := (root_stackT ent).1
    unfold bRoot tR; omega
  have h₁ : ssz_level_root.Setup e₁ m₁ a (bRoot m₁ a) := ⟨ent₁, adm₁.1, adm₁.2, big m₁ ent₁⟩
  have h₂ : ssz_level_root.Setup e₂ m₂ a (bRoot m₂ a) := ⟨ent₂, adm₂.1, adm₂.2, big m₂ ent₂⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L⟩ := ssz_level_root.pair J n ih h₁ h₂ hμ hμ₂ E ag hL hlv
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact sameRun_of_obs S L

end Ssz.X86_64.MerkleRec
