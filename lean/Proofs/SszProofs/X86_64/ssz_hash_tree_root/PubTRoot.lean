import SszProofs.X86_64.ssz_hash_tree_root.PubTDef
import SszProofs.X86_64.ssz_level_root.Pub

/-! `RootPubStepT`: copy of ssz_level_root/PubAgree.lean and Pub.lean at the tight bounds with the narrow sets. Generated copy: same proofs, renamed names. -/


namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference

variable {a : Args}

/-- The two `ssz_subtree_root` call memories agree on `RdSn`. -/
theorem rdS_agreeT {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdRn m₁ a p → m₁ p = m₂ p) (hL : L m₂ a = L m₁ a)
    {u₁ u₂ : Cpu} (A₁ : AtS e₁ m₁ a u₁) (A₂ : AtS e₂ m₂ a u₂) :
    ∀ p, RdSn (mcS u₁) (stArgs a (rS e₁)) p → mcS u₁ p = mcS u₂ p := by
  have r1 := h₁.room; have b1 := h₁.big
  have hs := h₁.range_setup u₁ A₁
  have off : ∀ p, RdRn m₁ a p → mcS u₁ p = mcS u₂ p := by
    intro p hp
    have ns₁ : ¬stack e₁ p := fun st => (h₁.adm.stackApart p st).2.1 (rdRn_readable hp)
    have ns₂ : ¬stack e₂ p := fun st => ns₁ ((E.stack p).mpr st)
    rw [h₁.mc_off u₁ A₁ p ns₁, h₂.mc_off u₂ A₂ p ns₂, ag p hp]
  have hps : pubSh (mcS u₁) a.ctx a.desc = pubSh m₁ a.ctx a.desc :=
    pubSh_frame h₁.entry.1.1 h₁.ctxFits (hs.agree.mono fun p hp => Or.inl (pubSh_shared hp))
  have hsp := (slotAgree h₁.entry hs.agree).slotSame.span
  intro p hp
  rcases hp with ps | lv | rg | sp
  · rw [show a.ctx = (stArgs a (rS e₁)).ctx from rfl, show a.desc = (stArgs a (rS e₁)).desc from rfl] at hps
    rw [hps] at ps; exact off p (Or.inl ps)
  · exact off p (Or.inr (Or.inl lv))
  · -- the `Range` on the stack
    have rr : rS e₂ = rS e₁ := by unfold rS; rw [E.rsp]
    have hR : (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat := by rw [E.rsp]
    simp only [stArgs, Within] at rg
    unfold rS at rg
    rw [h₁.mc_eq u₁ A₁ p (Or.inr (by omega)), h₂.mc_eq u₂ A₂ p (Or.inr (by omega))]
    have sp12 : SP e₂ = SP e₁ := by unfold SP; rw [hR]
    by_cases lo : p.toNat < (e₁.cpu.regs.get .rsp).toNat - 96
    · have pe : p = SP e₁ + BitVec.ofNat 64 (p.toNat - ((e₁.cpu.regs.get .rsp).toNat - 104)) := by
        unfold SP; rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rw [pe]
      exact read_of_load (by rw [A₁.lo, ← sp12, A₂.lo]) _ (by omega)
    · have pe : p = nv ((e₁.cpu.regs.get .rsp).toNat - 96) +
          BitVec.ofNat 64 (p.toNat - ((e₁.cpu.regs.get .rsp).toNat - 96)) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rw [pe]
      exact read_of_load (by rw [A₁.depth, ← hR, A₂.depth, hL]) _ (by omega)
  · have e1 : slotSpan (Ssz.Contract.SubtreeRoot.D (mcS u₁) (stArgs a (rS e₁))) (mcS u₁) (stArgs a (rS e₁)).node
        (stArgs a (rS e₁)).slot = slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot := hsp
    rw [e1] at sp
    exact off p (Or.inr (Or.inr sp))

/-- The two `ssz_hash_pair` call memories agree on `ctx.sha`. -/
theorem ctx_agreeT {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (ag : ∀ p, RdRn m₁ a p → m₁ p = m₂ p) {f₁ v₁ f₂ v₂ : Cpu} (c₁ : AtH e₁ m₁ a f₁ v₁) (c₂ : AtH e₂ m₂ a f₂ v₂) :
    ∀ p, Within (a.ctx + 32) 8 p → mcH v₁ p = mcH v₂ p := by
  intro p hp
  have cf := h₁.ctxFits
  have s₁ := (h₁.mix_setup c₁ h₁.ctxApart).ctxSame
  have s₂ := (h₂.mix_setup c₂ h₂.ctxApart).ctxSame
  unfold Within at hp
  have pe : p = addr (a.ctx + (p.toNat - a.ctx)) := by
    apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  rw [pe, s₁ _ (by omega), s₂ _ (by omega), ← pe]
  exact ag p (Or.inl (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, fun q => by unfold Within at q; omega⟩)))

/-- The callee facts of the `ssz_subtree_root` call at measure `n` (as in `root_case`). -/
theorem sub_okT (n : Nat) (m : Bytes) (a : Args) (ent : entry m a)
    (hμ : CallSite.Measure.measure (D m a) a.node .root < n + 1) (mc : Bytes) (r : Nat) (hs : RangeSetup m mc a r) :
    LocalCall.EqualAt (withBC Ssz.Contract.SubtreeRoot.spec MerkleTight.bS) .x86_64 sbS (Sub.machineAt MerkleTight.bS) mc (stArgs a r) ∧
    MerkleTight.bS mc (stArgs a r) + 112 ≤ MerkleTight.bR m a ∧ sbS mc (stArgs a r) ≤ subS (lvR m a) ∧
    Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) ∧
    CallSite.Measure.measure (Ssz.Contract.SubtreeRoot.D mc (stArgs a r)) (stArgs a r).node .subtree < n ∧
    MerkleTight.bS mc (stArgs a r) = lvR m a * 304 + 400 := by
  obtain ⟨hl1, _⟩ := Ssz.Proofs.Reference.CallSite.Bounds.root_stack .x86_64 ent
  have hl : 1 ≤ lvR m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  have entS := (subtreeRoot_call ent hs).1
  have hD := Frame.descSame_of_agree hv (hs.agree.mono (fun p hp => Or.inl (Or.inl hp)))
  have lvc : lvS mc (stArgs a r) = lvR m a := levelsOf_same hD _
  have mu : CallSite.Measure.measure (Ssz.Contract.SubtreeRoot.D mc (stArgs a r)) (stArgs a r).node .subtree < n := by
    have e1 := measure_same hD a.node .subtree
    have : CallSite.Measure.measure (descriptorAt m a.desc) a.node .root < n + 1 := hμ
    exact e1.trans_lt (Nat.lt_of_lt_of_le (CallSite.Measure.measure_root_sub _ _) (by omega))
  have stk : MerkleTight.bS mc (stArgs a r) + 112 ≤ MerkleTight.bR m a := by
    unfold MerkleTight.bS MerkleTight.bR
    rw [lvc]; try omega
  have stp : sbS mc (stArgs a r) ≤ subS (lvR m a) := by
    unfold sbS; rw [lvc]
  refine ⟨(MerkleTight.joint n).2.1 mc _ entS mu, stk, stp, entS, mu, by unfold MerkleTight.bS; rw [lvc]⟩

end Ssz.X86_64.ssz_level_root


namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference

variable {a : Args}

/-- The two whole runs of `ssz_level_root` up to and with `ret`. -/
theorem pairT (n : Nat) (ih : MerkleTight.QPT n) {e₁ e₂ : Env} {m₁ m₂ : Bytes}
    (h₁ : Setup e₁ m₁ a (MerkleTight.bR m₁ a)) (h₂ : Setup e₂ m₂ a (MerkleTight.bR m₂ a))
    (hμ₁ : CallSite.Measure.measure (D m₁ a) a.node .root < n + 1)
    (hμ₂ : CallSite.Measure.measure (D m₂ a) a.node .root < n + 1)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdRn m₁ a p → m₁ p = m₂ p) (hL : L m₂ a = L m₁ a) (hlv : lvR m₂ a = lvR m₁ a) :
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
  obtain ⟨eq₁, bb₁, st₁, en₁, mu₁, bv₁⟩ := sub_okT n m₁ a h₁.entry hμ₁ _ _ (h₁.range_setup u₁ A₁)
  obtain ⟨eq₂, bb₂, st₂, en₂, mu₂, bv₂⟩ := sub_okT n m₂ a h₂.entry hμ₂ _ _ (h₂.range_setup u₂ A₂)
  obtain ⟨t1₁, f₁, -, P1₁, Af₁, X₁, Ad₁⟩ := h₁.call_run_x u₁ A₁ MerkleTight.bS sbS _ eq₁ bb₁ st₁
  obtain ⟨t1₂, f₂, -, P1₂, Af₂, X₂, Ad₂⟩ := h₂.call_run_x u₂ A₂ MerkleTight.bS sbS _ eq₂ bb₂ st₂
  have cs₂ := h₂.cstackS_sub u₂ A₂ _ bb₂
  rw [hrS] at X₂ Ad₂ en₂ bv₂ cs₂
  have S1 := call_same (s₁ := u₁) (s₂ := u₂) (i₁ := callS) (i₂ := callS) (ih.2.1 _ _ en₁ mu₁) en₂ Ad₁ Ad₂
    ⟨hl, by rw [h₁.cenvS_rsp u₁ A₁, h₂.cenvS_rsp u₂ A₂, E.rsp], by
      show MerkleTight.bS _ _ = MerkleTight.bS _ _; rw [bv₁, bv₂, hlv]⟩
    (rdS_agreeT h₁ h₂ E ag hL A₁ A₂) X₁ X₂ E rfl rfl (h₁.cstackS_sub u₁ A₁ _ bb₁) cs₂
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
      ⟨hl, by rw [h₁.cenvH_rsp AH₁, h₂.cenvH_rsp AH₂, E.rsp], rfl⟩ (ctx_agreeT h₁ h₂ ag AH₁ AH₂) X4₁ X4₂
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
theorem root_pubT : MerkleTight.RootPubStepT := by
  intro n ih m₁ a ent₁ hμ e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent₂ adm₁ adm₂ E ag ex₁ ex₂
  have hD := desc_agree ent₁.1.1 (fun p hp => ag p (Or.inl (Or.inl hp)))
  have hlv : lvR m₂ a = lvR m₁ a := by unfold lvR LevelRoot.D; exact levelsOf_same hD _
  have hμ₂ : CallSite.Measure.measure (LevelRoot.D m₂ a) a.node .root < n + 1 := by
    unfold LevelRoot.D; rw [measure_same hD]; exact hμ
  have lf : a.level + 96 ≤ 2 ^ 64 := ent₁.2.2.2.1
  have hL : LevelRoot.L m₂ a = LevelRoot.L m₁ a :=
    Frame.levelAt_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega))
  have big : ∀ m, LevelRoot.entry m a → 688 ≤ MerkleTight.bR m a := fun m ent => by
    have := (CallSite.Bounds.root_stack .x86_64 ent).1
    have hl : 1 ≤ lvR m a := this
    unfold MerkleTight.bR; omega
  have h₁ : ssz_level_root.Setup e₁ m₁ a (MerkleTight.bR m₁ a) := ⟨ent₁, adm₁.1, adm₁.2, big m₁ ent₁⟩
  have h₂ : ssz_level_root.Setup e₂ m₂ a (MerkleTight.bR m₂ a) := ⟨ent₂, adm₂.1, adm₂.2, big m₂ ent₂⟩
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L⟩ := ssz_level_root.pairT n ih h₁ h₂ hμ hμ₂ E ag hL hlv
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact sameRun_of_obs S L

end Ssz.X86_64.MerkleRec

