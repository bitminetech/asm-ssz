import SszProofs.RISCV64.ssz_level_root.PubB

/-! The two-run step of `ssz_level_root` (`ssz_level_root.pub : MerkleRec.RootPubStep`).

Each run is, by `oneRun`, the first call (`ssz_subtree_root` below the spine, `ssz_progressive_root` on
it, with the callee's entry, admissible entry and run), the middle (nothing mixed in, the length, or
the active fields word, with the `ssz_hash_pair` call) and the end. Two runs from the same base and
`sp` at memories that agree on `RdR` take the same branches (the `level` words agree), their first
calls have the same trace (the induction hypothesis: the call memories agree on `RdS` or `RdP`), their
`ssz_active_fields_word` calls have the same trace (`af_same`: the readable bytes agree) and their
`ssz_hash_pair` calls have the same trace (`hash_same`: the `sha` address agrees); every other access
is a function of the base, `sp` and the arguments. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt routineBase Op Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn ctx_fields_frame sameBytes_of_agree levelAt_same)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup ProgSetup ActiveSetup stArgs afArgs hpArgs)

local notation "ofN" => BitVec.ofNat 64

/-- The bytes of the two `Range` words at the call: the two runs store the same words. -/
theorem range_byte {e₁ e₂ : Env} {d : Nat} {s₁ s₂ : CPU} (hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2)
    (hs₁ : s₁.mem = Ssz.RISCV64.Mem.writes e₁.cpu.mem (W1 e₁.cpu d))
    (hs₂ : s₂.mem = Ssz.RISCV64.Mem.writes e₂.cpu.mem (W1 e₂.cpu d)) (big : 144 ≤ (e₁.cpu.reg 2).toNat)
    {p : Address} (hp : Within (sp1 e₁).toNat 16 p) : s₁.mem.read8 p = s₂.mem.read8 p := by
  rw [hs₁, hs₂]
  unfold W1
  rw [← hSP]
  have e8 : e₁.cpu.reg 2 + -(ofN 144) + 0x8 = (e₁.cpu.reg 2 + -(ofN 144) + 0x0) + 8 := by bv_omega
  rw [e8]
  apply read8_two
  unfold Within at hp
  have h1 := sp1_toNat (e := e₁) big
  unfold sp1 at h1 hp
  generalize e₁.cpu.reg 2 = S at h1 hp big
  bv_omega


/-- What two memories that agree on `RdR` have in common. -/
theorem same_facts {m₁ m₂ : Bytes} {a : Args} (ent : entry m₁ a) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) :
    descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc ∧ ctxSha m₂ a.ctx = ctxSha m₁ a.ctx ∧
      L m₂ a = L m₁ a ∧ RdR m₂ a = RdR m₁ a := by
  have cF := ent.1.2.2.1
  unfold Fits at cF
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  obtain ⟨h1, -, -⟩ := shared_same (ctx := a.ctx) ent.1.1 ent.2.1.1 cF (fun p hp => ag p (Or.inl (Or.inl hp)))
    (fun p hp => ag p (Or.inl (Or.inr (Or.inl hp)))) (fun p hp => ag p (Or.inr (Or.inr hp)))
  refine ⟨h1, ?_, ?_, rdR_eq ent ag⟩
  · have hr : ∀ p, Within (a.ctx + 32) 8 p → ctxRd a.ctx p := by
      intro p hp'
      unfold Within at hp'
      obtain ⟨h, h'⟩ := hp'
      refine ⟨?_, fun hh => ?_⟩
      · unfold Within; omega
      · unfold Within at hh
        obtain ⟨h1, h2⟩ := hh
        omega
    have hz : SameBytes m₁ m₂ (a.ctx + 32) 8 :=
      sameBytes_of_agree (fun p hp => (ag p (Or.inl (Or.inr (Or.inl (hr p hp))))).symm) (by omega)
    unfold ctxSha
    exact Ssz.Proofs.Reference.Frame.u64At_same hz
  · exact levelAt_same (sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega))

theorem sp1_same {e₁ e₂ : Env} (hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2) : sp1 e₂ = sp1 e₁ := by
  unfold sp1; rw [hSP]

/-- The `ssz_hash_pair` calls of two runs have the same trace. -/
theorem hashI_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {tr₁ tr₂ : List Event}
    (hB : e₁.base = e₂.base) (hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2) (hctx : ctxSha m₂ a.ctx = ctxSha m₁ a.ctx)
    (h₁ : HashI e₁ m₁ a tr₁) (h₂ : HashI e₂ m₂ a tr₂) : SameT e₁.base tr₁ tr₂ := by
  obtain ⟨s₁, t₁, ec₁, heb₁, csp₁, adm₁, ent₁, sha₁, run₁⟩ := h₁
  obtain ⟨s₂, t₂, ec₂, heb₂, csp₂, adm₂, ent₂, sha₂, run₂⟩ := h₂
  have hsp1 := sp1_same hSP
  have hx : xOf e₂ = xOf e₁ := by unfold xOf; rw [hsp1]
  rw [hx] at adm₂ ent₂ sha₂
  have H := ssz_hash_pair.hash_same ent₁ ent₂ adm₁ adm₂ (by rw [heb₁, heb₂, hB])
    (by rw [csp₁, csp₂, hsp1]) (by rw [sha₁, sha₂, hctx]) (by rw [heb₁]; exact run₁) (by rw [heb₂]; exact run₂)
  unfold SameT at H ⊢
  rw [heb₁] at H
  exact H

/-- The `ssz_active_fields_word` calls of two runs have the same trace. -/
theorem afI_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {tr₁ tr₂ : List Event}
    (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (hB : e₁.base = e₂.base) (hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2) (hL : L m₂ a = L m₁ a)
    (hdesc : descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p)
    (h₁ : AfI e₁ m₁ a tr₁) (h₂ : AfI e₂ m₂ a tr₂) : SameT e₁.base tr₁ tr₂ := by
  obtain ⟨s₁, t₁, ec₁, heb₁, csp₁, adm₁, ent₁', AS₁, run₁⟩ := h₁
  obtain ⟨s₂, t₂, ec₂, heb₂, csp₂, adm₂, ent₂', AS₂, run₂⟩ := h₂
  have hsp1 := sp1_same hSP
  have hx : xOf e₂ = xOf e₁ := by unfold xOf; rw [hsp1]
  have hA : afArgs m₂ a (xOf e₂) = afArgs m₁ a (xOf e₁) := by unfold afArgs; rw [hL, hx]
  rw [hA] at adm₂ ent₂'
  obtain ⟨iff₁, eq₁⟩ := af_call ent₁ AS₁
  obtain ⟨iff₂, eq₂⟩ := af_call ent₂ AS₂
  have agree : ∀ p, Ssz.Contract.ActiveFieldsWord.readable (mcOf s₁) (afArgs m₁ a (xOf e₁)) p →
      mcOf s₁ p = mcOf s₂ p := by
    intro p hp
    have hp' := (iff₁ p).mp hp
    have hp2 : Within (a.ctx + 8) 8 p ∨ descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp'
    rw [eq₁ p hp', eq₂ p hp2]
    apply ag
    rcases hp' with h | h
    · refine Or.inl (Or.inr (Or.inl ⟨?_, fun hh => ?_⟩))
      · have := h.1; have := h.2; unfold Within; omega
      · have := h.1; have := h.2; unfold Within at hh; omega
    · exact Or.inl (Or.inl h)
  have H := ssz_active_fields_word.af_same ent₁' ent₂' adm₁ adm₂ (by rw [heb₁, heb₂, hB]) agree
    (by rw [heb₁]; exact run₁) (by rw [heb₂]; exact run₂)
  unfold SameT at H ⊢
  rw [heb₁] at H
  exact H

/-- The middles of two runs are the same. -/
theorem mid_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (hB : e₁.base = e₂.base) (hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2) (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p)
    {M₁ M₂ : List Access} {N₁ N₂ : Nat} {CS₁ CS₂ : List String}
    (h₁ : MidOK e₁ m₁ a M₁ N₁ CS₁) (h₂ : MidOK e₂ m₂ a M₂ N₂ CS₂) : M₁ = M₂ ∧ N₁ = N₂ ∧ CS₁ = CS₂ := by
  obtain ⟨hdesc, hctx, hL, -⟩ := same_facts ent₁ ag
  have hmx : (L m₂ a).mixin = (L m₁ a).mixin := by rw [hL]
  rcases h₁ with ⟨hm₁, rfl, rfl, rfl⟩ | ⟨hm₁, tH₁, hI₁, rfl, rfl, rfl⟩ | ⟨hm₁, tA₁, tH₁, hA₁, hI₁, rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨hm₂, rfl, rfl, rfl⟩ | ⟨hm₂, tH₂, hI₂, rfl, rfl, rfl⟩ | ⟨hm₂, tA₂, tH₂, hA₂, hI₂, rfl, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    simp only [hB]
  · omega
  · omega
  · omega
  · have Ha := (hashI_same hB hSP hctx hI₁ hI₂)
    obtain ⟨Ha, Hc, Hl⟩ := Ha
    rw [hB] at Hc
    refine ⟨?_, ?_, ?_⟩
    · simp only [mix1_acc_A, moves_acc_A, sp1, hB, hSP, Ha]
    · rw [Hl]
    · rw [hB, Hc]
  · omega
  · omega
  · omega
  · obtain ⟨Aa, Ac, Al⟩ := afI_same ent₁ ent₂ hB hSP hL hdesc ag hA₁ hA₂
    obtain ⟨Ha, Hc, Hl⟩ := hashI_same hB hSP hctx hI₁ hI₂
    rw [hB] at Hc Ac
    refine ⟨?_, ?_, ?_⟩
    · simp only [mix2_acc_A, moves_acc_A, sp1, hB, hSP, Ha, Aa]
    · rw [Hl, Al]
    · rw [hB, Hc, Ac]

/-- The first calls of two runs are the same. -/
theorem first_same {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a)
    (hB : e₁.base = e₂.base) (hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2) (big : 144 ≤ (e₁.cpu.reg 2).toNat)
    (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p)
    (pubS : ∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m₁ a.desc) m₁ mc →
      PubS (b - 144) mc (stArgs a r))
    (pubP : ∀ mc r, Ssz.Contract.ProgressiveRoot.entry mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r) →
      AgreeOn (descriptorBytes m₁ a.desc) m₁ mc →
      PubP (b - 144) mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a r))
    {F₁ F₂ : List Access} {N₁ N₂ : Nat} {CS₁ CS₂ : List String}
    (h₁ : FirstOK b e₁ m₁ a F₁ N₁ CS₁) (h₂ : FirstOK b e₂ m₂ a F₂ N₂ CS₂) : F₁ = F₂ ∧ N₁ = N₂ ∧ CS₁ = CS₂ := by
  obtain ⟨hdesc, hctx, hL, hRd⟩ := same_facts ent₁ ag
  have hdep : (L m₂ a).depth = (L m₁ a).depth := by rw [hL]
  have hsp1 := sp1_same hSP
  have cF := ent₁.1.2.2.1
  unfold Fits at cF
  have ag1 : ∀ (s : CPU), (∀ p, readable m₁ a p → s.mem.read8 p = m₁ p) → ∀ p, RdR m₁ a p → m₁ p = mcOf s p :=
    fun s hs p hp => (hs p (rdR_readable m₁ a p hp)).symm
  rcases h₁ with ⟨hd₁, s₁, o₁, ec₁, tr₁, hsm₁, heb₁, csp₁, admc₁, hE₁, hR₁, hrun₁, rfl, rfl, rfl⟩ |
      ⟨hd₁, s₁, o₁, ec₁, tr₁, hsm₁, heb₁, csp₁, admc₁, hE₁, hR₁, hrun₁, rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨hd₂, s₂, o₂, ec₂, tr₂, hsm₂, heb₂, csp₂, admc₂, hE₂, hR₂, hrun₂, rfl, rfl, rfl⟩ |
      ⟨hd₂, s₂, o₂, ec₂, tr₂, hsm₂, heb₂, csp₂, admc₂, hE₂, hR₂, hrun₂, rfl, rfl, rfl⟩
  · -- below the spine, both
    rw [hL] at hsm₂
    have hsub : subArgs e₂ a = subArgs e₁ a := by unfold subArgs; rw [hsp1]
    rw [hsub] at admc₂ hE₂
    have off : ∀ p, RdR m₁ a p → mcOf s₁ p = mcOf s₂ p := by
      intro p hp
      have r₂ : readable m₂ a p := rdR_readable m₂ a p (by rw [hRd]; exact hp)
      rw [hR₁.agree p (rdR_readable m₁ a p hp), hR₂.agree p r₂, ag p hp]
    obtain ⟨k1, k2, k3⟩ := shared_same (m₂ := mcOf s₁) (ctx := a.ctx) ent₁.1.1 ent₁.2.1.1 cF
      (fun p hp => ag1 s₁ (fun p hp => hR₁.agree p hp) p (Or.inl (Or.inl hp)))
      (fun p hp => ag1 s₁ (fun p hp => hR₁.agree p hp) p (Or.inl (Or.inr (Or.inl hp))))
      (fun p hp => ag1 s₁ (fun p hp => hR₁.agree p hp) p (Or.inr (Or.inr hp)))
    have agS : ∀ p, RdS (mcOf s₁) (subArgs e₁ a) p → mcOf s₁ p = mcOf s₂ p := by
      intro p hp
      rcases hp with (hp | hp | hp) | hp | hp | hp
      · exact off p (Or.inl (Or.inl (by rw [← k1]; exact hp)))
      · exact off p (Or.inl (Or.inr (Or.inl hp)))
      · exact off p (Or.inl (Or.inr (Or.inr (by rw [← k2]; exact hp))))
      · exact off p (Or.inr (Or.inl hp))
      · exact range_byte hSP hsm₁ hsm₂ big hp
      · exact off p (Or.inr (Or.inr (by rw [← k3]; exact hp)))
    have T := (pubS (mcOf s₁) _ hE₁ (fun p hp => hR₁.agree p (Or.inl (Or.inl hp))) (mcOf s₂) ec₁ ec₂ hE₂ admc₁ admc₂
      (by rw [heb₁, heb₂, hB]) (by rw [csp₁, csp₂, hsp1]) agS _ _ _ _ tr₁ tr₂ (by rw [heb₁]; exact hrun₁)
      (by rw [heb₂]; exact hrun₂)).1
    obtain ⟨Ta, Tc, Tl⟩ := T
    rw [heb₁] at Tc
    rw [hB] at Tc
    refine ⟨?_, ?_, ?_⟩
    · simp only [pre_acc_A, subPath_acc_A, sp1, hB, hSP, Ta]
    · rw [Tl]
    · rw [hB, Tc]
  · exact absurd (by rw [← hdep]; exact hd₂) hd₁
  · exact absurd (by rw [hdep]; exact hd₁) hd₂
  · -- on the spine, both
    have hpr : Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e₂).toNat =
        Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e₁).toNat := by rw [hsp1]
    rw [hpr] at admc₂ hE₂
    have off : ∀ p, RdR m₁ a p → mcOf s₁ p = mcOf s₂ p := by
      intro p hp
      have r₂ : readable m₂ a p := rdR_readable m₂ a p (by rw [hRd]; exact hp)
      rw [hR₁.agree p (rdR_readable m₁ a p hp), hR₂.agree p r₂, ag p hp]
    obtain ⟨k1, k2, k3⟩ := shared_same (m₂ := mcOf s₁) (ctx := a.ctx) ent₁.1.1 ent₁.2.1.1 cF
      (fun p hp => ag1 s₁ (fun p hp => hR₁.agree p hp) p (Or.inl (Or.inl hp)))
      (fun p hp => ag1 s₁ (fun p hp => hR₁.agree p hp) p (Or.inl (Or.inr (Or.inl hp))))
      (fun p hp => ag1 s₁ (fun p hp => hR₁.agree p hp) p (Or.inr (Or.inr hp)))
    have agP : ∀ p, RdP (mcOf s₁) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e₁).toNat) p →
        mcOf s₁ p = mcOf s₂ p := by
      intro p hp
      rcases hp with (hp | hp | hp) | hp | hp | hp
      · exact off p (Or.inl (Or.inl (by rw [← k1]; exact hp)))
      · exact off p (Or.inl (Or.inr (Or.inl hp)))
      · exact off p (Or.inl (Or.inr (Or.inr (by rw [← k2]; exact hp))))
      · exact off p (Or.inr (Or.inl hp))
      · exact range_byte hSP hsm₁ hsm₂ big hp
      · exact off p (Or.inr (Or.inr (by rw [← k3]; exact hp)))
    have T := (pubP (mcOf s₁) _ hE₁ (fun p hp => hR₁.agree p (Or.inl (Or.inl hp))) (mcOf s₂) ec₁ ec₂ hE₂ admc₁ admc₂
      (by rw [heb₁, heb₂, hB]) (by rw [csp₁, csp₂, hsp1]) agP _ _ _ _ tr₁ tr₂ (by rw [heb₁]; exact hrun₁)
      (by rw [heb₂]; exact hrun₂)).1
    obtain ⟨Ta, Tc, Tl⟩ := T
    rw [heb₁] at Tc
    rw [hB] at Tc
    refine ⟨?_, ?_, ?_⟩
    · simp only [pre_acc_A, progPath_acc_A, sp1, hB, hSP, Ta]
    · rw [Tl]
    · rw [hB, Tc]

/-- **The two-run step of `ssz_level_root`.** -/
theorem pub : RootPubStep := by
  intro b m₁ a ent₁ hb _hbs eqS eqP pubS pubP m₂ e₁ e₂ ent₂ adm₁ adm₂ hB hSP ag n₁ n₂ o₁ o₂ t₁ t₂ run₁ run₂
  have adm₁' : Adm b e₁ m₁ a := adm₁
  have adm₂' : Adm b e₂ m₂ a := adm₂
  obtain ⟨hl1, -⟩ := root_stackT ent₁
  have hb' : 144 + 576 ≤ b := by
    have : tR (lvR m₁ a) ≤ b := hb
    unfold tR at this; omega
  obtain ⟨hdesc, hctx, hL, hRd⟩ := same_facts ent₁ ag
  have big : 144 ≤ (e₁.cpu.reg 2).toNat := by have := adm₁'.stackRAM; omega
  have eqS₂ : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e₂ a) → AgreeOn (descriptorBytes m₂ a.desc) m₂ mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc (subArgs e₂ a) := by
    intro mc he hag
    refine eqS mc _ he (fun p hp => ?_)
    have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp
    rw [hag p hp2]; exact (ag p (Or.inl (Or.inl hp))).symm
  have eqP₂ : ∀ mc, Ssz.Contract.ProgressiveRoot.entry mc
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e₂).toNat) →
      AgreeOn (descriptorBytes m₂ a.desc) m₂ mc →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg (Prog.machine (b - 144)) mc
        (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e₂).toNat) := by
    intro mc he hag
    refine eqP mc _ he (fun p hp => ?_)
    have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp
    rw [hag p hp2]; exact (ag p (Or.inl (Or.inl hp))).symm
  obtain ⟨out₁, F₁, M₁, FN₁, MN₁, FC₁, MC₁, hF₁, hM₁, D₁⟩ :=
    oneRun ent₁ adm₁' hb' (fun mc => eqS mc _) (fun mc => eqP mc _)
  obtain ⟨out₂, F₂, M₂, FN₂, MN₂, FC₂, MC₂, hF₂, hM₂, D₂⟩ := oneRun ent₂ adm₂' hb' eqS₂ eqP₂
  obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := D₁
  obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := D₂
  have u₁ := Ssz.RISCV64.runWith_unique run₁ dr₁
  have u₂ := Ssz.RISCV64.runWith_unique run₂ dr₂
  simp only [Prod.mk.injEq] at u₁ u₂
  obtain ⟨-, rfl⟩ := u₁
  obtain ⟨-, rfl⟩ := u₂
  obtain ⟨hF, hFN, hFC⟩ := first_same ent₁ hB hSP big ag pubS pubP hF₁ hF₂
  obtain ⟨hM, hMN, hMC⟩ := mid_same ent₁ ent₂ hB hSP ag hM₁ hM₂
  refine ⟨?_, ?_, ?_⟩
  · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
    rw [da₁, da₂, hF, hM]
    simp only [finAcc, hB, hSP]
  · show Machine.calls e₁.base t₁ = Machine.calls e₁.base t₂
    rw [dc₁, hB, dc₂, hFC, hMC]
  · rw [dl₁, dl₂, hFN, hMN]

end Ssz.RISCV64.ssz_level_root
