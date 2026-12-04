import SszProofs.RISCV64.ssz_level_root.PubA

/-! The two-run step of `ssz_level_root` (`MerkleRec.root_pub : RootPubStep`).

- `oneRun`: one run as pieces with exact accesses: `pre` (24 steps), the `ssz_subtree_root` call
  (its entry, admissible entry and finished run), the middle (`MidOK`: the zero path, or the
  length mix with the `ssz_hash_pair` call), and the end (`finAcc`, 14 steps).
- `root_pub`: two runs from the same base and `sp` at memories that agree on `RdR` take the
  same branch (the `mixin` field agrees), their `ssz_subtree_root` calls have the same trace
  (the induction hypothesis: the call memories agree on `RdS`), their `ssz_hash_pair` calls have
  the same trace (`hash_same`: the `sha` address agrees), and every other access is a function
  of the base, `sp` and the arguments. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt routineBase Op Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn ctx_fields_frame sameBytes_of_agree levelAt_same)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs hpArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The middle of one run: the zero path, or the length mix with its `ssz_hash_pair` call. -/
def MidOK (b : Nat) (e : Env) (m : Bytes) (a : Args) (MID : List Access) (N : Nat) (CS : List String) : Prop :=
  ((L m a).mixin = 0 ∧ MID = [.fetch (e.base + ofN 0x13c6) 4, .read (ofN a.level + 0x30) .double] ++
      [.fetch (e.base + ofN 0x13ca) 4] ∧ N = 2 ∧ CS = []) ∨
  ((L m a).mixin ≠ 0 ∧ ∃ (s2 : CPU) (ec : Env) (tr : List Event) (u : CPU), ec.base = e.base ∧
    ssz_hash_pair.Adm ec (mcOf s2) (hpArgs a (xOf e)) ∧ Ssz.Contract.HashPair.entry (mcOf s2) (hpArgs a (xOf e)) ∧
    Ssz.Contract.HashPair.sha (mcOf s2) (hpArgs a (xOf e)) = ctxSha m a.ctx ∧
    runCall e.base ec.cpu 0 tr.length = some (u, tr) ∧ ec.cpu.reg 2 = sp1 e ∧
    MID = mixPre_acc_A (e := e) (a := a) ++ ([.fetch (e.base + ofN 0x13e2) 4] ++ Machine.accesses tr) ∧
    N = 11 + (1 + tr.length) ∧
    CS = [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base tr))

/-- **One run** with exact accesses. -/
theorem oneRun {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat} (ent : entry m a) (adm : Adm b e m a)
    (hb : 144 + 576 ≤ b)
    (eqS : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (subArgs e a)) :
    ∃ (s : CPU) (ec : Env) (tr : List Event) (out t : CPU) (MID : List Access) (N : Nat) (CS : List String),
      St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s ∧
      ec.cpu = (Op.base (.jal 1 0x4e)).step s ∧ ec.base = e.base ∧
      Admissible Image.ssz_subtree_root (Sub.args (subArgs e a)) (b - 144)
        (Ssz.Contract.SubtreeRoot.spec.readable (mcOf s) (subArgs e a))
        (Ssz.Contract.SubtreeRoot.spec.writable (mcOf s) (subArgs e a)) ec (mcOf s) ∧
      Ssz.Contract.SubtreeRoot.entry (mcOf s) (subArgs e a) ∧ RangeSetup m (mcOf s) a (sp1 e).toNat ∧
      runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧ MidOK b e m a MID N CS ∧
      Done e.base e.cpu t (pre_acc_A (e := e) (a := a) ++ ([.fetch (e.base + ofN 0x13c2) 4] ++ Machine.accesses tr) ++
          MID ++ finAcc e.base (e.cpu.reg 2))
        (24 + (1 + tr.length) + N + 14)
        ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_subtree_root) :: Machine.calls e.base tr) ++
          CS ++ []) := by
  obtain ⟨-, R⟩ := pre_acc ent adm (by omega)
  obtain ⟨s, g0, st⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  obtain ⟨out, ec, tr, hec, heb, admc, hE, hD, hrun, g1, P, hR⟩ := callSubT ent adm hb eqS st
  rw [st.pc] at g1
  have h : After1 b e m a s out := ⟨st, P, hR⟩
  by_cases hm : (L m a).mixin = 0
  · obtain ⟨u, g2, hu⟩ := pathZeroT ent adm hb h hm
    obtain ⟨t, d, -, -, -⟩ := finish adm (by omega) hu
    exact ⟨s, ec, tr, out, t, _, 2, [], st, hec, heb, admc, hE, hR, hrun, Or.inl ⟨hm, rfl, rfl, rfl⟩,
      ((g0.trans g1).trans g2).done d⟩
  · obtain ⟨u, s2, ec2, tr2, heb2, adm2, hE2, hsha2, hrun2, hsp2, g2, hu⟩ := pathMixT ent adm hb h hm
    obtain ⟨t, d, -, -, -⟩ := finish adm (by omega) hu
    exact ⟨s, ec, tr, out, t, _, _, _, st, hec, heb, admc, hE, hR, hrun,
      Or.inr ⟨hm, s2, ec2, tr2, u, heb2, adm2, hE2, hsha2, hrun2, hsp2, rfl, rfl, rfl⟩,
      ((g0.trans g1).trans g2).done d⟩

end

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

/-- **The two-run step of `ssz_level_root`.** -/
theorem _root_.Ssz.RISCV64.MerkleRec.root_pub : RootPubStep := by
  intro b m₁ a ent₁ hb _hbs eqS pubS m₂ e₁ e₂ ent₂ adm₁ adm₂ hB hSP ag n₁ n₂ o₁ o₂ t₁ t₂ run₁ run₂
  have adm₁' : Adm b e₁ m₁ a := adm₁
  have adm₂' : Adm b e₂ m₂ a := adm₂
  have hRd : RdR m₂ a = RdR m₁ a := rdR_eq ent₁ ag
  have cF := ent₁.1.2.2.1
  unfold Fits at cF
  obtain ⟨hdesc, -, -⟩ := shared_same (ctx := a.ctx) ent₁.1.1 ent₁.2.1.1 cF (fun p hp => ag p (Or.inl hp))
    (fun p hp => ag p (Or.inr (Or.inl hp))) (fun p hp => ag p (Or.inr (Or.inr (Or.inr (Or.inr hp)))))
  have hctx : ctxSha m₂ a.ctx = ctxSha m₁ a.ctx :=
    (ctx_fields_frame (sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) cF)).2.2.2.2.1
  have lF := ent₁.2.2.2.1
  unfold Fits levelSize at lF
  have hL : L m₂ a = L m₁ a :=
    levelAt_same (sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm) (by omega))
  have eqS₂ : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e₂ a) → AgreeOn (descriptorBytes m₂ a.desc) m₂ mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc (subArgs e₂ a) := by
    intro mc he hag
    refine eqS mc _ he (fun p hp => ?_)
    have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp
    rw [hag p hp2]; exact (ag p (Or.inl hp)).symm
  obtain ⟨s₁, ec₁, tr₁, out₁, u₁, MID₁, N₁, CS₁, st₁, hec₁, heb₁, admc₁, hE₁, hR₁, hrun₁, mid₁, D₁⟩ :=
    oneRun ent₁ adm₁' hb (fun mc => eqS mc _)
  obtain ⟨s₂, ec₂, tr₂, out₂, u₂, MID₂, N₂, CS₂, st₂, hec₂, heb₂, admc₂, hE₂, hR₂, hrun₂, mid₂, D₂⟩ :=
    oneRun ent₂ adm₂' hb eqS₂
  obtain ⟨evs₁, dr₁, da₁, dl₁, dc₁⟩ := D₁
  obtain ⟨evs₂, dr₂, da₂, dl₂, dc₂⟩ := D₂
  have u₁ := Ssz.RISCV64.runWith_unique run₁ dr₁
  have u₂ := Ssz.RISCV64.runWith_unique run₂ dr₂
  simp only [Prod.mk.injEq] at u₁ u₂
  obtain ⟨-, rfl⟩ := u₁
  obtain ⟨-, rfl⟩ := u₂
  -- the `ssz_subtree_root` calls
  have big : 144 ≤ (e₁.cpu.reg 2).toNat := by have := adm₁'.stackRAM; omega
  have hsp1 : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [hSP]
  have hsub : subArgs e₂ a = subArgs e₁ a := by unfold subArgs; rw [hsp1]
  have csp₁ : ec₁.cpu.reg 2 = sp1 e₁ := by
    rw [hec₁, jal_reg' _ _ (by decide) (by decide)]; exact st₁.known 2 _ rfl
  have csp₂ : ec₂.cpu.reg 2 = sp1 e₂ := by
    rw [hec₂, jal_reg' _ _ (by decide) (by decide)]; exact st₂.known 2 _ rfl
  have agS : ∀ p, RdS (mcOf s₁) (subArgs e₁ a) p → mcOf s₁ p = mcOf s₂ p := by
    have off : ∀ p, RdR m₁ a p → mcOf s₁ p = mcOf s₂ p := by
      intro p hp
      have r₂ : readable m₂ a p := rdR_readable m₂ a p (by rw [hRd]; exact hp)
      rw [hR₁.agree p (rdR_readable m₁ a p hp), hR₂.agree p r₂, ag p hp]
    have ag1 : ∀ p, RdR m₁ a p → m₁ p = mcOf s₁ p := fun p hp => (hR₁.agree p (rdR_readable m₁ a p hp)).symm
    obtain ⟨h1, h2, h3⟩ := shared_same (ctx := a.ctx) ent₁.1.1 ent₁.2.1.1 cF (fun p hp => ag1 p (Or.inl hp))
      (fun p hp => ag1 p (Or.inr (Or.inl hp))) (fun p hp => ag1 p (Or.inr (Or.inr (Or.inr (Or.inr hp)))))
    intro p hp
    rcases hp with hp | hp | hp | hp | hp | hp
    · exact off p (Or.inl (by rw [← h1]; exact hp))
    · exact off p (Or.inr (Or.inl hp))
    · exact off p (Or.inr (Or.inr (Or.inl (by rw [← h2]; exact hp))))
    · exact off p (Or.inr (Or.inr (Or.inr (Or.inl hp))))
    · show s₁.mem.read8 p = s₂.mem.read8 p
      have m₂' := st₂.mem
      rw [hL] at m₂'
      exact range_byte hSP st₁.mem m₂' big hp
    · exact off p (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← h3]; exact hp)))))
  rw [hsub] at admc₂ hE₂
  have T := pubS (mcOf s₁) _ hE₁ (fun p hp => hR₁.agree p (Or.inl (Or.inl hp))) (mcOf s₂) ec₁ ec₂ hE₂ admc₁ admc₂
    (by rw [heb₁, heb₂, hB]) (by rw [csp₁, csp₂, hsp1]) agS _ _ _ _ tr₁ tr₂ (by rw [heb₁]; exact hrun₁)
    (by rw [heb₂]; exact hrun₂)
  obtain ⟨Ta, Tc, Tl⟩ := T
  rw [heb₁] at Tc
  -- the middle
  rw [hB] at Tc
  have hmx : (L m₂ a).mixin = (L m₁ a).mixin := by rw [hL]
  rcases mid₁ with ⟨hm₁, rfl, rfl, rfl⟩ | ⟨hm₁, sH₁, cH₁, trH₁, vH₁, hebH₁, admH₁, entH₁, shaH₁, runH₁, cspH₁, rfl, rfl, rfl⟩ <;>
    rcases mid₂ with ⟨hm₂, rfl, rfl, rfl⟩ | ⟨hm₂, sH₂, cH₂, trH₂, vH₂, hebH₂, admH₂, entH₂, shaH₂, runH₂, cspH₂, rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
      rw [da₁, da₂, Ta]
      simp only [pre_acc_A, finAcc, hB, hSP]
    · rw [dc₁, hB, dc₂, Tc]
    · rw [dl₁, dl₂, Tl]
  · exact absurd (by rw [hmx]; exact hm₁) hm₂
  · exact absurd (by rw [← hmx]; exact hm₂) hm₁
  · have hx : xOf e₂ = xOf e₁ := by unfold xOf; rw [hsp1]
    rw [hx] at admH₂ entH₂ shaH₂
    have HT := ssz_hash_pair.hash_same entH₁ entH₂ admH₁ admH₂ (by rw [hebH₁, hebH₂, hB])
      (by rw [cspH₁, cspH₂, hsp1]) (by rw [shaH₁, shaH₂, hctx]) (by rw [hebH₁]; exact runH₁)
      (by rw [hebH₂]; exact runH₂)
    obtain ⟨Ha, Hc, Hl⟩ := HT
    rw [hebH₁, hB] at Hc
    refine ⟨?_, ?_, ?_⟩
    · show List.flatMap (·.1) t₁ = List.flatMap (·.1) t₂
      rw [da₁, da₂, Ta, Ha]
      simp only [pre_acc_A, mixPre_acc_A, finAcc, sp1, hB, hSP]
    · rw [dc₁, hB, dc₂, Tc, Hc]
    · rw [dl₁, dl₂, Tl, Hl]

end Ssz.RISCV64.ssz_level_root
