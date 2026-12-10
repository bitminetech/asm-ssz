import SszProofs.RISCV64.ssz_deserialize.PubAccept

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.VL
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup)
open Ssz.Proofs.Reference.Frame (sameBytes_of_agree u64At_same)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {J : Nat} {xn : List (Addr × Addr)} {ca : Env} {out : CPU} {tr : List Event}

private theorem finishResumeRefusal (g : Good base e m a P) (hp : P.nScr ≤ P.scr)
    (O : Out base e m a P xn J out tr ca) {A n} (stat : out.reg 10 = 0)
    (post : RF base out (Q e m a) (J + 4) [] (viewA a P 0) 0x203c [] (viewF P 6) A n) :
    ∃ t, Done base out t (A ++ leaveAcc base 0x203c P.sp) (n + 13) [] := by
  have st : St Tr2 base out (J + 4) [] (viewA a P 0) out :=
    ⟨O.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, known_after O 0 stat⟩
  obtain ⟨u, seg, hu⟩ := post.1 O.placed out st
  have huMem : u.mem = out.mem := hu.mem
  obtain ⟨t, tail, -⟩ := finishRestored g (callFacts g hp) (Auth.trans' O.auth hu.auth) hu.pc
    (hu.known 2 _ rfl) ((hu.frame 8 (by decide)).trans O.r8) ((hu.frame 27 (by decide)).trans O.r27)
    (fun k hk => by rw [huMem]; exact O.slots k hk)
  exact ⟨t, seg.done tail⟩

end

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}

private theorem capacitySame (g : Good base e₁ m₁ a P) (hv : P.nSsz = 0)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    u64At m₂ a.value = u64At m₁ a.value := by
  have hr : (root m₁ a).sszSize = 0 := by rw [rootRec g.ent, nrZ g]; exact hv
  have eight := g.ent.2.2.2.2.1 hr
  have fit := g.ent.2.2.2.2.2.1
  unfold valueExtent at fit
  rw [ite_eq_left hr] at fit
  apply u64At_same (sameBytes_of_agree _ (by omega))
  intro p hp
  exact (agree p (Or.inr (Or.inr (Or.inr (Or.inr hp))))).symm

private theorem resumePair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (hp : P.nScr ≤ P.scr) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {W xn : List (Addr × Addr)} (eqW : W = xn) (hW : InFrame P.sp W) (hx : XN P xn)
    (old₁ : TopSetup m₁ (mcOf base e₁ a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m₁ a) (countOf m₁ a) 0 (u64At (mcOf base e₁ a P xn) (slN P + 40)))
    (old₂ : TopSetup m₂ (mcOf base e₂ a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m₂ a) (countOf m₂ a) 0 (u64At (mcOf base e₂ a P xn) (slN P + 40)))
    (hGo : P.nSsz ≠ 0 → FixGo P)
    {J : Nat} {ca₁ ca₂ : Env} {out₁ out₂ : CPU} {tr₁ tr₂ : List Event} {A n cs}
    (S₁ : Seg base e₁.cpu.mem e₁.cpu 0 out₁ 0 A n cs) (S₂ : Seg base e₂.cpu.mem e₂.cpu 0 out₂ 0 A n cs)
    (O₁ : Out base e₁ m₁ a P xn J out₁ tr₁ ca₁) (O₂ : Out base e₂ m₂ a P xn J out₂ tr₂ ca₂)
    {st : DState} {size : Nat} {needTest pass : Bool}
    (raw₁ : rawMeasure m₁ a = .ok st) (raw₂ : rawMeasure m₂ a = .ok st)
    (path₁ : ResumePath base out₁ e₁ m₁ a P J size needTest pass)
    (path₂ : ResumePath base out₂ e₂ m₂ a P J size needTest pass)
    (meas : (needTest && !pass) = false →
      measureWalk m₁ a = .ok (st, size) ∧ measureWalk m₂ a = .ok (st, size))
    (hsize : size < 2 ^ 64) : TracePair base e₁ e₂ := by
  have stat₁ := (rawAccept O₁ raw₁).1
  have stat₂ := (rawAccept O₂ raw₂).1
  unfold ResumePath at path₁ path₂
  by_cases ht : (needTest && !pass) = true
  · rw [if_pos ht] at path₁ path₂
    obtain ⟨t₁, D₁⟩ := finishResumeRefusal g₁ hp O₁ stat₁ path₁
    obtain ⟨t₂, D₂⟩ := finishResumeRefusal g₂ hp O₂ stat₂ path₂
    exact ⟨t₁, t₂, _, _, _, S₁.done D₁, S₂.done D₂⟩
  · rw [if_neg ht] at path₁ path₂
    obtain ⟨s₁, head₁, G₁⟩ := gateStart O₁ stat₁ path₁
    obtain ⟨s₂, head₂, G₂⟩ := gateStart O₂ stat₂ path₂
    have pre₁ := S₁.trans head₁
    have pre₂ := S₂.trans head₂
    have hf : (needTest && !pass) = false := Bool.eq_false_iff.mpr ht
    obtain ⟨hm₁, hm₂⟩ := meas hf
    by_cases hcap : P.nSsz = 0 ∧ u64At m₁ a.value < size
    · obtain ⟨hv, small⟩ := hcap
      have small₂ := (capacitySame g₁ hv agree).symm ▸ small
      obtain ⟨t₁, D₁⟩ := gateCapacityReject g₁ hp hv eqW hW hx O₁ small hsize G₁
      obtain ⟨t₂, D₂⟩ := gateCapacityReject g₂ hp hv eqW hW hx O₂ small₂ hsize G₂
      exact ⟨t₁, t₂, _, _, _, pre₁.done D₁, pre₂.done D₂⟩
    · have room₁ : (root m₁ a).sszSize = 0 → size ≤ u64At m₁ a.value := by
        intro h
        have hv : P.nSsz = 0 := by rw [rootRec g₁.ent, nrZ g₁] at h; exact h
        exact Nat.le_of_not_gt fun hs => hcap ⟨hv, hs⟩
      have room₂ : (root m₂ a).sszSize = 0 → size ≤ u64At m₂ a.value := by
        intro h
        have hv : P.nSsz = 0 := by rw [rootRec g₂.ent, nrZ g₂] at h; exact h
        rw [capacitySame g₁ hv agree]
        exact room₁ (by rw [rootRec g₁.ent, nrZ g₁]; exact hv)
      obtain ⟨_, _, f₁, _, _, wr₁⟩ := publicWriteRun g₁ hp eqW hW hx O₁ G₁ hsize hm₁ room₁ hGo old₁
      obtain ⟨_, _, f₂, _, _, wr₂⟩ := publicWriteRun g₂ hp eqW hW hx O₂ G₂ hsize hm₂ room₂ hGo old₂
      obtain ⟨B, k, cs', D₁, D₂⟩ := writePair g₁ g₂ hp agree wr₁ wr₂
      exact ⟨f₁, f₂, _, _, _, pre₁.done D₁, pre₂.done D₂⟩

private theorem endSame (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr) :
    startOf m₂ a + countOf m₂ a = startOf m₁ a + countOf m₁ a := by
  have C₁ := callFacts g₁ hp
  have C₂ := callFacts g₂ hp
  rw [← st_eq g₁ C₁, ← st_eq g₂ C₂, ← cnt_eq g₁ C₁, ← cnt_eq g₂ C₂]

theorem traceFixed (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (hp : P.nScr ≤ P.scr) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hz : P.nSsz ≠ 0) (hg : FixGo P) : TracePair base e₁ e₂ := by
  have pair := measurePairFixed g₁ g₂ agree hp hz hg
  cases h : rawMeasure m₁ a with
  | error c =>
    exact tracePairRawReject g₁ g₂ hp agree pair h Listed.at_e2
      (by have := Ssz.RISCV64.ssz_deserialize.span_ge; omega) (by decide) (by decide)
  | ok st =>
    have h₂ := (rawMeasure_same g₁ g₂ hp agree).trans h
    have en := endSame g₁ g₂ hp
    obtain ⟨ca₁, ca₂, out₁, out₂, tr₁, tr₂, A, n, cs, S₁, S₂, O₁, O₂⟩ := pair
    have p₁ := fixedResume g₁ hp hz O₁ h
    have p₂ := fixedResume g₂ hp hz O₂ h₂
    rw [en] at p₂
    apply resumePair g₁ g₂ hp agree (fixW_eq P) (inFrame_fixW P) (xn_fix P)
      (measureSetup_fixed g₁ (callFacts g₁ hp) hz) (measureSetup_fixed g₂ (callFacts g₂ hp) hz)
      (fun _ => hg) S₁ S₂ O₁ O₂ h h₂ p₁ p₂ _ (pub_lt g₁).2.2.2
    intro ht
    have pend : st.pos = startOf m₁ a + countOf m₁ a := by
      by_contra hn
      simp [hn] at ht
    rw [measure_fixed g₁ hz hg, measure_fixed g₂ hz hg, h, h₂, en]
    simp [Except.bind, pend]

theorem traceVariable (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (hp : P.nScr ≤ P.scr) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hz : P.nSsz = 0) : TracePair base e₁ e₂ := by
  have pair := measurePairVariable g₁ g₂ agree hp hz
  cases h : rawMeasure m₁ a with
  | error c =>
    exact tracePairRawReject g₁ g₂ hp agree pair h Listed.at_fa
      (by have := Ssz.RISCV64.ssz_deserialize.span_ge; omega) (by decide) (by decide)
  | ok st =>
    have h₂ := (rawMeasure_same g₁ g₂ hp agree).trans h
    have en := endSame g₁ g₂ hp
    obtain ⟨ca₁, ca₂, out₁, out₂, tr₁, tr₂, A, n, cs, S₁, S₂, O₁, O₂⟩ := pair
    have p₁ := variableResume g₁ hp hz O₁ h
    have p₂ := variableResume g₂ hp hz O₂ h₂
    rw [en] at p₂
    apply resumePair g₁ g₂ hp agree (varW_eq P) (inFrame_varW P) (xn_var P)
      (measureSetup_variable g₁ (callFacts g₁ hp) hz) (measureSetup_variable g₂ (callFacts g₂ hp) hz)
      (fun h => False.elim (h hz)) S₁ S₂ O₁ O₂ h h₂ p₁ p₂ _ (rawAccept O₁ h).2.2.1
    intro ht
    rw [measure_variable g₁ hz, measure_variable g₂ hz, h, h₂, en]
    by_cases hk : P.nKind = 4 ∨ P.nKind = 6
    · simp [Except.bind, hk]
    · have pend : st.pos = startOf m₁ a + countOf m₁ a := by
        by_contra hn
        simp only [not_or] at hk
        simp [hk, hn] at ht
      simp [Except.bind, hk, pend]

end
end Ssz.RISCV64.ssz_deserialize
