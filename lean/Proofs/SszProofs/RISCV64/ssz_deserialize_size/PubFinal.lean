import SszProofs.RISCV64.ssz_deserialize_size.Main
import SszProofs.RISCV64.ssz_deserialize_size.PubAccept

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot Verdict deSlot_fixed deSlot_var)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}

private theorem rejectInfo {e : Env} {m : Bytes} {xn J out tr ca}
    (O : Out base e m a P xn J out tr ca) {c : Nat}
    (hw : topWalk m a = .error c) : c ≠ 0 ∧ c < 2 ^ 64 := by
  have H := O.CF.result _ _ O.G.result
  change Verdict (topWalk m a) _ _ _ _ _ at H
  rw [hw] at H
  unfold Verdict at H
  exact ⟨Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ hw, H ▸ (out.reg 10).isLt⟩

theorem fixedPublicPair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) : TracePair base e₁ e₂ := by
  have forms : ∀ e m, Good base e m a P →
      u64At (mcOf base e a P (fixN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    intro e m g
    have C := callFacts g hp
    have big := spBig C
    have hs : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by
      rw [nrZ g]
      exact h0
    rw [(deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hs).1]
    change _ = formPlace
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [slN_eq g C]; bv_omega]
    exact w_formF C
  have next : ∀ e m, Good base e m a P →
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (fixN P)) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := by
    intro e m g _
    have C := callFacts g hp
    have big := spBig C
    rw [show slN P + 40 = (P.sp - ofN 120).toNat by rw [slN_eq g C]; bv_omega,
      w_nextF C, nrM g, Nat.mod_eq_of_lt (pub_lt g).2.2.2]
  have pre := callPrefixPair g₁ g₂ hp agree (fixW_eq P) (xn_fix P) forms next
    (J := 0x1a0e) (rel := 0xfffffffffffff772) at_de (by imgS) (by decide) (by decide) (fixRun base a P hp h0 hg)
  have hs := topWalk_same g₁ g₂ hp agree
  refine joinPostPair g₁ g₂ hs ?_ pre
  cases hw : topWalk m₁ a with
  | error c =>
    obtain ⟨c₁, c₂, out₁, out₂, t₁, t₂, A, n, cs, S₁, S₂, O₁, O₂⟩ := pre
    obtain ⟨hc, hc64⟩ := rejectInfo O₁ hw
    exact rejectPublic base a P hp (fixN P) at_e2 (by imgS) (by decide) (by decide) hc hc64
  | ok st => exact fixedAcceptPublic hp st

theorem variablePublicPair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) : TracePair base e₁ e₂ := by
  have forms : ∀ e m, Good base e m a P →
      u64At (mcOf base e a P (varN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    intro e m g
    have C := callFacts g hp
    have big := spBig C
    have hs : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by
      rw [nrZ g]
      exact h0
    rw [(deSlot_var (descriptorAt m a.type) 0 (startOf m a) hs).1]
    change _ = formTop
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [slN_eq g C]; bv_omega]
    exact w_formV C
  have next : ∀ e m, Good base e m a P →
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (varN P)) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := by
    intro e m g h
    rw [nrZ g] at h
    exact absurd h (fun h => h h0)
  have pre := callPrefixPair g₁ g₂ hp agree (varW_eq P) (xn_var P) forms next
    (J := 0x1a26) (rel := 0xfffffffffffff75a) at_f6 (by imgS) (by decide) (by decide) (varRun base a P hp h0)
  have hs := topWalk_same g₁ g₂ hp agree
  refine joinPostPair g₁ g₂ hs ?_ pre
  cases hw : topWalk m₁ a with
  | error c =>
    obtain ⟨c₁, c₂, out₁, out₂, t₁, t₂, A, n, cs, S₁, S₂, O₁, O₂⟩ := pre
    obtain ⟨hc, hc64⟩ := rejectInfo O₁ hw
    exact rejectPublic base a P hp (varN P) at_fa (by imgS) (by decide) (by decide) hc hc64
  | ok st => exact variableAcceptPublic hp st

theorem tracePair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : TracePair base e₁ e₂ := by
  by_cases hp : P.nScr ≤ P.scr
  · by_cases h0 : P.nSsz = 0
    · exact variablePublicPair g₁ g₂ agree hp h0
    · by_cases hg : FixGo P
      · exact fixedPublicPair g₁ g₂ agree hp h0 hg
      · have hc : refCode P ≠ 0 := by unfold refCode; split <;> decide
        have hl : refCode P < 2 ^ 64 := by unfold refCode; split <;> decide
        exact finishPrePair g₁ g₂ ((refRun base a P hp h0 hg).trans (refTail base a P (refCode P) hc hl))
  · exact finishPrePair g₁ g₂ (smallRun2 base a P (by omega))

end

/-- The RISC-V wrapper's reads, writes, calls and step count agree on public inputs. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨hb, _, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have hread : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p hp => agree p hp (fun h => h)
  have g₁ := good_of ent₁ adm₁
  have g₂ : Good e₁.base e₂ m₂ a (pubOf e₁ m₁ a) :=
    ⟨hb.symm, ent₂, adm₂, pub_same ent₁ hsp hread⟩
  obtain ⟨t₁, t₂, A, n, cs, ⟨tr₁, run₁, ac₁, len₁, call₁⟩, ⟨tr₂, run₂, ac₂, len₂, call₂⟩⟩ :=
    tracePair g₁ g₂ hread
  rw [hb] at run₂
  obtain ⟨_, rfl⟩ := Machine.exec_unique ex₁ run₁
  obtain ⟨_, rfl⟩ := Machine.exec_unique ex₂ run₂
  have hacc : Machine.accesses tr₁ = Machine.accesses tr₂ := by
    change tr₁.flatMap (·.1) = tr₂.flatMap (·.1)
    rw [ac₁, ac₂]
  refine ⟨Footprint.dataBytes_congr hacc hsp hb, Footprint.dataBytes_congr hacc hsp hb, ?_, ?_⟩
  · show Machine.calls e₁.base tr₁ = Machine.calls e₂.base tr₂
    rw [← hb, call₁, call₂]
  · show tr₁.length = tr₂.length
    rw [len₁, len₂]

end Ssz.RISCV64.ssz_deserialize_size
