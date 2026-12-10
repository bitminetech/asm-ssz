import SszProofs.RISCV64.ssz_decode_value.PubGA5

/-! **Group A for two calls**: `groupAT : GroupAT`, the pair version of `groupAP` (the leaf and the
dispatch to labels 20, 30 and 40). Every block has an explicit access list (`extract_lists`) that
depends on the load base, `sp`, the arguments and the numbers of the call only; the copy loop is an
induction with the pair invariant (`copyLoopPair`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

/-- The leaf from 0x15b0 for two calls: every check of `decLeaf` and the copy. -/
theorem leafOutPair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hp : (sl C₁).form = formPlace) (hs : (nd C₁).sszSize ≠ 0)
    (hin : inner C₁ = vL C₁) (hvv : vL C₁ = vL C₂) :
    OutcomePair C₁ C₂ 0x15b0 (V3 C₁) (V3 C₂) (M0 C₁) (M0 C₂) (vL C₁) (vL C₂) := by
  by_cases h1 : scope C₁.m C₁.a ≠ (nd C₁).sszSize
  · exact OutcomePair.err (c := 2) hvv (by unfold vL decLeaf; rw [if_pos h1]; rfl) (pair_leafScope g₁ g₂ h hp h1)
  have h1' : scope C₁.m C₁.a = (nd C₁).sszSize := not_not.mp h1
  have P1 := pair_leafPre g₁ g₂ h hp h1'
  by_cases h2 : endAddr C₁.m C₁.a < (st0 C₁).pos + (nd C₁).sszSize
  · exact OutcomePair.pre P1 (OutcomePair.err (c := 5) hvv
      (by unfold vL decLeaf; rw [if_neg h1, if_pos h2]; rfl) (pair_leafTrunc g₁ g₂ h hp h2))
  have hPS : (st0 C₁).pos + (nd C₁).sszSize ≤ endAddr C₁.m C₁.a := by omega
  have P2 := P1.trans (pair_leafPre2 g₁ g₂ h hp h2)
  have okC : vL C₁ = .ok (stL C₁) → RunPair C₁ C₂ 0x15f8 (VC C₁) (VC C₂) (M0 C₁) (M0 C₂) 0x1c62 (viewOk C₁)
      (viewOk C₂) (fun mem => Frm C₁ mem ∧ Cur C₁ (stL C₁) mem) (fun mem => Frm C₂ mem ∧ Cur C₂ (stL C₁) mem) :=
    fun hv' => by
      have := pair_copy0 g₁ g₂ h hp hs (hin.trans hv') hPS
      rw [agr_stL g₁ h hp hPS] at this
      exact this
  by_cases hb : (nd C₁).kind = kindBoolean
  · by_cases h3 : 1 < (byteAt C₁.m (st0 C₁).pos).toNat
    · exact OutcomePair.err (c := 16) hvv
        (by unfold vL decLeaf; rw [if_neg h1, if_neg h2, if_pos ⟨hb, h3⟩]; rfl)
        (P2.trans (pair_boolBad g₁ g₂ h hp hb hs hPS h3))
    · have hv' : vL C₁ = .ok (stL C₁) := by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => h3 h.2),
          if_neg (fun h => by rw [hb] at h; exact absurd h.1 (by decide))]
        rfl
      exact OutcomePair.ok hvv hv' ((P2.trans (pair_boolOk g₁ g₂ h hp hb hs hPS h3)).trans (okC hv'))
  have P3 := P2.trans (pair_notBool g₁ g₂ h hp hb)
  by_cases hbv : (nd C₁).kind = kindBitVector
  · have P4 := P3.trans (pair_bvPre g₁ g₂ h hp hbv)
    by_cases h4 : (nd C₁).length % 8 = 0
    · have hv' : vL C₁ = .ok (stL C₁) := by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_neg (fun h => h.2.1 h4)]
        rfl
      exact OutcomePair.ok hvv hv' ((P4.trans (pair_bvZero g₁ g₂ h hp h4)).trans (okC hv'))
    have P5 := P4.trans (pair_bvTail g₁ g₂ h hp hs hPS h4)
    by_cases h5 : padV C₁ ≠ 0
    · exact OutcomePair.err (c := 15) hvv (by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_pos ⟨hbv, h4, h5⟩]; rfl)
        (P5.trans (pair_bvBad g₁ g₂ h hp hs hPS h5))
    · have hv' : vL C₁ = .ok (stL C₁) := by
        unfold vL decLeaf
        rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_neg (fun h => h5 h.2.2)]
        rfl
      exact OutcomePair.ok hvv hv'
        ((P5.trans (pair_bvOk g₁ g₂ h hp hs hPS (not_not.mp h5))).trans (okC hv'))
  · have hv' : vL C₁ = .ok (stL C₁) := by
      unfold vL decLeaf
      rw [if_neg h1, if_neg h2, if_neg (fun h => hb h.1), if_neg (fun h => hbv h.1)]
      rfl
    exact OutcomePair.ok hvv hv' ((P3.trans (pair_notBV g₁ g₂ h hp hbv)).trans (okC hv'))

/-! ## The dispatch to the four cases -/

theorem leafBodyT (g : GoodPair C₁ C₂) (h : IsLeaf C₁) : BodyPair C₁ C₂ := by
  have g₁ := g.g₁
  have g₂ := g.g₂
  have ag := g.agree
  have h₂ : IsLeaf C₂ := (Agree2.isLeaf g₁ ag).mpr h
  have hin₁ : inner C₁ = vL C₁ := inner_leaf h
  have hin₂ : inner C₂ = vL C₂ := inner_leaf h₂
  have hvv : vL C₁ = vL C₂ := hin₁.symm.trans ((Agree2.inner g₁ ag).trans hin₂)
  obtain ⟨hp, hs, hk, hv⟩ := h
  unfold BodyPair
  rw [g₁.view0_eq, g₂.view0_eq, hin₁, hin₂]
  exact OutcomePair.pre (pair_preLeaf g₁ g₂ ag hp hs hk hv) (leafOutPair g₁ g₂ ag hp hs hin₁ hvv)

theorem a20T (g : GoodPair C₁ C₂) (h : Is20 C₁) (ho : Out20Pair C₁ C₂) : BodyPair C₁ C₂ := by
  have g₁ := g.g₁
  have g₂ := g.g₂
  have ag := g.agree
  have h₂ : Is20 C₂ := (Agree2.is20 g₁ ag).mpr h
  unfold BodyPair
  rw [g₁.view0_eq, g₂.view0_eq, inner_20 h, inner_20 h₂]
  obtain ⟨hp, hs, hk, hv⟩ := h
  exact OutcomePair.pre (pair_pre20 g₁ g₂ ag hp hs hk hv) ho

theorem a30T (g : GoodPair C₁ C₂) (h : Is30 C₁) (ho : Out30Pair C₁ C₂) : BodyPair C₁ C₂ := by
  have g₁ := g.g₁
  have g₂ := g.g₂
  have ag := g.agree
  have h₂ : Is30 C₂ := (Agree2.is30 g₁ ag).mpr h
  unfold BodyPair
  rw [g₁.view0_eq, g₂.view0_eq]
  rcases h with ⟨hp, hs⟩ | ⟨hp, hk⟩
  · have hp₂ : (sl C₂).form = formPlace := by rw [Agree2.sl g₁ ag]; exact hp
    have hs₂ : (nd C₂).sszSize = 0 := by rw [Agree2.nd g₁ ag]; exact hs
    rw [inner_30p hp hs, inner_30p hp₂ hs₂]
    exact OutcomePair.pre (pair_pre30p g₁ g₂ ag hp hs) ho
  · have hp₂ : (sl C₂).form ≠ formPlace := by rw [Agree2.sl g₁ ag]; exact hp
    have hk₂ : (nd C₂).kind ≠ kindContainer := by rw [Agree2.nd g₁ ag]; exact hk
    rw [inner_30n hp hk, inner_30n hp₂ hk₂]
    exact OutcomePair.pre (pair_pre30n g₁ g₂ ag hp hk) ho

theorem a40T (g : GoodPair C₁ C₂) (h : Is40 C₁) (ho : Out40Pair C₁ C₂) : BodyPair C₁ C₂ := by
  have g₁ := g.g₁
  have g₂ := g.g₂
  have ag := g.agree
  have h₂ : Is40 C₂ := (Agree2.is40 g₁ ag).mpr h
  unfold BodyPair
  rw [g₁.view0_eq, g₂.view0_eq]
  rcases h with ⟨hp, hs, hk⟩ | ⟨hp, hk⟩
  · have hp₂ : (sl C₂).form = formPlace := by rw [Agree2.sl g₁ ag]; exact hp
    have hs₂ : (nd C₂).sszSize ≠ 0 := by rw [Agree2.nd g₁ ag]; exact hs
    have hk₂ : (nd C₂).kind = kindContainer := by rw [Agree2.nd g₁ ag]; exact hk
    rw [inner_40p hp hs hk, inner_40p hp₂ hs₂ hk₂]
    exact OutcomePair.pre (pair_pre40p g₁ g₂ ag hp hs hk) ho
  · have hp₂ : (sl C₂).form ≠ formPlace := by rw [Agree2.sl g₁ ag]; exact hp
    have hk₂ : (nd C₂).kind = kindContainer := by rw [Agree2.nd g₁ ag]; exact hk
    rw [inner_40n hp hk, inner_40n hp₂ hk₂]
    exact OutcomePair.pre (pair_pre40n g₁ g₂ ag hp hk) ho

end

/-- **Group A for two calls**: the leaf and the dispatch (the pair form of `groupAP`). -/
theorem groupAT : GroupAT := fun _ _ g => ⟨leafBodyT g, a20T g, a30T g, a40T g⟩

end Ssz.RISCV64.ssz_decode_value.Pub
