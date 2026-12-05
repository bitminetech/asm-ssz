import SszProofs.ARM64.ssz_decode_value.PubAPair

/-!
Piece `PathAP`, the pair form of the checks of the fixed size leaf: from both runs at 5368 (or 5336)
the rest of both runs. Each lemma runs both runs through the same stretch (`Pr.two`) and ends at
label 280 (`TailErrA`) or at 5424 (`pair5424`).

- `pairBool`, `pairOther`, `pairBits`: the three kinds at 5368; `pair5368`: the split.
- `pair5336`: the `SCOPE` and `TRUNCATED` checks at 5336.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- A `Boolean` leaf at 5368 in both runs. -/
theorem pairBool (T2 : TailErrA) (j288 : J288P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a)
    (lf : LF m₁ a) (ls : LS m₁ a) {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (d₁ : AtLf e₁ m₁ a u₁ evs₁ 5368) (d₂ : AtLf e₂ m₂ a u₂ evs₂ 5368)
    (hb : (nd m₁ a).kind = Ssz.Layout.kindBoolean) : RestTwo e₁ e₂ u₁ u₂ := by
  have lf₂ := lf.agree ra
  have ls₂ := ls.agree ra
  have hb₂ : (nd m₂ a).kind = Ssz.Layout.kindBoolean := by rw [ra.nd]; exact hb
  have hlt : pos m₁ a < endAddr m₁ a := by have := lf.hz; have := ls.hfit; omega
  by_cases hnb : 1 < (Ssz.Layout.byteAt m₁ (pos m₁ a)).toNat
  · have hnb₂ : 1 < (Ssz.Layout.byteAt m₂ (pos m₂ a)).toNat := by
      rw [ra.pos, byte_agree pr (Nat.le_refl _) hlt]; exact hnb
    obtain ⟨v₁, s₁, k₁⟩ := lr_bool_err pr.he₁ pr.A₁ d₁ lf.hpl lf.hz lf.hk9 lf.hk7 ls.hsc ls.hfit hb hnb
    obtain ⟨v₂, s₂, k₂⟩ := lr_bool_err pr.he₂ pr.A₂ d₂ lf₂.hpl lf₂.hz lf₂.hk9 lf₂.hk7 ls₂.hsc ls₂.hfit hb₂ hnb₂
    have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr, ra.pos])
    exact two.rest (T2 e₁ e₂ m₁ m₂ a pr _ _ _ _ 16 k₁ k₂)
  · have hnb₂ : ¬(1 < (Ssz.Layout.byteAt m₂ (pos m₂ a)).toNat) := by
      rw [ra.pos, byte_agree pr (Nat.le_refl _) hlt]; exact hnb
    obtain ⟨v₁, s₁, k₁⟩ := lr_bool_ok pr.he₁ pr.A₁ d₁ lf.hz ls.hfit hb hnb
    obtain ⟨v₂, s₂, k₂⟩ := lr_bool_ok pr.he₂ pr.A₂ d₂ lf₂.hz ls₂.hfit hb₂ hnb₂
    have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr, ra.pos])
    exact two.rest (pair5424 j288 pr ra k₁ k₂ lf ls (fun h => hnb h.2)
      (fun h => by rw [hb] at h; exact absurd h.1 (by decide)))

/-- A leaf of another kind (not `Boolean`, not `BitVector`) at 5368 in both runs. -/
theorem pairOther (j288 : J288P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a)
    (lf : LF m₁ a) (ls : LS m₁ a) {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (d₁ : AtLf e₁ m₁ a u₁ evs₁ 5368) (d₂ : AtLf e₂ m₂ a u₂ evs₂ 5368)
    (hb : (nd m₁ a).kind ≠ Ssz.Layout.kindBoolean) (hv : (nd m₁ a).kind ≠ Ssz.Layout.kindBitVector) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have hb₂ : (nd m₂ a).kind ≠ Ssz.Layout.kindBoolean := by rw [ra.nd]; exact hb
  have hv₂ : (nd m₂ a).kind ≠ Ssz.Layout.kindBitVector := by rw [ra.nd]; exact hv
  obtain ⟨v₁, s₁, k₁⟩ := lr_other pr.he₁ pr.A₁ d₁ hb hv
  obtain ⟨v₂, s₂, k₂⟩ := lr_other pr.he₂ pr.A₂ d₂ hb₂ hv₂
  have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
  exact two.rest (pair5424 j288 pr ra k₁ k₂ lf ls (fun h => hb h.1) (fun h => hv h.1))

/-- A `BitVector` leaf at 5368 in both runs. -/
theorem pairBits (T2 : TailErrA) (j288 : J288P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a)
    (lf : LF m₁ a) (ls : LS m₁ a) {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (d₁ : AtLf e₁ m₁ a u₁ evs₁ 5368) (d₂ : AtLf e₂ m₂ a u₂ evs₂ 5368)
    (hb : (nd m₁ a).kind ≠ Ssz.Layout.kindBoolean) (hv : (nd m₁ a).kind = Ssz.Layout.kindBitVector) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have lf₂ := lf.agree ra
  have ls₂ := ls.agree ra
  have hb₂ : (nd m₂ a).kind ≠ Ssz.Layout.kindBoolean := by rw [ra.nd]; exact hb
  have hv₂ : (nd m₂ a).kind = Ssz.Layout.kindBitVector := by rw [ra.nd]; exact hv
  obtain ⟨v₁, s₁, k₁⟩ := lr_bits pr.he₁ pr.A₁ d₁ hb hv
  obtain ⟨v₂, s₂, k₂⟩ := lr_bits pr.he₂ pr.A₂ d₂ hb₂ hv₂
  have two₁ := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
  obtain ⟨w₁, t₁, l₁, x14₁, z₁⟩ := lr_len pr.he₁ pr.A₁ k₁
  obtain ⟨w₂, t₂, l₂, x14₂, z₂⟩ := lr_len pr.he₂ pr.A₂ k₂
  have two₂ := pr.two t₁ t₂ (by rw [pr.base, T0sp pr])
  refine two₁.rest (two₂.rest ?_)
  by_cases h8 : (nd m₁ a).length % 8 = 0
  · have h8₂ : (nd m₂ a).length % 8 = 0 := by rw [ra.nd]; exact h8
    obtain ⟨x₁, r₁, f₁⟩ := lr_len0 pr.A₁ l₁ z₁ h8
    obtain ⟨x₂, r₂, f₂⟩ := lr_len0 pr.A₂ l₂ z₂ h8₂
    have two₃ := pr.two r₁ r₂ (by rw [pr.base, T0sp pr])
    exact two₃.rest (pair5424 j288 pr ra f₁ f₂ lf ls (fun h => hb h.1) (fun h => h.2.1 h8))
  · have h8₂ : (nd m₂ a).length % 8 ≠ 0 := by rw [ra.nd]; exact h8
    obtain ⟨x₁, r₁, f₁, y₁⟩ := lr_len1 pr.A₁ l₁ z₁ h8
    obtain ⟨x₂, r₂, f₂, y₂⟩ := lr_len1 pr.A₂ l₂ z₂ h8₂
    have two₃ := pr.two r₁ r₂ (by rw [pr.base, T0sp pr])
    refine two₃.rest ?_
    have hlt : pos m₁ a + (nd m₁ a).sszSize - 1 < endAddr m₁ a := by have := lf.hz; have := ls.hfit; omega
    have hge : pos m₁ a ≤ pos m₁ a + (nd m₁ a).sszSize - 1 := by have := lf.hz; omega
    have x14₁' : x₁.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m₁ a).length &&& 7#64 := by rw [y₁]; exact x14₁
    have x14₂' : x₂.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m₂ a).length &&& 7#64 := by rw [y₂]; exact x14₂
    by_cases hbit : (Ssz.Layout.byteAt m₁ (pos m₁ a + (nd m₁ a).sszSize - 1)).toNat >>> ((nd m₁ a).length % 8) ≠ 0
    · have hbit₂ : (Ssz.Layout.byteAt m₂ (pos m₂ a + (nd m₂ a).sszSize - 1)).toNat >>> ((nd m₂ a).length % 8) ≠ 0 := by
        rw [ra.pos, ra.nd, byte_agree pr hge hlt]; exact hbit
      obtain ⟨v₁, s₁, k₁⟩ := lr_last_err pr.he₁ pr.A₁ f₁ lf.hpl lf.hz lf.hk9 lf.hk7 ls.hsc ls.hfit hb hv h8 x14₁' hbit
      obtain ⟨v₂, s₂, k₂⟩ := lr_last_err pr.he₂ pr.A₂ f₂ lf₂.hpl lf₂.hz lf₂.hk9 lf₂.hk7 ls₂.hsc ls₂.hfit hb₂ hv₂ h8₂
        x14₂' hbit₂
      have two₄ := pr.two s₁ s₂ (by rw [pr.base, T0sp pr, ra.pos, ra.nd])
      exact two₄.rest (T2 e₁ e₂ m₁ m₂ a pr _ _ _ _ 15 k₁ k₂)
    · have hbit₂ : ¬((Ssz.Layout.byteAt m₂ (pos m₂ a + (nd m₂ a).sszSize - 1)).toNat >>> ((nd m₂ a).length % 8) ≠ 0) := by
        rw [ra.pos, ra.nd, byte_agree pr hge hlt]; exact hbit
      obtain ⟨v₁, s₁, k₁⟩ := lr_last_ok pr.he₁ pr.A₁ f₁ lf.hz ls.hfit x14₁' hbit
      obtain ⟨v₂, s₂, k₂⟩ := lr_last_ok pr.he₂ pr.A₂ f₂ lf₂.hz ls₂.hfit x14₂' hbit₂
      have two₄ := pr.two s₁ s₂ (by rw [pr.base, T0sp pr, ra.pos, ra.nd])
      exact two₄.rest (pair5424 j288 pr ra k₁ k₂ lf ls (fun h => hb h.1) (fun h => hbit h.2.2))

/-- From both runs at 5368, the rest of both. -/
theorem pair5368 (T2 : TailErrA) (j288 : J288P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a)
    (lf : LF m₁ a) (ls : LS m₁ a) {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (d₁ : AtLf e₁ m₁ a u₁ evs₁ 5368) (d₂ : AtLf e₂ m₂ a u₂ evs₂ 5368) : RestTwo e₁ e₂ u₁ u₂ := by
  by_cases hb : (nd m₁ a).kind = Ssz.Layout.kindBoolean
  · exact pairBool T2 j288 pr ra lf ls d₁ d₂ hb
  · by_cases hv : (nd m₁ a).kind = Ssz.Layout.kindBitVector
    · exact pairBits T2 j288 pr ra lf ls d₁ d₂ hb hv
    · exact pairOther j288 pr ra lf ls d₁ d₂ hb hv

/-- From both runs at 5336 (the fixed size leaf), the rest of both. -/
theorem pair5336 (T2 : TailErrA) (j288 : J288P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a)
    (lf : LF m₁ a) {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (d₁ : AtPl e₁ m₁ a u₁ evs₁ 5336) (d₂ : AtPl e₂ m₂ a u₂ evs₂ 5336) : RestTwo e₁ e₂ u₁ u₂ := by
  have lf₂ := lf.agree ra
  have pe : pos m₁ a ≤ endAddr m₁ a := pr.he₁.2.2.2.2.2.2.1
  by_cases hsc : scope m₁ a = (nd m₁ a).sszSize
  · have hsc₂ : scope m₂ a = (nd m₂ a).sszSize := by rw [ra.scope, ra.nd]; exact hsc
    by_cases htr : endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize
    · have htr₂ : endAddr m₂ a - pos m₂ a < (nd m₂ a).sszSize := by rw [ra.endA, ra.pos, ra.nd]; exact htr
      obtain ⟨v₁, s₁, k₁⟩ := lh_err5 pr.he₁ pr.A₁ d₁ lf.hpl lf.hz lf.hk9 lf.hk7 hsc htr
      obtain ⟨v₂, s₂, k₂⟩ := lh_err5 pr.he₂ pr.A₂ d₂ lf₂.hpl lf₂.hz lf₂.hk9 lf₂.hk7 hsc₂ htr₂
      have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
      exact two.rest (T2 e₁ e₂ m₁ m₂ a pr _ _ _ _ 5 k₁ k₂)
    · have htr₂ : ¬(endAddr m₂ a - pos m₂ a < (nd m₂ a).sszSize) := by rw [ra.endA, ra.pos, ra.nd]; exact htr
      obtain ⟨v₁, s₁, k₁⟩ := lh_ok pr.he₁ pr.A₁ d₁ hsc htr
      obtain ⟨v₂, s₂, k₂⟩ := lh_ok pr.he₂ pr.A₂ d₂ hsc₂ htr₂
      have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
      have ls : LS m₁ a := ⟨hsc, by omega⟩
      exact two.rest (pair5368 T2 j288 pr ra lf ls k₁ k₂)
  · have hsc₂ : scope m₂ a ≠ (nd m₂ a).sszSize := by rw [ra.scope, ra.nd]; exact hsc
    obtain ⟨v₁, s₁, k₁⟩ := lh_err2 pr.he₁ pr.A₁ d₁ lf.hpl lf.hz lf.hk9 lf.hk7 hsc
    obtain ⟨v₂, s₂, k₂⟩ := lh_err2 pr.he₂ pr.A₂ d₂ lf₂.hpl lf₂.hz lf₂.hk9 lf₂.hk7 hsc₂
    have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
    exact two.rest (T2 e₁ e₂ m₁ m₂ a pr _ _ _ _ 2 k₁ k₂)

end

end Ssz.ARM64.ssz_decode_value.Pub
