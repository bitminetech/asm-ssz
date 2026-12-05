import SszProofs.ARM64.ssz_decode_value.PubGFSpan
import SszProofs.ARM64.ssz_decode_value.PubGFBodyPair
import SszProofs.ARM64.ssz_decode_value.PubGB9

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Layout (TypeField)
open Ssz.Reference (DState u32At fieldVariable)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem span_loop_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {v w i0 : Nat} {stf s1 : DState} {f0 : TypeField} {rest : List TypeField}
    (hk₁ : (nd m₁ a).kind = Ssz.Layout.kindContainer) (hk₂ : (nd m₂ a).kind = Ssz.Layout.kindContainer)
    (hf₁ : (fsl m₁ a).filter fieldVariable = f0 :: rest) (hf₂ : (fsl m₂ a).filter fieldVariable = f0 :: rest)
    (first₁ : u32At m₁ (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (first₂ : u32At m₂ (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (hw₁ : w = fa m₁ a i0) (hw₂ : w = fa m₂ a i0)
    (pf₁0 : PosF (fsl m₁ a) (f0 :: rest) i0 0) (pf₂0 : PosF (fsl m₂ a) (f0 :: rest) i0 0) :
    ∀ n k i u₁ evs₁ u₂ evs₂, (f0 :: rest).length - k = n →
      Core e₁ m₁ a u₁ evs₁ → Core e₂ m₂ a u₂ evs₂ →
      u₁.pc = e₁.base + BitVec.ofNat 64 6260 → u₂.pc = e₂.base + BitVec.ofNat 64 6260 →
      LS e₁ m₁ a v stf s1 s1 w u₁ → LS e₂ m₂ a v stf s1 s1 w u₂ →
      u₁.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m₁ a i) →
      u₂.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m₂ a i) →
      PosF (fsl m₁ a) (f0 :: rest) i k → PosF (fsl m₂ a) (f0 :: rest) i k →
      (∀ j (hj : j < k) (hjl : j < (f0 :: rest).length),
        ¬stopOf m₁ stf.pos (scope m₁ a) (f0 :: rest) j < u32At m₁ (stf.pos + ((f0 :: rest)[j]).sszOffset)) →
      (∀ j (hj : j < k) (hjl : j < (f0 :: rest).length),
        ¬stopOf m₂ stf.pos (scope m₂ a) (f0 :: rest) j < u32At m₂ (stf.pos + ((f0 :: rest)[j]).sszOffset)) →
      RestTwo e₁ e₂ u₁ u₂ := by
  have fEq := PF.fsl_same pr hk₁
  have fend₁ := fend_of pr.he₁ hk₁
  have fend₂ := fend_of pr.he₂ hk₂
  intro n
  induction n with
  | zero =>
    intro k i u₁ evs₁ u₂ evs₂ hn _ _ _ _ _ _ _ _ pf₁ _ _ _
    have := posF_lt pf₁
    omega
  | succ n ih =>
    intro k i u₁ evs₁ u₂ evs₂ hn c₁ c₂ pc₁ pc₂ p₁ p₂ x28₁ x28₂ pf₁ pf₂ hall₁ hall₂
    have hk := posF_lt pf₁
    have offEq : u32At m₂ (stf.pos + ((fsl m₂ a)[i]'pf₂.1).sszOffset) =
        u32At m₁ (stf.pos + ((fsl m₁ a)[i]'pf₁.1).sszOffset) := by
      rw [← posF_get pf₂ hk pf₂.1, ← posF_get pf₁ hk pf₁.1]
      exact field_offset_agree pr p₁ hf₁ _ (List.getElem_mem hk)
    have stopEq := field_stop_agree (k := k) pr p₁ hf₁
    have offsetAddrEq : ((fsl m₂ a)[i]'pf₂.1).sszOffset = ((fsl m₁ a)[i]'pf₁.1).sszOffset := by
      rw [← posF_get pf₂ hk pf₂.1, ← posF_get pf₁ hk pf₁.1]
    obtain ⟨x₁, x₂, _, _, a₁, a₂, aEq, xp₁, xp₂, xm₁, xm₂, r₁, r₂, v10₁, v10₂, cont⟩ :=
      next_end_pair pr ne6260 pf₁ pf₂ hk₁ hk₂ c₁ c₂ pc₁ pc₂ x28₁ x28₂ p₁ p₂
    have px₁ := p₁.kp xm₁ (r₁ 22#5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (r₁ 25#5 (by decide) (by decide) (by decide) (by decide) (by decide))
    have px₂ := p₂.kp xm₂ (r₂ 22#5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (r₂ 25#5 (by decide) (by decide) (by decide) (by decide) (by decide))
    have xx₁ := (r₁ 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans x28₁
    have xx₂ := (r₂ 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans x28₂
    have cont₁ : NextField m₁ a (f0 :: rest) i k x₁ := cont.imp (fun ⟨j, p, _, h, x9, _⟩ => ⟨j, p, h, x9⟩) (fun ⟨h, x9, _⟩ => ⟨h, x9⟩)
    have cont₂ : NextField m₂ a (f0 :: rest) i k x₂ := cont.imp (fun ⟨j, _, p, h, _, x9⟩ => ⟨j, p, h, x9⟩) (fun ⟨h, _, x9⟩ => ⟨h, x9⟩)
    have o₁ := span_check_trace pr.he₁ pr.A₁ hk₁ fend₁ hf₁ first₁ hw₁ pf₁ a₁.core xp₁ px₁ xx₁ v10₁ cont₁ hall₁
    have o₂ := span_check_trace pr.he₂ pr.A₂ hk₂ fend₂ hf₂ first₂ hw₂ pf₂ a₂.core xp₂ px₂ xx₂ v10₂ cont₂ hall₂
    dsimp only at o₁ o₂
    have start := two_of_pr a₁.seg a₂.seg aEq
    rcases o₁ with ⟨le₁, j₁, pos₁, lt₁, z₁, s₁, zp₁, ls₁, x₁', more₁⟩ |
      ⟨le₁, last₁, z₁, s₁, zp₁, ls₁, x₁', chk₁, all₁⟩ | ⟨lt₁, last₁, err₁⟩ | ⟨lt₁, last₁, err₁⟩ <;>
      rcases o₂ with ⟨le₂, j₂, pos₂, lt₂, z₂, s₂, zp₂, ls₂, x₂', more₂⟩ |
        ⟨le₂, last₂, z₂, s₂, zp₂, ls₂, x₂', chk₂, all₂⟩ | ⟨lt₂, last₂, err₂⟩ | ⟨lt₂, last₂, err₂⟩
    all_goals
      try solve
        | rw [offEq, stopEq] at lt₂
          exact False.elim ((Nat.not_lt.mpr le₁) lt₂)
        | rw [offEq, stopEq] at le₂
          exact False.elim ((Nat.not_lt.mpr le₂) lt₁)
        | exact False.elim ((Nat.ne_of_lt (posF_lt pos₁)) last₂)
        | exact False.elim ((Nat.ne_of_lt (posF_lt pos₂)) last₁)
        | exact False.elim (last₁ last₂)
        | exact False.elim (last₂ last₁)
    · have hj := posF_index_same pos₁ (by rw [← fEq]; exact pos₂)
      subst hj
      exact (start.trans (two_of_pr s₁.seg s₂.seg
        (by rw [pr.base, pge_T0 pr, pge_S0 pr, PF.fa_same pr, offsetAddrEq]))).rest
        (ih (k + 1) j₁ z₁ _ z₂ _ (by rw [← Nat.sub_sub, hn]; rfl) s₁.core s₂.core zp₁ zp₂ ls₁ ls₂ x₁' x₂' pos₁ pos₂ more₁ more₂)
    · exact (start.trans (two_of_pr s₁.seg s₂.seg
        (by rw [pr.base, pge_T0 pr, pge_S0 pr, PF.fa_same pr, offsetAddrEq]))).rest
        (body_loop_pair pr ihp J hk₁ hk₂ hf₁ hf₂ first₁ first₂ chk₁ chk₂ all₁ all₂ _ 0 i0 s1 z₁ _ z₂ _
          rfl s₁.core s₂.core zp₁ zp₂ ls₁ ls₂ x₁' x₂' pf₁0 pf₂0 rfl rfl)
    · exact start.rest (pair_err tail_err_n pr err₁ err₂
        (by rw [pr.base, pge_T0 pr, pge_S0 pr, PF.fa_same pr, offsetAddrEq]))
    · exact start.rest (pair_err tail_err_n pr err₁ err₂
        (by rw [pr.base, pge_T0 pr, pge_S0 pr, PF.fa_same pr, offsetAddrEq]))

end
end Ssz.ARM64.ssz_decode_value.Pub
