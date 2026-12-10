import SszProofs.ARM64.ssz_decode_value.PubGFBody
import SszProofs.ARM64.ssz_decode_value.PubGFOffsets

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (pev)
open Ssz.Layout (TypeField)
open Ssz.Reference (u32At DState fieldVariable checkSpans varSpans decBodies)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def NextField (m : Bytes) (a : Args) (V : List TypeField) (i k : Nat) (u : State) : Prop :=
  (∃ j, PosF (fsl m a) V j (k + 1) ∧ i < j ∧ u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (fa m a j)) ∨
  (k + 1 = V.length ∧ u.readReg64 (.gpr 9#5) = 0#64)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem body_loop_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {v w : Nat} {stf s1 : DState} {f0 : TypeField} {rest : List TypeField}
    (hk₁ : (nd m₁ a).kind = Ssz.Layout.kindContainer) (hk₂ : (nd m₂ a).kind = Ssz.Layout.kindContainer)
    (hf₁ : (fsl m₁ a).filter fieldVariable = f0 :: rest) (hf₂ : (fsl m₂ a).filter fieldVariable = f0 :: rest)
    (first₁ : u32At m₁ (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (first₂ : u32At m₂ (stf.pos + f0.sszOffset) = s1.pos - stf.pos)
    (chk₁ : checkSpans (varSpans m₁ stf.pos (scope m₁ a) (f0 :: rest)) = .ok ())
    (chk₂ : checkSpans (varSpans m₂ stf.pos (scope m₂ a) (f0 :: rest)) = .ok ())
    (hr₁ : ∀ j (hj : j < (f0 :: rest).length),
      ¬stopOf m₁ stf.pos (scope m₁ a) (f0 :: rest) j < u32At m₁ (stf.pos + ((f0 :: rest)[j]).sszOffset))
    (hr₂ : ∀ j (hj : j < (f0 :: rest).length),
      ¬stopOf m₂ stf.pos (scope m₂ a) (f0 :: rest) j < u32At m₂ (stf.pos + ((f0 :: rest)[j]).sszOffset)) :
    ∀ n k i st u₁ evs₁ u₂ evs₂, (f0 :: rest).length - k = n →
      Core e₁ m₁ a u₁ evs₁ → Core e₂ m₂ a u₂ evs₂ →
      u₁.pc = e₁.base + BitVec.ofNat 64 7608 → u₂.pc = e₂.base + BitVec.ofNat 64 7608 →
      LS e₁ m₁ a v stf s1 st w u₁ → LS e₂ m₂ a v stf s1 st w u₂ →
      u₁.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m₁ a i) →
      u₂.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m₂ a i) →
      PosF (fsl m₁ a) (f0 :: rest) i k → PosF (fsl m₂ a) (f0 :: rest) i k →
      decBodies (kid m₁ a) v ((varSpans m₁ stf.pos (scope m₁ a) (f0 :: rest)).take k) s1 = .ok st →
      decBodies (kid m₂ a) v ((varSpans m₂ stf.pos (scope m₂ a) (f0 :: rest)).take k) s1 = .ok st →
      RestTwo e₁ e₂ u₁ u₂ := by
  have ra := refAgree_of_pr pr
  have fEq := PF.fsl_same pr hk₁
  have haveBounds₁ := fend_of pr.he₁ hk₁
  have haveBounds₂ := fend_of pr.he₂ hk₂
  intro n
  induction n with
  | zero =>
    intro k i st u₁ evs₁ u₂ evs₂ hn _ _ _ _ _ _ _ _ pf₁ _ _ _
    have := posF_lt pf₁
    omega
  | succ n ih =>
    intro k i st u₁ evs₁ u₂ evs₂ hn c₁ c₂ pc₁ pc₂ p₁ p₂ x28₁ x28₂ pf₁ pf₂ pre₁ pre₂
    have hk := posF_lt pf₁
    let f : TypeField := ((f0 :: rest)[k]'hk)
    have hf₁' : (fsl m₁ a)[i]'pf₁.1 = f := (posF_get pf₁ hk pf₁.1).symm
    have hf₂' : (fsl m₂ a)[i]'pf₂.1 = f := (posF_get pf₂ hk pf₂.1).symm
    have hv : fieldVariable f = true := by rw [← hf₁']; exact pf₁.2.1
    have offEq := field_offset_agree pr p₁ hf₁ f (List.getElem_mem hk)
    have stopEq := field_stop_agree (k := k) pr p₁ hf₁
    let sc := stopOf m₁ stf.pos (scope m₁ a) (f0 :: rest) k - u32At m₁ (stf.pos + f.sszOffset)
    have scEq : stopOf m₂ stf.pos (scope m₂ a) (f0 :: rest) k - u32At m₂ (stf.pos + f.sszOffset) = sc := by
      unfold sc
      rw [stopEq, offEq]
    obtain ⟨x₁, x₂, _, _, a₁, a₂, aEq, xp₁, xp₂, xm₁, xm₂, r₁, r₂, v10₁, v10₂, hcont⟩ :=
      next_end_pair pr ne6360 pf₁ pf₂ hk₁ hk₂ c₁ c₂ pc₁ pc₂ x28₁ x28₂ p₁ p₂
    have px₁ := p₁.kp xm₁ (r₁ 22#5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (r₁ 25#5 (by decide) (by decide) (by decide) (by decide) (by decide))
    have px₂ := p₂.kp xm₂ (r₂ 22#5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (r₂ 25#5 (by decide) (by decide) (by decide) (by decide) (by decide))
    have xx₁ := (r₁ 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans x28₁
    have xx₂ := (r₂ 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans x28₂
    have hl₁ : u32At m₁ (stf.pos + f.sszOffset) ≤ stopOf m₁ stf.pos (scope m₁ a) (f0 :: rest) k := by
      exact Nat.le_of_not_gt (hr₁ k hk)
    have hl₂ : u32At m₂ (stf.pos + f.sszOffset) ≤ stopOf m₂ stf.pos (scope m₂ a) (f0 :: rest) k := by
      exact Nat.le_of_not_gt (hr₂ k hk)
    obtain ⟨y₁, b₁, yp₁, q10₁, q24₁, q27₁, l₁, py₁⟩ :=
      body_prep_trace pr.he₁ pr.A₁ hk₁ pf₁.1 hf₁' a₁.core xp₁ px₁ hv xx₁ v10₁ (stopOf_lt64 _ _ _ _ _ (u64_lt _ _)) hl₁
    obtain ⟨y₂, b₂, yp₂, q10₂, q24₂, q27₂, l₂, py₂⟩ :=
      body_prep_trace pr.he₂ pr.A₂ hk₂ pf₂.1 hf₂' a₂.core xp₂ px₂ hv xx₂ v10₂ (stopOf_lt64 _ _ _ _ _ (u64_lt _ _)) hl₂
    have pre := (two_of_pr a₁.seg a₂.seg aEq).trans
      (two_of_pr b₁.seg b₂.seg (by rw [pr.base, pge_T0 pr, pge_S0 pr, PF.fa_same pr]))
    have top₁ : TopCall m₁ a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ sc st :=
      var_call' p₁.hF p₁.pass hf₁ first₁ chk₁ pf₁.1 pf₁ hf₁' pre₁
    have top₂ : TopCall m₂ a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ sc st := by
      rw [← scEq]
      exact var_call' p₂.hF p₂.pass hf₂ first₂ chk₂ pf₂.1 pf₂ hf₂' pre₂
    rw [scEq] at q27₂
    obtain ⟨g₁, g₂, _, _, mid, cg₁, cg₂, pg₁, pg₂, keep₁, keep₂, frame₁, frame₂, res₁, res₂⟩ :=
      pge_de_call errNZ callStores pr ihp b₁.core b₂.core dc6460 yp₁ yp₂ (by decide) (by decide)
        i7744 (by decide) (by decide) (by decide) (by decide) q10₁ py₁.x22
        (by change (0#16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide)
        q27₁ q24₁ q10₂ py₂.x22 q27₂ q24₂ py₁.cur py₁.so top₁ py₂.cur py₂.so top₂
    have kidEq := kid_agree_e pr top₁
    rw [kidEq] at res₂
    revert res₁ res₂
    cases hc : kid m₁ a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ sc st with
    | error c =>
      intro r₁ r₂
      have verdict₁ : wv m₁ a = .error c := by
        exact wv_bodies_err p₁.hF p₁.pass hf₁ first₁ chk₁
          (bod_err (k := k + 1) (by rw [bod_step' pf₁.1 pf₁ hf₁' pre₁]; exact hc))
      have verdict₂ : wv m₂ a = .error c := by rw [ra.verdict]; exact verdict₁
      obtain ⟨f₁, s₁, fcx₁, j₁⟩ := step_cbnz_taken (ret := ret e₁) (d := 8460) cg₁.ctx pg₁ (by decide) i7748
        (by decide) (by rw [e_rr]; intro hz; apply r₁.2; rw [← r₁.1]; show (g₁.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
      obtain ⟨f₂, s₂, fcx₂, j₂⟩ := step_cbnz_taken (ret := ret e₂) (d := 8460) cg₂.ctx pg₂ (by decide) i7748
        (by decide) (by rw [e_rr]; intro hz; apply r₂.2; rw [← r₂.1]; show (g₂.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
      have cf₁ := cg₁.ext s₁ fcx₁ (good_pev1 pr.A₁ 7748) (fun j _ => j₁.regs j) (fun p _ => by rw [j₁.mem])
      have cf₂ := cg₂.ext s₂ fcx₂ (good_pev1 pr.A₂ 7748) (fun j _ => j₂.regs j) (fun p _ => by rw [j₂.mem])
      exact ((pre.trans mid).trans (two_of_pr s₁ s₂ (by rw [pr.base, pge_T0 pr]))).rest
        (pge_here_two pr cf₁ cf₂ j₁.pc j₂.pc (by rw [x, j₁.regs]; exact r₁.1)
          (by rw [x, j₂.regs]; exact r₂.1) verdict₁ verdict₂)
    | ok st' =>
      intro r₁ r₂
      have hc₂ : kid m₂ a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩
          (stopOf m₂ stf.pos (scope m₂ a) (f0 :: rest) k - u32At m₂ (stf.pos + f.sszOffset)) st = .ok st' := by
        rw [scEq, kidEq]; exact hc
      have cont₁ : NextField m₁ a (f0 :: rest) i k x₁ := hcont.imp (fun ⟨j, pf, _, h, x9, _⟩ => ⟨j, pf, h, x9⟩) (fun ⟨h, x9, _⟩ => ⟨h, x9⟩)
      have cont₂ : NextField m₂ a (f0 :: rest) i k x₂ := hcont.imp (fun ⟨j, _, pf, h, _, x9⟩ => ⟨j, pf, h, x9⟩) (fun ⟨h, _, x9⟩ => ⟨h, x9⟩)
      have p₁' := body_post_trace pr.he₁ pr.A₁ hk₁ haveBounds₁ hf₁ first₁ chk₁ pf₁ hf₁' pre₁ hc py₁ cg₁ pg₁
        keep₁ frame₁ l₁ r₁.1 r₁.2.1 r₁.2.2 cont₁
      have p₂' := body_post_trace pr.he₂ pr.A₂ hk₂ haveBounds₂ hf₂ first₂ chk₂ pf₂ hf₂' pre₂ hc₂ py₂ cg₂ pg₂
        keep₂ frame₂ l₂ r₂.1 r₂.2.1 r₂.2.2 cont₂
      rcases p₁' with ⟨j₁, pf₁', _, z₁, a₁', pc₁', ls₁, x28₁', pre₁'⟩ | ⟨h₁, z₁, s₁, at₁, step₁⟩ <;>
        rcases p₂' with ⟨j₂, pf₂', _, z₂, a₂', pc₂', ls₂, x28₂', pre₂'⟩ | ⟨h₂, z₂, s₂, at₂, step₂⟩
      · have hj := posF_index_same pf₁' (by rw [← fEq]; exact pf₂')
        subst hj
        exact ((pre.trans mid).trans (two_of_pr a₁'.seg a₂'.seg (by rw [pr.base, pge_T0 pr, pge_S0 pr]))).rest
          (ih (k + 1) j₁ st' z₁ _ z₂ _ (by rw [← Nat.sub_sub, hn]; rfl) a₁'.core a₂'.core pc₁' pc₂' ls₁ ls₂ x28₁' x28₂' pf₁' pf₂' pre₁' pre₂')
      · have := posF_lt pf₁'
        omega
      · have := posF_lt pf₂'
        omega
      · exact ((pre.trans mid).trans (two_of_pr s₁ s₂ (by rw [pr.base, pge_T0 pr, pge_S0 pr]))).rest
          (J z₁ _ z₂ _ st' step₁ at₁ at₂)

end
end Ssz.ARM64.ssz_decode_value.Pub
