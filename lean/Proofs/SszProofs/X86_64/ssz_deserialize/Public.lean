import SszProofs.X86_64.ssz_deserialize.PubWritePass
import SszProofs.X86_64.ssz_deserialize.PubLeave
import SszProofs.X86_64.ssz_deserialize.Closing

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize Ssz.Reference MerkleRec
open Ssz.X86_64.DeSer (dsr DecodeMeasureTrace piece_trace_eq)
open Ssz.X86_64.ssz_hash_tree_root (movE)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deSlot_fixed deSlot_var)

set_option maxHeartbeats 2000000 in
private theorem measurePair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (D : DecodeMeasureTrace) (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (big₁ : Big m₁ a) (big₂ : Big m₂ a) {v₁ v₂ : Cpu}
    (top₁ : TIn dsr e₁ m₁ a 0 0 (CtxBytes a) 0 v₁)
    (top₂ : TIn dsr e₂ m₂ a 0 0 (CtxBytes a) 0 v₂) :
    ∃ tr₁ w₁ tr₂ w₂ status sz, PairPiece e₁ e₂ m₁ m₂ a v₁ v₂ w₁ w₂ tr₁ tr₂ ∧
      DExit e₁ m₁ a (CtxBytes a) w₁ status sz ∧ DExit e₂ m₂ a (CtxBytes a) w₂ status sz ∧
      MeasureVerdict m₁ a status sz := by
  obtain ⟨_, _, _, _, q₁, q₂, fTop, vTop, oTop⟩ :=
    top_same h₁ h₂ E A topSite1 top₁ top₂ big₁ big₂
  have top : PairPiece e₁ e₂ m₁ m₂ a _ _ _ _ _ _ := ⟨13, q₁, q₂, oTop⟩
  have node := A.rootNode h₁.desc_valid
  by_cases var : (rootNode m₁ a.type).sszSize = 0
  · have var₂ : (rootNode m₂ a.type).sszSize = 0 := by rwa [node]
    obtain ⟨_, s₁, _, s₂, p₁, p₂, c₁, c₂, S⟩ :=
      var_pre_same preSite1 h₁ h₂ E A big₁ big₂ var (vTop var).1 (vTop var).2
    have pre := top.append (q := ⟨5, p₁, p₂, S⟩)
    have form₁ : 2 = (deSlot (descriptorAt m₁ a.type) 0).form := by
      rw [(deSlot_var _ 0 0 (by rw [h₁.nodeRec_root]; exact var)).1]; rfl
    have form₂ : 2 = (deSlot (descriptorAt m₂ a.type) 0).form := by
      rw [(deSlot_var _ 0 0 (by rw [h₂.nodeRec_root]; exact var₂)).1]; rfl
    obtain ⟨_, g₁, _, _, p₁, u₁, Mc₁⟩ := h₁.call_run_observed measureVariableSite big₁ s₁ c₁ form₁
      decoderFrame Ssz.X86_64.DeSer.decode_step_bound
    obtain ⟨_, g₂, _, _, p₂, u₂, Mc₂⟩ := h₂.call_run_observed measureVariableSite big₂ s₂ c₂ form₂
      decoderFrame Ssz.X86_64.DeSer.decode_step_bound
    obtain ⟨Sc, L⟩ := measure_pair_trace D h₁ h₂ E A hp measureVariableSite big₁ big₂ c₁ c₂ form₁ Mc₁ Mc₂
    have pre := pre.append (PairPiece.of_same p₁ p₂ Sc L)
    obtain ⟨_, x₁, _, x₂, n, st, sz, r₁, r₂, et₁, et₂, verdict, St⟩ :=
      var_tail_same h₁ h₂ E A big₁ big₂ var c₁ c₂ u₁ u₂
    exact ⟨_, x₁, _, x₂, st, sz, pre.append ⟨n, r₁, r₂, St⟩, et₁, et₂, verdict⟩
  · have var₂ : (rootNode m₂ a.type).sszSize ≠ 0 := by rwa [node]
    obtain ⟨_, g₁, _, g₂, n, q₁, q₂, yes, no, Sc⟩ := chk_same h₁ h₂ E A checkSite1 (fTop var).1 (fTop var).2
    have pre := top.append (q := ⟨n, q₁, q₂, Sc⟩)
    by_cases pass : Setup.FixPass m₁ a
    · obtain ⟨_, s₁, _, s₂, p₁, p₂, c₁, c₂, Sf⟩ :=
        fix_pre_same preSite1 h₁ h₂ E A big₁ big₂ var (yes pass).1 (yes pass).2
      have pre := pre.append (q := ⟨8, p₁, p₂, Sf⟩)
      have form₁ : 0 = (deSlot (descriptorAt m₁ a.type) 0).form := by
        rw [(deSlot_fixed _ 0 0 (by rw [h₁.nodeRec_root]; exact var)).1]; rfl
      have form₂ : 0 = (deSlot (descriptorAt m₂ a.type) 0).form := by
        rw [(deSlot_fixed _ 0 0 (by rw [h₂.nodeRec_root]; exact var₂)).1]; rfl
      obtain ⟨_, d₁, _, _, p₁, u₁, Md₁⟩ := h₁.call_run_observed measureFixedSite big₁ s₁ c₁ form₁
        decoderFrame Ssz.X86_64.DeSer.decode_step_bound
      obtain ⟨_, d₂, _, _, p₂, u₂, Md₂⟩ := h₂.call_run_observed measureFixedSite big₂ s₂ c₂ form₂
        decoderFrame Ssz.X86_64.DeSer.decode_step_bound
      obtain ⟨Sd, L⟩ := measure_pair_trace D h₁ h₂ E A hp measureFixedSite big₁ big₂ c₁ c₂ form₁ Md₁ Md₂
      have pre := pre.append (PairPiece.of_same p₁ p₂ Sd L)
      obtain ⟨_, x₁, _, x₂, n, st, sz, r₁, r₂, et₁, et₂, verdict, St⟩ :=
        fix_tail_same h₁ h₂ E A big₁ big₂ var pass c₁ c₂ u₁ u₂
      exact ⟨_, x₁, _, x₂, st, sz, pre.append ⟨n, r₁, r₂, St⟩, et₁, et₂, verdict⟩
    · have nz : Setup.FixCode m₁ a ≠ 0 := by unfold Setup.FixCode; split <;> decide
      have fit : Setup.FixCode m₁ a < 2 ^ 64 := by unfold Setup.FixCode; split <;> decide
      obtain ⟨_, x₁, _, x₂, r₁, r₂, et₁, et₂, Se⟩ :=
        err_exit_same h₁ h₂ E nz fit (no pass).1 (no pass).2
      exact ⟨_, x₁, _, x₂, _, 0, pre.append ⟨2, r₁, r₂, Se⟩, et₁, et₂,
        Or.inr ⟨nz, h₁.measure_badLength var pass⟩⟩

private theorem movExitObserve {e : Env} {m : Bytes} {a : Args} {u g : Cpu} {tr : List (Val × Instr)}
    (P : SPiece e m a u g tr 1)
    (rip : u.rip = pcOf dsr e.link 0x2bc) (live : u.ms = none) (text : TextLoaded e.link u.mem) :
    FillObs e u tr [] := by
  obtain rfl := piece_trace_eq P (one_run dsr (by simp [routines]) e.link 0x2bc movE l_err1 u rip live text) rfl
  exact FillObs.one (by simp [movE, accessOf_movImmD]) (by rfl)

set_option maxHeartbeats 2500000 in
private theorem bothToExit {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (M : DecodeMeasureTrace) (D : DecodeWriteTrace)
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    ∃ t₁ g₁ t₂ g₂, PairPiece e₁ e₂ m₁ m₂ a e₁.cpu e₂.cpu g₁ g₂ t₁ t₂ ∧ Exit e₁ 0x2c1 g₁ ∧ Exit e₂ 0x2c1 g₂ := by
  obtain ⟨_, u₁, _, u₂, p₁, p₂, mid₁, mid₂, obs⟩ := head_same h₁ h₂ E A hcode
  have head : PairPiece e₁ e₂ m₁ m₂ a _ _ _ _ _ _ := ⟨17, p₁, p₂, obs⟩
  by_cases small : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · rw [if_pos small] at mid₁ mid₂
    obtain ⟨_, g₁, q₁, x₁, _, _⟩ := h₁.smallExit mid₁
    obtain ⟨_, g₂, q₂, x₂, _, _⟩ := h₂.smallExit mid₂
    have o₁ := movExitObserve q₁ mid₁.rip mid₁.live (by rw [mid₁.mem]; exact h₁.keep0_text h₁.keep0_M1)
    have o₂ := movExitObserve q₂ mid₂.rip mid₂.live (by rw [mid₂.mem]; exact h₂.keep0_text h₂.keep0_M1)
    exact ⟨_, g₁, _, g₂, head.append ⟨1, q₁, q₂, FillObs.same E o₁ o₂ rfl⟩, x₁, x₂⟩
  · rw [if_neg small] at mid₁ mid₂
    have big₁ : Big m₁ a := small
    have big₂ := (A.big h₁.desc_valid).mpr big₁
    obtain ⟨_, v₁, _, v₂, q₁, q₂, c₁, c₂, Sx⟩ := ctx_same dcode h₁ h₂ E mid₁ mid₂ big₁ big₂
    have pre := head.append (q := ⟨16, q₁, q₂, Sx⟩)
    obtain ⟨_, _, _, _, q₁, q₂, top₁, top₂, Sy⟩ :=
      zero_same h₁ h₂ E hcode.member l_zero15_r c₁ c₂ big₁ big₂
    have pre := pre.append (q := ⟨1, q₁, q₂, Sy⟩)
    obtain ⟨_, w₁, _, w₂, status, size, path, x₁, x₂, verdict⟩ :=
      measurePair M h₁ h₂ E A hp big₁ big₂ top₁ top₂
    have pre := pre.append path
    rcases verdict with ⟨rfl, size64, st₁, ok₁⟩ | ⟨nz, _⟩
    · obtain ⟨_, p₁, _, p₂, capPath, halt | ⟨s0, start, room₁, room₂, hu₁, hu₂⟩⟩ :=
        capacitySame h₁ h₂ E A big₁ big₂ (x₁.good rfl) (x₂.good rfl) size64
      · have pre := pre.append capPath
        obtain ⟨_, g₁, q₁, x₁, _⟩ := h₁.err1 halt.1
        obtain ⟨_, g₂, q₂, x₂, _⟩ := h₂.err1 halt.2
        have o₁ := movExitObserve q₁ halt.1.rip halt.1.live (h₁.mm_text halt.1.mm)
        have o₂ := movExitObserve q₂ halt.2.rip halt.2.live (h₂.mm_text halt.2.mm)
        exact ⟨_, g₁, _, g₂, pre.append ⟨1, q₁, q₂, FillObs.same E o₁ o₂ rfl⟩, x₁, x₂⟩
      · have pre := pre.append capPath
        obtain ⟨st₂, ok₂⟩ := (A.outcome h₁.entry).2 st₁ size ok₁
        obtain ⟨_, g₁, _, g₂, write, y₁, y₂⟩ :=
          writePassSame D h₁ h₂ E A hp big₁ big₂ ok₁ ok₂ room₁ room₂ start hu₁ hu₂
        exact ⟨_, g₁, _, g₂, pre.append write, y₁, y₂⟩
    · exact ⟨_, w₁, _, w₂, pre, x₁.bad nz, x₂.bad nz⟩

/-- The deserializer's exact native observations from the decoder's public traces in both modes. -/
theorem publicTrace_of_decoders (M : DecodeMeasureTrace) (D : DecodeWriteTrace) :
    spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same ag ex₁ ex₂
  have E := SameEnv.of_public same
  have h₁ := setup_of ent₁ adm₁
  have h₂ := setup_of ent₂ adm₂
  have hp : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p rd => ag p rd id
  have A := inputs_agree ent₁ hp
  obtain ⟨t₁, g₁, t₂, g₂, ⟨n, p₁, p₂, S⟩, et₁, et₂⟩ := bothToExit M D h₁ h₂ E A hp
  obtain ⟨y₁, F₁, y₂, F₂, R₁, C₁, R₂, C₂, Sy, L⟩ := tail_same h₁ h₂ E et₁ et₂
  have closed₁ : closes 0 (t₁ ++ y₁) = true := by rw [p₁.closes, C₁]
  have closed₂ : closes 0 (t₂ ++ y₂) = true := by rw [p₂.closes, C₂]
  obtain ⟨_, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨_, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ (p₁.run.append R₁) closed₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ (p₂.run.append R₂) closed₂
  apply sameRun_of_obs (SameObs.run_app p₁.run p₂.run S Sy)
  simp only [List.length_append, p₁.len, p₂.len, L]

end Ssz.X86_64.ssz_deserialize
