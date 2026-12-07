import SszProofs.X86_64.ssz_deserialize_size.PubCall
import SszProofs.X86_64.ssz_deserialize_size.PubChk
import SszProofs.X86_64.ssz_deserialize_size.PubPre
import SszProofs.X86_64.ssz_deserialize_size.PubSmall
import SszProofs.X86_64.ssz_deserialize_size.PubTail

/-! The x86-64 caller's public trace, conditional on the bounded measurement decoder trace. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DeserializeSize Ssz.Contract.L2 MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot_fixed deSlot_var)
open Ssz.X86_64.ssz_hash_tree_root (movE)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

private def PairPiece (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (s₁ s₂ t₁ t₂ : Cpu)
    (tr₁ tr₂ : List (Val × Instr)) : Prop :=
  ∃ n, SPiece e₁ m₁ a s₁ t₁ tr₁ n ∧ SPiece e₂ m₂ a s₂ t₂ tr₂ n ∧
    SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd))

private theorem PairPiece.append {s₁ s₂ t₁ t₂ u₁ u₂ : Cpu} {x₁ x₂ y₁ y₂ : List (Val × Instr)}
    (p : PairPiece e₁ e₂ m₁ m₂ a s₁ s₂ t₁ t₂ x₁ x₂) (q : PairPiece e₁ e₂ m₁ m₂ a t₁ t₂ u₁ u₂ y₁ y₂) :
    PairPiece e₁ e₂ m₁ m₂ a s₁ s₂ u₁ u₂ (x₁ ++ y₁) (x₂ ++ y₂) := by
  obtain ⟨n, p₁, p₂, S⟩ := p
  obtain ⟨k, q₁, q₂, T⟩ := q
  exact ⟨n + k, p₁.append q₁, p₂.append q₂, SameObs.run_app p₁.run p₂.run S T⟩

private theorem PairPiece.of_same {s₁ s₂ t₁ t₂ : Cpu} {tr₁ tr₂ : List (Val × Instr)} {n₁ n₂ : Nat}
    (p₁ : SPiece e₁ m₁ a s₁ t₁ tr₁ n₁) (p₂ : SPiece e₂ m₂ a s₂ t₂ tr₂ n₂)
    (S : SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd)))
    (L : tr₁.length = tr₂.length) : PairPiece e₁ e₂ m₁ m₂ a s₁ s₂ t₁ t₂ tr₁ tr₂ := by
  rw [p₁.len, p₂.len] at L
  exact ⟨n₁, p₁, L.symm ▸ p₂, S⟩

set_option maxHeartbeats 8000000 in
private theorem both_to_exit {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat}
    (hE : DecodeFrame SB) (hD : DecodeMeasureTrace)
    (hSB : ∀ m a, ssz_decode_value.rank m a ≤ 22 → SB m a ≤ 2 ^ (72 * 23))
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    ∃ t₁ g₁ t₂ g₂ st sz, PairPiece e₁ e₂ m₁ m₂ a e₁.cpu e₂.cpu g₁ g₂ t₁ t₂ ∧
      DExit e₁ m₁ a g₁ st sz ∧ DExit e₂ m₂ a g₂ st sz := by
  obtain ⟨t₁, u₁, t₂, u₂, p₁, p₂, mid₁, mid₂, obs⟩ := head_same h₁ h₂ E A hcode
  have head : PairPiece e₁ e₂ m₁ m₂ a e₁.cpu e₂.cpu u₁ u₂ t₁ t₂ := ⟨17, p₁, p₂, obs⟩
  by_cases small : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · rw [if_pos small] at mid₁ mid₂
    obtain ⟨x₁, g₁, q₁, z₁, i₁⟩ := h₁.small_exit_instrs mid₁
    obtain ⟨x₂, g₂, q₂, z₂, i₂⟩ := h₂.small_exit_instrs mid₂
    have S := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂
      (fun i hi => by simp only [List.mem_singleton] at hi; subst i; rfl)
      (by simp [observe, accessList, movE, accessOf_movImmD])
    exact ⟨_, _, _, _, _, _, head.append ⟨1, q₁, q₂, S⟩, z₁, z₂⟩
  rw [if_neg small] at mid₁ mid₂
  have big₁ : Big m₁ a := small
  have big₂ := (A.big h₁.desc_valid).mpr big₁
  obtain ⟨x₁, v₁, x₂, v₂, q₁, q₂, at₁, at₂, Sx⟩ := ctx_same dcode h₁ h₂ E mid₁ mid₂ big₁ big₂
  have pre := head.append (q := ⟨16, q₁, q₂, Sx⟩)
  obtain ⟨y₁, z₁, y₂, z₂, q₁, q₂, top₁, top₂, Sy⟩ :=
    zero_same h₁ h₂ E hcode.member l_zero15_s at₁ at₂ big₁ big₂
  have pre := pre.append (q := ⟨1, q₁, q₂, Sy⟩)
  obtain ⟨zTr₁, w₁, zTr₂, w₂, q₁, q₂, fTop, vTop, Sz⟩ :=
    top_same h₁ h₂ E A topSite top₁ top₂ big₁ big₂
  have pre := pre.append (q := ⟨13, q₁, q₂, Sz⟩)
  have sameNode := A.rootNode h₁.desc_valid
  by_cases var : (rootNode m₁ a.type).sszSize = 0
  · obtain ⟨tv₁, s₁, tv₂, s₂, p₁, p₂, c₁, c₂, Sv⟩ :=
      var_pre_same preSite h₁ h₂ E A big₁ big₂ var (vTop var).1 (vTop var).2
    have pre := pre.append (q := ⟨5, p₁, p₂, Sv⟩)
    have form₁ : 2 = (Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot (descriptorAt m₁ a.type) 0).form := by
      rw [(deSlot_var _ 0 0 (by rw [h₁.nodeRec_root]; exact var)).1]
      rfl
    have form₂ : 2 = (Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot (descriptorAt m₂ a.type) 0).form := by
      rw [(deSlot_var _ 0 0 (by rw [h₂.nodeRec_root, sameNode]; exact var)).1]
      rfl
    obtain ⟨tc₁, g₁, n₁, _, q₁, u₁, Mc₁⟩ := h₁.call_run_observed decSiteV big₁ s₁ c₁ form₁ hE hSB
    obtain ⟨tc₂, g₂, n₂, _, q₂, u₂, Mc₂⟩ := h₂.call_run_observed decSiteV big₂ s₂ c₂ form₂ hE hSB
    obtain ⟨Sc, L⟩ := measure_pair_trace hD h₁ h₂ E A hp decSiteV big₁ big₂ c₁ c₂ form₁ Mc₁ Mc₂
    have pre := pre.append (PairPiece.of_same q₁ q₂ Sc L)
    obtain ⟨tt₁, x₁, tt₂, x₂, n, st, sz, r₁, r₂, et₁, et₂, St⟩ :=
      var_tail_same h₁ h₂ E A big₁ big₂ c₁ c₂ u₁ u₂
    exact ⟨_, _, _, _, st, sz, pre.append ⟨n, r₁, r₂, St⟩, et₁, et₂⟩
  · obtain ⟨tc₁, g₁, tc₂, g₂, n, q₁, q₂, yes, no, Sc⟩ :=
      chk_same h₁ h₂ E A chkSite (fTop var).1 (fTop var).2
    have pre := pre.append (q := ⟨n, q₁, q₂, Sc⟩)
    by_cases pass : Setup.FixPass m₁ a
    · obtain ⟨tf₁, s₁, tf₂, s₂, p₁, p₂, c₁, c₂, Sf⟩ :=
        fix_pre_same preSite h₁ h₂ E A big₁ big₂ var (yes pass).1 (yes pass).2
      have pre := pre.append (q := ⟨8, p₁, p₂, Sf⟩)
      have form₁ : 0 = (Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot (descriptorAt m₁ a.type) 0).form := by
        rw [(deSlot_fixed _ 0 0 (by rw [h₁.nodeRec_root]; exact var)).1]
        rfl
      have form₂ : 0 = (Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot (descriptorAt m₂ a.type) 0).form := by
        rw [(deSlot_fixed _ 0 0 (by rw [h₂.nodeRec_root, sameNode]; exact var)).1]
        rfl
      obtain ⟨td₁, d₁, n₁, _, q₁, u₁, Md₁⟩ := h₁.call_run_observed decSiteF big₁ s₁ c₁ form₁ hE hSB
      obtain ⟨td₂, d₂, n₂, _, q₂, u₂, Md₂⟩ := h₂.call_run_observed decSiteF big₂ s₂ c₂ form₂ hE hSB
      obtain ⟨Sd, L⟩ := measure_pair_trace hD h₁ h₂ E A hp decSiteF big₁ big₂ c₁ c₂ form₁ Md₁ Md₂
      have pre := pre.append (PairPiece.of_same q₁ q₂ Sd L)
      obtain ⟨tt₁, x₁, tt₂, x₂, n, st, sz, r₁, r₂, et₁, et₂, St⟩ :=
        fix_tail_same h₁ h₂ E A big₁ big₂ c₁ c₂ u₁ u₂
      exact ⟨_, _, _, _, st, sz, pre.append ⟨n, r₁, r₂, St⟩, et₁, et₂⟩
    · have nz : Setup.FixCode m₁ a ≠ 0 := by unfold Setup.FixCode; split <;> decide
      have fit : Setup.FixCode m₁ a < 2 ^ 64 := by unfold Setup.FixCode; split <;> decide
      obtain ⟨te₁, x₁, te₂, x₂, r₁, r₂, et₁, et₂, Se⟩ :=
        err_exit_same h₁ h₂ E nz fit (no pass).1 (no pass).2
      exact ⟨_, _, _, _, _, _, pre.append ⟨2, r₁, r₂, Se⟩, et₁, et₂⟩

end

theorem public_trace_of_measure {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat}
    (hE : DecodeFrame SB) (hD : DecodeMeasureTrace)
    (hSB : ∀ m a, ssz_decode_value.rank m a ≤ 22 → SB m a ≤ 2 ^ (72 * 23)) :
    spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same ag ex₁ ex₂
  have E := SameEnv.of_public same
  have h₁ := setup_of ent₁ adm₁
  have h₂ := setup_of ent₂ adm₂
  have hp : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p rd => ag p rd id
  have A := inputs_agree ent₁ hp
  obtain ⟨t₁, g₁, t₂, g₂, st, sz, ⟨n, p₁, p₂, S⟩, et₁, et₂⟩ := both_to_exit hE hD hSB h₁ h₂ E A hp
  obtain ⟨y₁, F₁, y₂, F₂, R₁, C₁, R₂, C₂, Sy, L⟩ := tail_same h₁ h₂ E et₁ et₂
  have closed₁ : closes 0 (t₁ ++ y₁) = true := by rw [p₁.closes, C₁]
  have closed₂ : closes 0 (t₂ ++ y₂) = true := by rw [p₂.closes, C₂]
  obtain ⟨_, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨_, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ (p₁.run.append R₁) closed₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ (p₂.run.append R₂) closed₂
  apply sameRun_of_obs (SameObs.run_app p₁.run p₂.run S Sy)
  simp only [List.length_append, p₁.len, p₂.len, L]

end Ssz.X86_64.DeSer
