import SszProofs.X86_64.ssz_deserialize_size.Equal
import SszProofs.X86_64.ssz_deserialize_size.PubHead
import SszProofs.X86_64.ssz_deserialize_size.PubLeave

/-! Public trace of the small-scratch refusal, before any call to the decode walk. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DeserializeSize Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_hash_tree_root (movE)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem small_exit_instrs {u : Cpu} (hu : Mid dsz e m a 0x184 u) :
    ∃ tr g, SPiece e m a u g tr 1 ∧ DExit e m a g Status.BUFFER_TOO_SMALL 0 ∧
      tr.map Prod.snd = [movE] := by
  obtain ⟨tr, g, p, ex⟩ := h.small_exit hu
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  obtain rfl := piece_trace_eq p (one_run dsz hcode.member e.link 0x184 movE l_err184 u hu.rip hu.live text) rfl
  exact ⟨_, g, p, ex, rfl⟩

end Setup

theorem public_small {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (small : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    {f₁ f₂ : Cpu} {r₁ r₂ : Ssz.Contract.Run}
    (ex₁ : Exec e₁ f₁ r₁) (ex₂ : Exec e₂ f₂ r₂) : MerkleRec.SameRun r₁ r₂ := by
  obtain ⟨t₁, u₁, t₂, u₂, p₁, p₂, hu₁, hu₂, S⟩ := head_same h₁ h₂ E A hcode
  rw [if_pos small] at hu₁ hu₂
  obtain ⟨x₁, g₁, q₁, hx₁, i₁⟩ := h₁.small_exit_instrs hu₁
  obtain ⟨x₂, g₂, q₂, hx₂, i₂⟩ := h₂.small_exit_instrs hu₂
  have Sx := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂
    (fun i hi => by simp only [List.mem_singleton] at hi; subst i; rfl)
    (by simp [observe, accessList, movE, accessOf_movImmD])
  obtain ⟨y₁, F₁, y₂, F₂, R₁, C₁, R₂, C₂, Sy, L⟩ := tail_same h₁ h₂ E hx₁ hx₂
  have closed₁ : closes 0 (t₁ ++ (x₁ ++ y₁)) = true := by rw [p₁.closes, q₁.closes, C₁]
  have closed₂ : closes 0 (t₂ ++ (x₂ ++ y₂)) = true := by rw [p₂.closes, q₂.closes, C₂]
  obtain ⟨_, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨_, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ (p₁.run.append (q₁.run.append R₁)) closed₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ (p₂.run.append (q₂.run.append R₂)) closed₂
  apply sameRun_of_obs (SameObs.run_app p₁.run p₂.run S (SameObs.run_app q₁.run q₂.run Sx Sy))
  simp only [List.length_append, p₁.len, p₂.len, q₁.len, q₂.len, L]

end Ssz.X86_64.DeSer
