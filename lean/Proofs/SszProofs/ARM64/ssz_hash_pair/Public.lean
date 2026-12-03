import SszProofs.ARM64.ssz_hash_pair.Call

/-!
`Ssz.ARM64.ssz_hash_pair.public_trace`: reads, writes, calls and step count of
two calls with the same public entry state and readable bytes are equal.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.HashPair
open Ssz.Layout (rootAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁' adm₂' same agree x₁ x₂
  have adm₁ := adm_of adm₁'
  have adm₂ := adm_of adm₂'
  obtain ⟨t₁, s₁, w₁, len₁, in₁, -⟩ := call he₁ adm₁
  obtain ⟨t₂, s₂, w₂, len₂, in₂, -⟩ := call he₂ adm₂
  obtain ⟨-, rfl⟩ := exec_unique x₁ w₁
  obtain ⟨-, rfl⟩ := exec_unique x₂ w₂
  obtain ⟨hb, hs, hk, hpc, hsp, _⟩ := same
  have ctxF := he₁.2.1
  unfold Ssz.Layout.Fits at ctxF
  have buf : bufOf m₁ a = bufOf m₂ a := by
    have hu : Ssz.Layout.u64At m₁ (a.ctx + 32) = Ssz.Layout.u64At m₂ (a.ctx + 32) := by
      apply u64At_congr
      intro i hi
      apply agree
      · left
        unfold Ssz.Layout.Within Ssz.Layout.addr
        rw [toNat_ofNat_lt (by omega)]
        omega
      · intro h; exact h
    unfold bufOf sha Ssz.Layout.ctxSha
    rw [hu]
  have own₁ : ownTrace e₁ m₁ a = ownTrace e₂ m₂ a := by
    simp only [ownTrace, hb, hs, hsp, buf]
  have n₁ := filter_sha (e := e₂) (fun ev h => by rw [← hs]; exact in₁ ev h)
  have n₂ := filter_sha in₂
  have r₁ : bodyTrace e₁.base e₁.sha e₁.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.left)
      (BitVec.ofNat 64 a.right) (BitVec.ofNat 64 a.out) (bufOf m₁ a) ++ tailTrace e₁.base e₁.state.sp =
      ownTrace e₁ m₁ a := rfl
  have r₂ : bodyTrace e₂.base e₂.sha e₂.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.left)
      (BitVec.ofNat 64 a.right) (BitVec.ofNat 64 a.out) (bufOf m₂ a) ++ tailTrace e₂.base e₂.state.sp =
      ownTrace e₂ m₂ a := rfl
  have same : SamePublic e₁ e₂ := ⟨hb, hs, hk, hpc, hsp, by assumption⟩
  have L : ∀ A S B : List Event, (A ++ S ++ B).length = (A ++ B).length + S.length := by
    intro A S B; simp only [List.length_append]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [project_reads, project_reads, dataBytes_congr same, dataBytes_call n₁, dataBytes_call n₂, r₁, r₂, own₁]
  · rw [project_writes, project_writes, dataBytes_congr same, dataBytes_call n₁, dataBytes_call n₂, r₁, r₂, own₁]
  · rw [project_calls, project_calls, calls_congr same, calls_call n₁, calls_call n₂, r₁, r₂, own₁]
  · rw [project_steps, project_steps, L, L, r₁, r₂, ownTrace_length, ownTrace_length, len₁, len₂]

end Ssz.ARM64.ssz_hash_pair
