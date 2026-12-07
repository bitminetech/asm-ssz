import SszProofs.ARM64.ssz_get_generalized_index.Footprint

/-!
`Ssz.ARM64.ssz_get_generalized_index.public_trace`: reads, writes, calls and
step count of two calls with the same public entry state and readable bytes are
equal. The events are `traceOf`, a function of the placement, SP, the arguments
and the readable bytes only.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

section

variable {m₁ m₂ : Crypto.Baseline.Memory} {a : Args}

theorem u64_agree (he : entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) {x : Nat}
    (h : Rd m₁ a.type a.path x) : u64At m₁ x = u64At m₂ x := by
  apply u64At_congr
  intro i hi
  have := agree _ (rd_readable he h i hi)
  rwa [bv_add] at this

theorem rd_agree (he : entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) (x : Nat) :
    Rd m₁ a.type a.path x ↔ Rd m₂ a.type a.path x := by
  have hs := u64_agree he agree (hdr_rd he 0 (by decide))
  have ho := u64_agree he agree (path_rd he 8 (by decide))
  have hc := u64_agree he agree (path_rd he 16 (by decide))
  simp only [Nat.add_zero] at hs
  unfold Rd pathOffset pathCount
  simp only [descriptorAt]
  rw [hs, ho, hc]

theorem rdR_agree (he : entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : rdR m₁ a = rdR m₂ a := by
  funext x
  unfold rdR
  by_cases h : Rd m₁ a.type a.path x.toNat
  · rw [if_pos h, if_pos ((rd_agree he agree _).mp h), u64_agree he agree h]
  · rw [if_neg h, if_neg (fun h' => h ((rd_agree he agree _).mpr h'))]

end

theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁' adm₂' same agree x₁ x₂
  have adm₁ := adm_of adm₁'
  have adm₂ := adm_of adm₂'
  obtain ⟨t₁, w₁, -⟩ := call he₁ adm₁
  obtain ⟨t₂, w₂, -⟩ := call he₂ adm₂
  obtain ⟨rfl, rfl⟩ := exec_unique x₁ w₁
  obtain ⟨rfl, rfl⟩ := exec_unique x₂ w₂
  have ag : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p h => agree p h (fun hs => hs)
  have hrd := rdR_agree he₁ ag
  have hcnt : pathCount m₁ a.path = pathCount m₂ a.path := u64_agree he₁ ag (path_rd he₁ 16 (by decide))
  obtain ⟨hb, hs, hk, hpc, hsp, hr⟩ := same
  let tr₁ := traceOf (ctxOf e₁) a (rdR m₁ a) (pathCount m₁ a.path)
  let tr₂ := traceOf (ctxOf e₂) a (rdR m₂ a) (pathCount m₂ a.path)
  have tr : tr₁ = tr₂ := by
    dsimp only [tr₁, tr₂]
    rw [hrd, hcnt]
    exact trace_congr hb hsp a _ _
  have same' : SamePublic e₁ e₂ := ⟨hb, hs, hk, hpc, hsp, hr⟩
  have rd := (dataBytes_congr same' false tr₁).trans (congrArg (dataBytes e₂ false) tr)
  have wr := (dataBytes_congr same' true tr₁).trans (congrArg (dataBytes e₂ true) tr)
  have cs := (calls_congr same' tr₁).trans (congrArg (calls e₂) tr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (project_reads e₁ f₁ tr₁).trans (rd.trans (project_reads e₂ f₂ tr₂).symm)
  · exact (project_writes e₁ f₁ tr₁).trans (wr.trans (project_writes e₂ f₂ tr₂).symm)
  · exact (project_calls e₁ f₁ tr₁).trans (cs.trans (project_calls e₂ f₂ tr₂).symm)
  · exact (project_steps e₁ f₁ tr₁).trans ((congrArg List.length tr).trans (project_steps e₂ f₂ tr₂).symm)

end Ssz.ARM64.ssz_get_generalized_index
