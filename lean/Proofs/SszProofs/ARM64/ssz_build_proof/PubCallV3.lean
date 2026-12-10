import SszProofs.ARM64.ssz_build_proof.PubCallV2
import SszProofs.ARM64.MerkleRecPubHash
import SszProofs.ARM64.MerkleRecPubCall

/-!
`ssz_build_proof` public trace: `callV_agree_b` and `Pr.callV`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two `ssz_value_level` call memories agree on `PN`. -/
theorem callV_agree_b (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {P : Nat} {t₁ t₂ u₁ u₂ : State}
    (h₁ : At30 e₁ m₁ a P t₁) (h₂ : At30 e₂ m₂ a P t₂) (mu₁ : u₁.mem = memV t₁.mem e₁.state)
    (mu₂ : u₂.mem = memV t₂.mem e₂.state) :
    ∀ p, ssz_value_level.T.PN (fun q => u₁.mem.read8 q) (BuildProofCall.vlArgs m₁ a (slotN e₁.state)) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have V := pr.vals
  have hmc₁ : (fun q => u₁.mem.read8 q) = (fun q => (memV t₁.mem e₁.state).read8 q) := by
    funext q; rw [mu₁]
  obtain ⟨hs₁, -⟩ := setup_v pr.he₁ pr.A₁ big₁ h₁
  have F₁ := BuildProofCall.facts pr.he₁ hs₁
  have hrd : ∀ p, readable m₁ a p → (memV t₁.mem e₁.state).read8 p = (memV t₂.mem e₂.state).read8 p := fun p hp => by
    rw [memV_readable pr.he₁ pr.A₁ big₁ h₁ hp, memV_readable pr.he₂ pr.A₂ big₂ h₂ (readable_two pr.he₁ pr.he₂ pr.ag hp)]
    exact pr.ag p hp
  have hkp : ∀ p, SetKeepN m₁ a (e₁.base.toNat + 9648) p →
      (memV t₁.mem e₁.state).read8 p = (memV t₂.mem e₂.state).read8 p := fun p hp => by
    have h2 : SetKeepN m₂ a (e₂.base.toNat + 9648) p := by
      rw [← pr.base]; exact SetKeepN.of_two pr.he₁ pr.he₂ pr.ag hp
    rw [memV_keep pr.he₁ pr.A₁ big₁ t₁.mem hp.keep, memV_keep pr.he₂ pr.A₂ big₂ t₂.mem h2.keep]
    exact tmem_sameN pr big₁ big₂ h₁ h₂ hp
  intro p hp
  rw [mu₁, mu₂]
  rw [hmc₁] at hp
  rcases hp with (hd | hc) | hsl | hsp
  · have hd' : descriptorBytes (fun q => (memV t₁.mem e₁.state).read8 q) a.type p := hd
    rw [F₁.descBytes] at hd'
    exact hrd p (Or.inl hd')
  · have hc' : Ssz.Layout.Within (a.scratch + 96) 48 p := hc
    exact hkp p (Or.inr (Or.inr (Or.inl hc')))
  · have hsl' : Ssz.Layout.Within (slotN e₁.state) 24 p := hsl
    obtain ⟨i, hi, rfl⟩ := within_addr' hsl'
    have w1 := slotWord_b pr.A₁ t₁.mem (i / 8) (by omega)
    have w2 := slotWord_b pr.A₂ t₂.mem (i / 8) (by omega)
    have s2 : slotN e₂.state = slotN e₁.state := by unfold slotN; rw [V.S0]
    rw [s2] at w2
    have hf : formV e₂.state = formV e₁.state := by unfold formV; rw [V.szz]
    have hu : u64At (fun q => (memV t₂.mem e₂.state).read8 q) (slotN e₁.state + 8 * (i / 8)) =
        u64At (fun q => (memV t₁.mem e₁.state).read8 q) (slotN e₁.state + 8 * (i / 8)) := by
      rw [w1, w2, V.rV, hf]
    have e1 : slotN e₁.state + i = slotN e₁.state + 8 * (i / 8) + i % 8 := by omega
    rw [e1]
    exact byte_of_u64 hu.symm (by omega)
  · rw [vl_span pr.he₁ hs₁ (slot_v pr.he₁ pr.A₁ t₁.mem)] at hsp
    exact hrd p (Or.inr (Or.inl hsp))

/-- The call of `ssz_value_level` of both runs. -/
theorem Pr.callV (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {P : Nat} {t₁ t₂ u₁ u₂ : State}
    (h₁ : At30 e₁ m₁ a P t₁) (h₂ : At30 e₂ m₂ a P t₂)
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) u₁)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) u₂)
    (vi₁ : VIn e₁.base e₁.state t₁ u₁) (vi₂ : VIn e₂.base e₂.state t₂ u₂) :
    ∃ f₁ f₂ evs₁ evs₂, Two e₁ e₂ u₁ f₁ u₂ f₂ ∧ VOut e₁ m₁ a u₁ f₁ evs₁ ∧ VOut e₂ m₂ a u₂ f₂ evs₂ := by
  have V := pr.vals
  obtain ⟨f₁, evs₁, sg₁, vo₁, ent₁, adm₁, w₁⟩ := call_v_x (ret := ret e₁) pr.he₁ pr.A₁ big₁ h₁ c₁ vi₁
  obtain ⟨f₂, evs₂, sg₂, vo₂, ent₂, adm₂, w₂⟩ := call_v_x (ret := ret e₂) pr.he₂ pr.A₂ big₂ h₂ c₂ vi₂
  have ne₁ : u₁.pc + 0xfffffffffffff264#64 ≠ e₁.sha := by
    have h : u₁.pc + 0xfffffffffffff264#64 = e₁.base + BitVec.ofNat 64 128 := by rw [vi₁.pc]; bv_omega
    rw [h]; exact local_ne_sha (by decide) pr.A₁.placed
  have hbl : mkEvent e₁.sha (.bl 0xfffffffffffff264#64) u₁ = mkEvent e₂.sha (.bl 0xfffffffffffff264#64) u₂ := by
    rw [← pr.sha]
    exact mkEvent_bl_congr (by rw [vi₁.pc, vi₂.pc, pr.base]) (by rw [vi₁.sp, vi₂.sp, V.S0]) ne₁
  have hD := descSame_two pr.he₁ pr.ag
  have hvl : BuildProofCall.vlArgs m₂ a (slotN e₂.state) = BuildProofCall.vlArgs m₁ a (slotN e₁.state) := by
    unfold BuildProofCall.vlArgs
    rw [show slotN e₂.state = slotN e₁.state by unfold slotN; rw [V.S0], hD.root, nodeAddr_same hD]
  rw [hvl] at ent₂ adm₂
  obtain ⟨gf₁, Wr₁, -⟩ := ssz_value_level.run_of ent₁ (ssz_value_level.adm_of adm₁)
  obtain ⟨gf₂, Wr₂, -⟩ := ssz_value_level.run_of ent₂ (ssz_value_level.adm_of adm₂)
  obtain ⟨-, rfl⟩ := w₁.unique Wr₁.1
  obtain ⟨-, rfl⟩ := w₂.unique Wr₂.1
  have hr4 : ∀ k, k < 4 → u₁.readReg64 (x k) = u₂.readReg64 (x k) := by
    intro k hk
    interval_cases k
    · show u₁.readReg64 (.gpr 0#5) = u₂.readReg64 (.gpr 0#5)
      rw [vi₁.x0, vi₂.x0]; unfold cA; rw [V.rS]
    · show u₁.readReg64 (.gpr 1#5) = u₂.readReg64 (.gpr 1#5)
      rw [vi₁.x1, vi₂.x1, V.nodeA]
    · show u₁.readReg64 (.gpr 2#5) = u₂.readReg64 (.gpr 2#5)
      rw [vi₁.x2, vi₂.x2, V.S0]
    · show u₁.readReg64 (.gpr 3#5) = u₂.readReg64 (.gpr 3#5)
      rw [vi₁.x3, vi₂.x3, V.rS]
  refine ⟨f₁, f₂, _, _, ⟨_, _, sg₁, sg₂, SameEv.cons2 hbl (SameEv.of_eq ?_)⟩, vo₁, vo₂⟩
  exact ssz_value_level.T.trOf_sameN ent₁ (ssz_value_level.adm_of adm₁) (ssz_value_level.adm_of adm₂)
    pr.base (by rw [callee_sp, callee_sp, vi₁.sp, vi₂.sp, V.S0]) (fun k hk => callee_args_same hr4 k hk)
    (callV_agree_b pr big₁ big₂ h₁ h₂ vi₁.mem vi₂.mem)

end

end Ssz.ARM64.ssz_build_proof
