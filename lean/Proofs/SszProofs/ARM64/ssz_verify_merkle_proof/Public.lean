import SszProofs.ARM64.ssz_verify_merkle_proof.Equal

/-!
`Ssz.ARM64.ssz_verify_merkle_proof.public_trace`: reads, writes, calls and the
step count of two calls with the same public entry state and the same readable
bytes are equal. The asm-ssz events are a function of the placement, SP, the
argument registers and three readable values (the index and the branch
`offset` and `count`); the events of `crypto_sha256` drop out of the
projection and only their number (6264 per level) counts.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (rootAt gindexAt branchNodes branchCount branchOffset branchSize u64At bytesAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dataBytes_filter {e : Env} {l₁ l₂ : List Event} (h : l₁.filter (own e) = l₂.filter (own e)) (w : Bool) :
    dataBytes e w l₁ = dataBytes e w l₂ := by
  unfold dataBytes; rw [h]

theorem calls_filter {e : Env} {l₁ l₂ : List Event} (h : l₁.filter (own e) = l₂.filter (own e)) :
    calls e l₁ = calls e l₂ := by
  unfold calls; rw [h]

theorem own_eq (base sha : BitVec 64) (s : State) :
    ownTrace base sha s = ownTraceOf base sha s.sp (s.readReg64 (x 0)) (s.readReg64 (x 1)) (s.readReg64 (x 2))
      (s.readReg64 (x 3)) (s.readReg64 (x 4)) (gOf s) (offOf s) (cntOf s) := rfl

theorem u64_agree {m₁ m₂ : Crypto.Baseline.Memory} {a : Args} {A : Nat} (fits : A + 8 ≤ 2 ^ 64)
    (inR : ∀ i, i < 8 → readable m₁ a (Ssz.Layout.addr (A + i)))
    (agree : ∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) : u64At m₁ A = u64At m₂ A :=
  u64At_congr fun i hi => agree _ (inR i hi) (fun h => h)

theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁' adm₂' same agree x₁ x₂
  have adm₁ := adm_of adm₁'
  have adm₂ := adm_of adm₂'
  obtain ⟨g₁, evs₁, w₁, filt₁, len₁, -⟩ := run_all (entry_of he₁ adm₁)
  obtain ⟨g₂, evs₂, w₂, filt₂, len₂, -⟩ := run_all (entry_of he₂ adm₂)
  obtain ⟨-, rfl⟩ := exec_unique x₁ w₁
  obtain ⟨-, rfl⟩ := exec_unique x₂ w₂
  obtain ⟨hb, hs, hk, hpc, hsp, _⟩ := same
  obtain ⟨-, -, ⟨_, gF⟩, ⟨_, offLo, _, offFit, bF⟩, -⟩ := he₁
  unfold Ssz.Layout.Fits at gF bF
  simp only [Ssz.Layout.branchOffset, Ssz.Layout.branchCount, Ssz.Layout.branchSize] at offLo offFit bF
  have inG : ∀ i, i < 8 → readable m₁ a (Ssz.Layout.addr (a.gindex + i)) := fun i hi =>
    Or.inr (Or.inl (by unfold Ssz.Layout.Within Ssz.Layout.addr; rw [toNat_ofNat_lt (by omega)]; omega))
  have inH : ∀ c i, c + 8 ≤ 24 → i < 8 → readable m₁ a (Ssz.Layout.addr (a.branch + c + i)) := fun c i hc hi =>
    Or.inr (Or.inr (Or.inr (Or.inl (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [toNat_ofNat_lt (by omega)]; omega))))
  have gEq : gOf e₁.state = gOf e₂.state := by
    rw [g_eq adm₁, g_eq adm₂]; unfold gindexAt; rw [u64_agree gF inG agree]
  have offEq : offOf e₁.state = offOf e₂.state := by
    rw [off_eq adm₁, off_eq adm₂]; unfold branchOffset
    rw [u64_agree (by omega) (fun i hi => inH 8 i (by omega) hi) agree]
  have cntEq : cntOf e₁.state = cntOf e₂.state := by
    rw [cnt_eq adm₁, cnt_eq adm₂]; unfold branchCount
    rw [u64_agree (by omega) (fun i hi => inH 16 i (by omega) hi) agree]
  have ownEq : ownTrace e₁.base e₁.sha e₁.state = ownTrace e₂.base e₂.sha e₂.state := by
    rw [own_eq, own_eq, reg0 adm₁, reg0 adm₂, reg1 adm₁, reg1 adm₂, reg2 adm₁, reg2 adm₂, reg3 adm₁, reg3 adm₂,
      reg4 adm₁, reg4 adm₂, gEq, offEq, cntEq, hb, hs, hsp]
  have callsEq : callsOf e₁.state = callsOf e₂.state := by unfold callsOf; rw [gEq, cntEq]
  have sm : SamePublic e₁ e₂ := ⟨hb, hs, hk, hpc, hsp, by assumption⟩
  have f₁ : evs₁.filter (own e₁) = (ownTrace e₁.base e₁.sha e₁.state).filter (own e₁) := filt₁
  have f₂ : evs₂.filter (own e₂) = (ownTrace e₂.base e₂.sha e₂.state).filter (own e₂) := filt₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · erw [project_reads, project_reads, dataBytes_filter f₁, dataBytes_filter f₂, dataBytes_congr sm, ownEq]
  · erw [project_writes, project_writes, dataBytes_filter f₁, dataBytes_filter f₂, dataBytes_congr sm, ownEq]
  · erw [project_calls, project_calls, calls_filter f₁, calls_filter f₂, calls_congr sm, ownEq]
  · erw [project_steps, project_steps, len₁, len₂, ownEq, callsEq]

end Ssz.ARM64.ssz_verify_merkle_proof
