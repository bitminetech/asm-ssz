import SszProofs.ARM64.ssz_build_proof.PubAgreeV

/-!
`ssz_build_proof` public trace: the call of `ssz_value_level` of both runs (`Pr.callV`):
the call memories agree on `PN` (`callV_agree_b`), so the callee events are equal by its
narrow public trace (`trOf_sameN`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem callee_args_same {e₁ e₂ : Env} {off : BitVec 64} {t₁ t₂ : State} {b₁ b₂ : Nat}
    (h : ∀ k, k < 4 → t₁.readReg64 (x k) = t₂.readReg64 (x k)) (k : Nat) (hk : k < 4) :
    (calleeEnv e₁.base e₁.sha (.bl off) t₁ b₁).state.readReg64 (x k) =
      (calleeEnv e₂.base e₂.sha (.bl off) t₂ b₂).state.readReg64 (x k) := by
  interval_cases k
  · exact (callee_reg _ _ _ t₁ _ 0#5 (by decide)).trans ((h 0 (by decide)).trans (callee_reg _ _ _ t₂ _ 0#5 (by decide)).symm)
  · exact (callee_reg _ _ _ t₁ _ 1#5 (by decide)).trans ((h 1 (by decide)).trans (callee_reg _ _ _ t₂ _ 1#5 (by decide)).symm)
  · exact (callee_reg _ _ _ t₁ _ 2#5 (by decide)).trans ((h 2 (by decide)).trans (callee_reg _ _ _ t₂ _ 2#5 (by decide)).symm)
  · exact (callee_reg _ _ _ t₁ _ 3#5 (by decide)).trans ((h 3 (by decide)).trans (callee_reg _ _ _ t₂ _ 3#5 (by decide)).symm)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A `SetKeep` byte is the same after the slot words are stored. -/
theorem memV_keep (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (M : Arm64.Memory) {p : BitVec 64} (hp : SetKeep m a (e.base.toNat + 8400) p) :
    (memV M e.state).read8 p = M.read8 p := by
  have ns := setKeep_ns he A big hp
  have out : ∀ c, 96 ≤ c → c + 8 ≤ 192 → ¬Within (S0 e.state + BitVec.ofNat 64 c) 8 p :=
    fun c h1 h2 hw => ns (frame_within A h2 hw)
  unfold memV
  rw [read8_write64_out _ _ _ _ (out 112 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (out 104 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (out 96 (by omega) (by omega))]

theorem slotWord_b (A : Adm e m a) (M : Arm64.Memory) (j : Nat) (hj : j < 3) :
    u64At (fun p => (memV M e.state).read8 p) (slotN e.state + 8 * j) =
      if j = 2 then (formV e.state).toNat else (rV e.state).toNat := by
  have r := room A
  have e0 : BitVec.ofNat 64 (slotN e.state) = S0 e.state + BitVec.ofNat 64 96 := by
    unfold slotN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  have e8 : BitVec.ofNat 64 (slotN e.state + 8) = S0 e.state + BitVec.ofNat 64 104 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  have e16 : BitVec.ofNat 64 (slotN e.state + 16) = S0 e.state + BitVec.ofNat 64 112 := by
    rw [← ofNat_add64, e0, BitVec.add_assoc] <;> rfl
  interval_cases j
  · rw [if_neg (by omega), Nat.mul_zero, Nat.add_zero,
      u64At_read64 _ (memV M e.state) (fun _ => rfl), e0, rdV96]
  · rw [if_neg (by omega), Nat.mul_one, u64At_read64 _ (memV M e.state) (fun _ => rfl), e8, rdV104]
  · rw [if_pos rfl, show 8 * 2 = 16 from rfl, u64At_read64 _ (memV M e.state) (fun _ => rfl), e16, rdV112]

/-- A readable byte of the caller at the call memory. -/
theorem memV_readable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P : Nat} {t : State} (h : At30 e m a P t) {p : BitVec 64} (hp : readable m a p) :
    (memV t.mem e.state).read8 p = m p := by
  rw [memV_keep he A big t.mem (Or.inl hp)]
  exact (h.keep p (Or.inl hp)).trans (mC_readable he A big hp)

/-- The span of the top slot at the call memory is the value's bytes. -/
theorem vl_span (he : entry m a) {M : Arm64.Memory} (hs : BuildProofCall.Setup m (fun p => M.read8 p) a)
    (hslot : slotAt (fun p => M.read8 p) (slotN e.state) = Ssz.Reference.topSlotRef m a.type a.value) :
    Ssz.Contract.L0.slotSpan (Ssz.Contract.ValueLevel.D (fun p => M.read8 p) (BuildProofCall.vlArgs m a (slotN e.state)))
      (fun p => M.read8 p) (Ssz.Contract.ValueLevel.nodeIndex (fun p => M.read8 p) (BuildProofCall.vlArgs m a (slotN e.state)))
      (Ssz.Contract.ValueLevel.slotRef (fun p => M.read8 p) (BuildProofCall.vlArgs m a (slotN e.state))) =
      valueBytes m a.type a.value := by
  have F := BuildProofCall.facts he hs
  have hA := BuildProofCall.slotAgree he hs (BuildProofCall.top_valid he) (BuildProofCall.top_sub he)
  have hroot := F.valid.2.2.2.2.2.2.2.1
  have hni : Ssz.Contract.ValueLevel.nodeIndex (fun p => M.read8 p) (BuildProofCall.vlArgs m a (slotN e.state)) =
      (descriptorAt m a.type).root := by
    show (descriptorAt (fun p => M.read8 p) a.type).nodeIndex ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root) = _
    rw [nodeIndex_same F.same, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.ValueLevel.slotRef (fun p => M.read8 p) (BuildProofCall.vlArgs m a (slotN e.state)) =
      Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value := hslot
  have hD : Ssz.Contract.ValueLevel.D (fun p => M.read8 p) (BuildProofCall.vlArgs m a (slotN e.state)) =
      descriptorAt (fun p => M.read8 p) a.type := rfl
  have hspan : Ssz.Contract.L0.slotSpan (descriptorAt (fun p => M.read8 p) a.type) (fun p => M.read8 p) (descriptorAt m a.type).root
      (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value) = valueBytes m a.type a.value := by
    rw [hA.slotSame.span]; exact Ssz.Proofs.Reference.Frame.topSpan_eq m a.type a.value hroot
  rw [hni, hsr, hD]
  exact hspan

end

end Ssz.ARM64.ssz_build_proof
