import SszProofs.ARM64.ssz_build_proof.PubCallS
import SszProofs.ARM64.ssz_build_proof.PubSeg31
import SszProofs.ARM64.ssz_hash_tree_root.PubTMain
import SszProofs.ARM64.MerkleRecPubHash
import SszProofs.ARM64.MerkleRecPubCall

/-!
`ssz_build_proof` public trace: the call of `ssz_subtree_root` of both runs.
`sibRoot_two`, `keepN_same`, `callS_agree` (the two call memories agree on `RdSn`) and
`Pr.callSub` (the callee's events are equal by `qpT_all`, the `Level` bytes at exit by `sub_lvEq`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState RangeOut stArgs)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem sibRoot_two {i : Nat} {s : SlotRef} (SA : SlotAgree m₁ m₂ a.type i s) (lo dp : Nat) :
    sibRoot m₂ a i s lo dp = sibRoot m₁ a i s lo dp := by
  unfold sibRoot
  rw [refL_two SA, valueFuel_same SA.same]
  exact subtreeRoot_frame SA ⟨SA.slot, Or.inl rfl⟩ _ (Nat.le_of_succ_le (valueFuel_ge _)) lo dp

theorem keepN_same (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {t₁ t₂ : State}
    (k₁ : AgreeOn (SetKeep m₁ a (e₁.base.toNat + 8400)) (mC e₁) (fun p => t₁.mem.read8 p))
    (k₂ : AgreeOn (SetKeep m₂ a (e₂.base.toNat + 8400)) (mC e₂) (fun p => t₂.mem.read8 p)) {p : BitVec 64}
    (h : SetKeepN m₁ a (e₁.base.toNat + 8400) p) : t₁.mem.read8 p = t₂.mem.read8 p := by
  have h2 : SetKeepN m₂ a (e₂.base.toNat + 8400) p := by
    rw [← pr.base]; exact SetKeepN.of_two pr.he₁ pr.he₂ pr.ag h
  exact (k₁ p h.keep).trans ((mC_sameN pr big₁ big₂ h).trans (k₂ p h2.keep).symm)

/-- The two call memories of `ssz_subtree_root` agree on `RdSn`. -/
theorem callS_agree (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {lv w i : Nat} {s : SlotRef}
    {used lo dp : Nat} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (h₁ : AtS e₁ m₁ a lv w i s used acc₁ lo dp t₁ u₁) (h₂ : AtS e₂ m₂ a lv w i s used acc₂ lo dp t₂ u₂)
    (lv₀ : LvAll lv t₁ t₂) :
    ∀ p, Ssz.ARM64.MerkleRec.RdSn (fun q => u₁.mem.read8 q) (stArgs a lv w (rgN e₁) (brNode m₁ a used) i s) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have V := pr.vals
  have c₁ := h₁.cr
  have c₂ := h₂.cr
  have keepU₁ : AgreeOn (SetKeep m₁ a (e₁.base.toNat + 8400)) (mC e₁) (fun p => u₁.mem.read8 p) := fun p hp => by
    show u₁.mem.read8 p = mC e₁ p
    rw [h₁.mem p (Or.inl (Or.inl hp))]; exact c₁.keep p hp
  have keepU₂ : AgreeOn (SetKeep m₂ a (e₂.base.toNat + 8400)) (mC e₂) (fun p => u₂.mem.read8 p) := fun p hp => by
    show u₂.mem.read8 p = mC e₂ p
    rw [h₂.mem p (Or.inl (Or.inl hp))]; exact c₂.keep p hp
  obtain ⟨hs₁, hz₁⟩ := setup_at pr.he₁ pr.A₁ big₁ keepU₁
  obtain ⟨hs₂, -⟩ := setup_at pr.he₂ pr.A₂ big₂ keepU₂
  have F₁ := BuildProofCall.facts pr.he₁ hs₁
  have rdb : ∀ p, readable m₁ a p → u₁.mem.read8 p = u₂.mem.read8 p := fun p hp =>
    (hs₁.agree p hp).trans ((pr.ag p hp).trans (hs₂.agree p (readable_two pr.he₁ pr.he₂ pr.ag hp)).symm)
  have kn : ∀ p, SetKeepN m₁ a (e₁.base.toNat + 8400) p → u₁.mem.read8 p = u₂.mem.read8 p := fun p hp => by
    have h2 : SetKeepN m₂ a (e₂.base.toNat + 8400) p := by
      rw [← pr.base]; exact SetKeepN.of_two pr.he₁ pr.he₂ pr.ag hp
    rw [h₁.mem p (Or.inl (Or.inl hp.keep)), h₂.mem p (Or.inl (Or.inl h2.keep))]
    exact keepN_same pr big₁ big₂ c₁.keep c₂.keep hp
  have rg : rgN e₂ = rgN e₁ := by unfold rgN; rw [V.S0]
  have ofR : ∀ e : Env, BitVec.ofNat 64 (rgN e) = S0 e.state + BitVec.ofNat 64 128 := fun e => by
    unfold rgN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ofR8 : BitVec.ofNat 64 (rgN e₁ + 8) = S0 e₁.state + BitVec.ofNat 64 136 := by
    rw [← ofNat_add64, ofR, BitVec.add_assoc]; rfl
  have l₁ := h₁.loW
  have l₂ := h₂.loW
  have d₁ := h₁.dpW
  have d₂ := h₂.dpW
  rw [V.S0] at l₂ d₂
  have hu0 : u64At (fun q => u₁.mem.read8 q) (rgN e₁) = u64At (fun q => u₂.mem.read8 q) (rgN e₁) := by
    rw [u64At_read64 _ u₁.mem (fun _ => rfl), u64At_read64 _ u₂.mem (fun _ => rfl), ofR, l₁, l₂]
  have hu8 : u64At (fun q => u₁.mem.read8 q) (rgN e₁ + 8) = u64At (fun q => u₂.mem.read8 q) (rgN e₁ + 8) := by
    rw [u64At_read64 _ u₁.mem (fun _ => rfl), u64At_read64 _ u₂.mem (fun _ => rfl), ofR8, d₁, d₂]
  intro p hp
  rcases hp with ((hd | hc | hsha | hz) | hlv | hrg | hsl)
  · have hd' : descriptorBytes (fun q => u₁.mem.read8 q) a.type p := hd
    rw [F₁.descBytes] at hd'
    exact rdb p (Or.inl hd')
  · have hc' : Ssz.Layout.Within (a.scratch + 96) 48 p := hc
    exact kn p (Or.inr (Or.inr (Or.inl hc')))
  · have hsha' : Ssz.Layout.Within (ctxSha (fun q => u₁.mem.read8 q) (BuildProofCall.ctxOf a)) 24 p := hsha
    rw [hs₁.sha] at hsha'
    exact kn p (Or.inr (Or.inl (by unfold Ssz.Layout.Within scrSha at *; omega)))
  · have hz' : Ssz.Layout.Within (ctxZero (fun q => u₁.mem.read8 q) (BuildProofCall.ctxOf a)) (65 * 32) p := hz
    rw [hz₁] at hz'
    exact kn p (Or.inr (Or.inr (Or.inr hz')))
  · have hlv' : Ssz.Layout.Within lv 80 p := hlv
    have q₁ := h₁.mem p (Or.inr (Or.inl hlv'))
    have q₂ := h₂.mem p (Or.inr (Or.inl hlv'))
    obtain ⟨k, hk, rfl⟩ := within_addr' hlv'
    rw [q₁, q₂]
    exact lv₀ k hk
  · have hrg' : Ssz.Layout.Within (rgN e₁) 16 p := hrg
    obtain ⟨k, hk, rfl⟩ := within_addr' hrg'
    by_cases h8 : k < 8
    · exact byte_of_u64 hu0 h8
    · have := byte_of_u64 (a := rgN e₁ + 8) (m₁ := fun p => u₁.mem.read8 p) (m₂ := fun p => u₂.mem.read8 p) hu8
        (i := k - 8) (by omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
  · have hsl' : Ssz.Contract.L0.slotSpan (descriptorAt (fun q => u₁.mem.read8 q) a.type) (fun q => u₁.mem.read8 q) i s p :=
      hsl
    have SA₁ := BuildProofCall.slotAgree pr.he₁ hs₁ c₁.st.level.1 c₁.st.sub
    rw [SA₁.slotSame.span] at hsl'
    exact rdb p (Or.inr (Or.inl (c₁.st.sub p hsl')))

end

end Ssz.ARM64.ssz_build_proof
