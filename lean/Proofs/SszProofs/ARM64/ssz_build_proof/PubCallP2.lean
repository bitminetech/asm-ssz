import SszProofs.ARM64.ssz_build_proof.PubCallS2
import SszProofs.ARM64.ssz_build_proof.PubCallP
import SszProofs.ARM64.MerkleRecPubMain

/-!
`ssz_build_proof` public trace: the call of `ssz_subtree_root` of both runs.
`sibRoot_two`, `keepN_same`, `callS_agree` (the two call memories agree on `RdS`) and
`Pr.callSub` (the callee's events are equal by `qpT_all`, the `Level` bytes at exit by `sub_lvEq`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState RangeOut stArgs prArgs)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)
open Ssz.Proofs.Reference.CallSite.MeasureP (measure4)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The statement `PubP` should have (as `PubS` has it): the level's 80 bytes equal at the end.
Requested from arm-merkle; carried as a hypothesis until `PubP` concludes it. -/
def ProgLvEq : Prop :=
  ∀ m a, ProgressiveRoot.entry m a → ∀ n, measure4 (ProgressiveRoot.D m a) a.node .progressive < n →
    ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Arm64.State) (evs₁ evs₂ : List Event),
      ProgressiveRoot.entry m₂ a → progM.admissible e₁ m a → progM.admissible e₂ m₂ a →
      e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
      (∀ p, RdP m a p → m p = m₂ p) →
      DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ →
      SameEv e₁.sha evs₁ evs₂ ∧ LvEq a.level f₁ f₂

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two call memories of `ssz_progressive_root` agree on `RdP`. -/
theorem callP_agree (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {lv w i : Nat} {s : SlotRef}
    {used lo dp : Nat} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (h₁ : AtP e₁ m₁ a lv w i s used acc₁ lo dp t₁ u₁) (h₂ : AtP e₂ m₂ a lv w i s used acc₂ lo dp t₂ u₂)
    (lv₀ : LvAll lv t₁ t₂) :
    ∀ p, Ssz.ARM64.MerkleRec.RdP (fun q => u₁.mem.read8 q) (prArgs a lv w (rgN e₁) (brNode m₁ a used) i s) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have V := pr.vals
  have c₁ := h₁.cr
  have c₂ := h₂.cr
  have keepU₁ : AgreeOn (SetKeep m₁ a (e₁.base.toNat + 9648)) (mC e₁) (fun p => u₁.mem.read8 p) := fun p hp => by
    show u₁.mem.read8 p = mC e₁ p
    rw [h₁.mem p (Or.inl (Or.inl hp))]; exact c₁.keep p hp
  have keepU₂ : AgreeOn (SetKeep m₂ a (e₂.base.toNat + 9648)) (mC e₂) (fun p => u₂.mem.read8 p) := fun p hp => by
    show u₂.mem.read8 p = mC e₂ p
    rw [h₂.mem p (Or.inl (Or.inl hp))]; exact c₂.keep p hp
  obtain ⟨hs₁, hz₁⟩ := setup_at pr.he₁ pr.A₁ big₁ keepU₁
  obtain ⟨hs₂, -⟩ := setup_at pr.he₂ pr.A₂ big₂ keepU₂
  have F₁ := BuildProofCall.facts pr.he₁ hs₁
  have rdb : ∀ p, readable m₁ a p → u₁.mem.read8 p = u₂.mem.read8 p := fun p hp =>
    (hs₁.agree p hp).trans ((pr.ag p hp).trans (hs₂.agree p (readable_two pr.he₁ pr.he₂ pr.ag hp)).symm)
  have kn : ∀ p, SetKeepN m₁ a (e₁.base.toNat + 9648) p → u₁.mem.read8 p = u₂.mem.read8 p := fun p hp => by
    have h2 : SetKeepN m₂ a (e₂.base.toNat + 9648) p := by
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
  · have hc' : Ssz.Layout.Within (a.scratch + 96) 48 p := hc.1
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


theorem Pr.callProg (PL : ProgLvEq) (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {j : Nat} {off : BitVec 64}
    (hj : HPlain j) (code : instrAt j = some (.bl off))
    (tgt : BitVec.ofNat 64 j + off = BitVec.ofNat 64 1920) {lv w i : Nat} {s : SlotRef} {used lo dp : Nat}
    {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (h₁ : AtP e₁ m₁ a lv w i s used acc₁ lo dp t₁ u₁) (h₂ : AtP e₂ m₂ a lv w i s used acc₂ lo dp t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 j) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 j)
    (lv₀ : LvAll lv t₁ t₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      Cr e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [Ssz.Reference.proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) lo dp]) g₁ ∧
      Cr e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [Ssz.Reference.proofSpineRoot (descriptorAt m₂ a.type) m₂ (refL m₂ a i s) lo dp]) g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 (j + 4) ∧ g₂.pc = e₂.base + BitVec.ofNat 64 (j + 4) ∧
      LvAll lv g₁ g₂ ∧
      (∀ k, k + 8 ≤ 208 → g₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 k) = u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 k)) ∧
      (∀ k, k + 8 ≤ 208 → g₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 k) = u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 k)) := by
  have V := pr.vals
  have us₁ : u₁.sp = S0 e₁.state := h₁.ctx.sp
  have us₂ : u₂.sp = S0 e₂.state := h₂.ctx.sp
  obtain ⟨B₁, g₁, evs₁, sg₁, C₁, p₁, fk₁, ent₁, adm₁, w₁⟩ := call_prog_x pr.he₁ pr.A₁ big₁ pr.b8₁ hj code tgt h₁ pc₁
  obtain ⟨B₂, g₂, evs₂, sg₂, C₂, p₂, fk₂, ent₂, adm₂, w₂⟩ := call_prog_x pr.he₂ pr.A₂ big₂ pr.b8₂ hj code tgt h₂ pc₂
  have rg : rgN e₂ = rgN e₁ := by unfold rgN; rw [V.S0]
  have bn : brNode m₂ a used = brNode m₁ a used := by unfold brNode; rw [dN_same pr]
  rw [rg, bn] at ent₂ adm₂
  have pcT₁ : u₁.pc + off = e₁.base + BitVec.ofNat 64 1920 := by rw [pc₁, BitVec.add_assoc, tgt]
  have ne₁ : u₁.pc + off ≠ e₁.sha := by
    rw [pcT₁]; exact local_ne_sha (by decide) pr.A₁.placed
  have hbl : mkEvent e₁.sha (.bl off) u₁ = mkEvent e₂.sha (.bl off) u₂ := by
    rw [← pr.sha]
    exact mkEvent_bl_congr (by rw [pc₁, pc₂, pr.base]) (by rw [us₁, us₂, V.S0]) ne₁
  have agree := callP_agree pr big₁ big₂ h₁ h₂ lv₀
  have hsp : (calleeEnv e₁.base e₁.sha (.bl off) u₁ B₁).state.sp = (calleeEnv e₂.base e₂.sha (.bl off) u₂ B₂).state.sp := by
    rw [callee_sp, callee_sp, us₁, us₂, V.S0]
  obtain ⟨same, lveq⟩ := PL _ _ ent₁ _ (Nat.lt_succ_self _) _ _ _ g₁ g₂ evs₁ evs₂ ent₂ adm₁ adm₂ pr.base
    pr.sha hsp agree w₁ w₂
  exact ⟨g₁, g₂, ⟨_, _, sg₁, sg₂, SameEv.cons2 hbl same⟩, C₁, C₂, p₁, p₂,
    fun k hk => lveq _ (within_addr _ _ _ hk (by obtain ⟨l1, l2, l3⟩ := st_fit h₁.cr.st; have hf := (scr_fit pr.he₁).1; show lv + 80 ≤ 2 ^ 64; omega)), fk₁, fk₂⟩

end

end Ssz.ARM64.ssz_build_proof
