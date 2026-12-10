import SszProofs.ARM64.ssz_build_proof.PubCallS2
import SszProofs.ARM64.MerkleRecPubMain

/-!
`ssz_build_proof` public trace: `Pr.callSub`, the BL to `ssz_subtree_root` and the whole callee in
both runs: the events are equal, both runs leave the `Level` bytes equal.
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

theorem Pr.callSub_raw (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {j : Nat} {off : BitVec 64}
    (hj : HPlain j) (code : instrAt j = some (.bl off))
    (tgt : BitVec.ofNat 64 j + off = BitVec.ofNat 64 1424) {lv w i : Nat} {s : SlotRef} {used lo dp : Nat}
    {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (h₁ : AtS e₁ m₁ a lv w i s used acc₁ lo dp t₁ u₁) (h₂ : AtS e₂ m₂ a lv w i s used acc₂ lo dp t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 j) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 j)
    (lv₀ : LvAll lv t₁ t₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      Cr e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [sibRoot m₁ a i s lo dp]) g₁ ∧
      Cr e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [sibRoot m₂ a i s lo dp]) g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 (j + 4) ∧ g₂.pc = e₂.base + BitVec.ofNat 64 (j + 4) ∧
      LvAll lv g₁ g₂ ∧
      (∀ k, k + 8 ≤ 208 → g₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 k) = u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 k)) ∧
      (∀ k, k + 8 ≤ 208 → g₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 k) = u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 k)) := by
  have V := pr.vals
  have us₁ : u₁.sp = S0 e₁.state := h₁.ctx.sp
  have us₂ : u₂.sp = S0 e₂.state := h₂.ctx.sp
  obtain ⟨B₁, g₁, evs₁, sg₁, C₁, p₁, fk₁, ent₁, adm₁, w₁⟩ := call_sub_x pr.he₁ pr.A₁ big₁ pr.b8₁ hj code tgt h₁ pc₁
  obtain ⟨B₂, g₂, evs₂, sg₂, C₂, p₂, fk₂, ent₂, adm₂, w₂⟩ := call_sub_x pr.he₂ pr.A₂ big₂ pr.b8₂ hj code tgt h₂ pc₂
  have rg : rgN e₂ = rgN e₁ := by unfold rgN; rw [V.S0]
  have bn : brNode m₂ a used = brNode m₁ a used := by unfold brNode; rw [dN_same pr]
  rw [rg, bn] at ent₂ adm₂
  have pcT₁ : u₁.pc + off = e₁.base + BitVec.ofNat 64 1424 := by rw [pc₁, BitVec.add_assoc, tgt]
  have ne₁ : u₁.pc + off ≠ e₁.sha := by
    rw [pcT₁]; exact local_ne_sha (by decide) pr.A₁.placed
  have hbl : mkEvent e₁.sha (.bl off) u₁ = mkEvent e₂.sha (.bl off) u₂ := by
    rw [← pr.sha]
    exact mkEvent_bl_congr (by rw [pc₁, pc₂, pr.base]) (by rw [us₁, us₂, V.S0]) ne₁
  have agree := callS_agree pr big₁ big₂ h₁ h₂ lv₀
  have hsp : (calleeEnv e₁.base e₁.sha (.bl off) u₁ B₁).state.sp = (calleeEnv e₂.base e₂.sha (.bl off) u₂ B₂).state.sp := by
    rw [callee_sp, callee_sp, us₁, us₂, V.S0]
  obtain ⟨same, lveq⟩ := (qp_all _).2.2.1 _ _ ent₁ (Nat.lt_succ_self _) _ _ _ g₁ g₂ evs₁ evs₂ ent₂ adm₁ adm₂ pr.base
    pr.sha hsp agree w₁ w₂
  exact ⟨g₁, g₂, ⟨_, _, sg₁, sg₂, SameEv.cons2 hbl same⟩, C₁, C₂, p₁, p₂,
    fun k hk => lveq _ (within_addr _ _ _ hk (by obtain ⟨l1, l2, l3⟩ := st_fit h₁.cr.st; have hf := (scr_fit pr.he₁).1; show lv + 80 ≤ 2 ^ 64; omega)), fk₁, fk₂⟩

theorem Pr.callSub (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {j : Nat} {off : BitVec 64}
    (hj : HPlain j) (code : instrAt j = some (.bl off))
    (tgt : BitVec.ofNat 64 j + off = BitVec.ofNat 64 1424) {lv w i : Nat} {s : SlotRef} {used lo dp : Nat}
    {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtS e₁ m₁ a lv w i s used acc₁ lo dp t₁ u₁) (h₂ : AtS e₂ m₂ a lv w i s used acc₂ lo dp t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 j) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 j)
    (lv₀ : LvAll lv t₁ t₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      Cr e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [sibRoot m₁ a i s lo dp]) g₁ ∧
      Cr e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [sibRoot m₁ a i s lo dp]) g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 (j + 4) ∧ g₂.pc = e₂.base + BitVec.ofNat 64 (j + 4) ∧
      LvAll lv g₁ g₂ ∧
      (∀ k, k + 8 ≤ 208 → g₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 k) = u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 k)) ∧
      (∀ k, k + 8 ≤ 208 → g₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 k) = u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 k)) := by
  obtain ⟨g₁, g₂, tw, C₁, C₂, p₁, p₂, lvf, fk₁, fk₂⟩ := Pr.callSub_raw pr big₁ big₂ hj code tgt h₁ h₂ pc₁ pc₂ lv₀
  rw [sibRoot_two SA] at C₂
  exact ⟨g₁, g₂, tw, C₁, C₂, p₁, p₂, lvf, fk₁, fk₂⟩

end

end Ssz.ARM64.ssz_build_proof
