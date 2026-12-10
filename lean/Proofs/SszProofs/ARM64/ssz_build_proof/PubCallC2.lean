import SszProofs.ARM64.ssz_build_proof.PubCallC

/-!
`ssz_build_proof` public trace: the BL to `ssz_child_level` of both runs. `callC_agree`: the two call
memories agree on the callee's narrow read set `RdCn`; `Pr.callChild`: the callee's events are
equal (`public_narrow`), the child `Level` bytes at `work + 8` are equal in both runs.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState clArgs)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem callC_agree (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {P lv w i : Nat} {s : SlotRef}
    {used q : Nat} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (h₁ : AtC e₁ m₁ a P lv w i s used acc₁ q t₁ u₁) (h₂ : AtC e₂ m₂ a P lv w i s used acc₂ q t₂ u₂)
    (lv₀ : LvAll lv u₁ u₂) :
    ∀ p, Ssz.ARM64.ssz_child_level.RdC (fun r => u₁.mem.read8 r) (clArgs a lv w (ixN e₁) i s) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have V := pr.vals
  have c₁ := h₁.cr
  have c₂ := h₂.cr
  have keepU₁ : AgreeOn (SetKeep m₁ a (e₁.base.toNat + 9648)) (mC e₁) (fun p => u₁.mem.read8 p) := fun p hp => by
    show u₁.mem.read8 p = mC e₁ p
    rw [h₁.mem]; exact c₁.keep p hp
  have keepU₂ : AgreeOn (SetKeep m₂ a (e₂.base.toNat + 9648)) (mC e₂) (fun p => u₂.mem.read8 p) := fun p hp => by
    show u₂.mem.read8 p = mC e₂ p
    rw [h₂.mem]; exact c₂.keep p hp
  obtain ⟨hs₁, hz₁⟩ := setup_at pr.he₁ pr.A₁ big₁ keepU₁
  obtain ⟨hs₂, -⟩ := setup_at pr.he₂ pr.A₂ big₂ keepU₂
  have F₁ := BuildProofCall.facts pr.he₁ hs₁
  have rdb : ∀ p, readable m₁ a p → u₁.mem.read8 p = u₂.mem.read8 p := fun p hp =>
    (hs₁.agree p hp).trans ((pr.ag p hp).trans (hs₂.agree p (readable_two pr.he₁ pr.he₂ pr.ag hp)).symm)
  have kn : ∀ p, SetKeepN m₁ a (e₁.base.toNat + 9648) p → u₁.mem.read8 p = u₂.mem.read8 p := fun p hp => by
    have h2 : SetKeepN m₂ a (e₂.base.toNat + 9648) p := by
      rw [← pr.base]; exact SetKeepN.of_two pr.he₁ pr.he₂ pr.ag hp
    rw [h₁.mem, h₂.mem]
    exact keepN_same pr big₁ big₂ c₁.keep c₂.keep hp
  have ixr : ixN e₂ = ixN e₁ := by unfold ixN; rw [V.S0]
  have ofX : ∀ e : Env, BitVec.ofNat 64 (ixN e) = S0 e.state + BitVec.ofNat 64 144 := fun e => by
    unfold ixN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have i₁ := h₁.idxW
  have i₂ := h₂.idxW
  rw [V.S0] at i₂
  have hu : u64At (fun r => u₁.mem.read8 r) (ixN e₁) = u64At (fun r => u₂.mem.read8 r) (ixN e₁) := by
    rw [u64At_read64 _ u₁.mem (fun _ => rfl), u64At_read64 _ u₂.mem (fun _ => rfl), ofX, i₁, i₂]
  intro p hp
  rcases hp with ((hd | hc | hsha | hz) | hlv | hix | hsl)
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
    obtain ⟨k, hk, rfl⟩ := within_addr' hlv'
    exact lv₀ k hk
  · have hix' : Ssz.Layout.Within (ixN e₁) 8 p := hix
    obtain ⟨k, hk, rfl⟩ := within_addr' hix'
    exact byte_of_u64 hu hk
  · have hsl' : Ssz.Contract.L0.slotSpan (descriptorAt (fun q => u₁.mem.read8 q) a.type) (fun q => u₁.mem.read8 q) i s p :=
      hsl
    have SA₁ := BuildProofCall.slotAgree pr.he₁ hs₁ c₁.st.level.1 c₁.st.sub
    rw [SA₁.slotSame.span] at hsl'
    exact rdb p (Or.inr (Or.inl (c₁.st.sub p hsl')))

/-- The BL to `ssz_child_level` of both runs. -/
theorem Pr.callChild (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {P lv w i : Nat} {s : SlotRef}
    {used q : Nat} {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State}
    (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtC e₁ m₁ a P lv w i s used acc₁ q t₁ u₁) (h₂ : AtC e₂ m₂ a P lv w i s used acc₂ q t₂ u₂)
    (lv₀ : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁ ∧
      Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 4092 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4092 ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g₁.readReg64 (.gpr j) = u₁.readReg64 (.gpr j)) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g₂.readReg64 (.gpr j) = u₂.readReg64 (.gpr j)) ∧
      Ssz.Reference.childGap (descriptorAt m₂ a.type) (levelAt (fun p => u₂.mem.read8 p) lv) q =
        Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read8 p) lv) q ∧
      (Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read8 p) lv) q = true →
        g₁.readReg64 (.gpr 0#5) = BitVec.ofNat 64 Status.PATH_INTO_GAP) ∧
      (Ssz.Reference.childGap (descriptorAt m₂ a.type) (levelAt (fun p => u₂.mem.read8 p) lv) q = true →
        g₂.readReg64 (.gpr 0#5) = BitVec.ofNat 64 Status.PATH_INTO_GAP) ∧
      (Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read8 p) lv) q = false →
        g₁.readReg64 (.gpr 0#5) = 0#64 ∧ g₂.readReg64 (.gpr 0#5) = 0#64 ∧
        HoldsLevel (fun p => g₁.mem.read8 p) (w + 8)
          (Ssz.Reference.childLevel (descriptorAt m₁ a.type) m₁ (levelAt (fun p => u₁.mem.read8 p) lv) q).1 ∧
        HoldsLevel (fun p => g₂.mem.read8 p) (w + 8)
          (Ssz.Reference.childLevel (descriptorAt m₂ a.type) m₂ (levelAt (fun p => u₂.mem.read8 p) lv) q).1 ∧
        LvAll (w + 8) g₁ g₂) ∧
      (∀ p, ¬(Ssz.Layout.Within (w + 8) 96 p ∨ Ssz.Layout.Within (lv + 64) 16 p) →
        (¬stack e₁ p ∨ (S0 e₁.state).toNat ≤ p.toNat) → g₁.mem.read8 p = u₁.mem.read8 p) ∧
      (∀ p, ¬(Ssz.Layout.Within (w + 8) 96 p ∨ Ssz.Layout.Within (lv + 64) 16 p) →
        (¬stack e₂ p ∨ (S0 e₂.state).toNat ≤ p.toNat) → g₂.mem.read8 p = u₂.mem.read8 p) ∧
      True := by
  have V := pr.vals
  have us₁ : u₁.sp = S0 e₁.state := h₁.ctx.sp
  have us₂ : u₂.sp = S0 e₂.state := h₂.ctx.sp
  obtain ⟨g₁, evs₁, sg₁, c₁, p₁, r₁, hgT₁, hgF₁, un₁, ent₁, adm₁, w₁⟩ := call_child_x pr.he₁ pr.A₁ big₁ h₁
  obtain ⟨g₂, evs₂, sg₂, c₂, p₂, r₂, hgT₂, hgF₂, un₂, ent₂, adm₂, w₂⟩ := call_child_x pr.he₂ pr.A₂ big₂ h₂
  have ixr : ixN e₂ = ixN e₁ := by unfold ixN; rw [V.S0]
  rw [ixr] at ent₂ adm₂
  have pcT₁ : u₁.pc + 0xfffffffffffff278#64 = e₁.base + BitVec.ofNat 64 624 := by rw [h₁.pc]; bv_omega
  have ne₁ : u₁.pc + 0xfffffffffffff278#64 ≠ e₁.sha := by
    rw [pcT₁]; exact local_ne_sha (by decide) pr.A₁.placed
  have hbl : mkEvent e₁.sha (.bl 0xfffffffffffff278#64) u₁ = mkEvent e₂.sha (.bl 0xfffffffffffff278#64) u₂ := by
    rw [← pr.sha]
    exact mkEvent_bl_congr (by rw [h₁.pc, h₂.pc, pr.base]) (by rw [us₁, us₂, V.S0]) ne₁
  have agree := callC_agree pr big₁ big₂ h₁ h₂ lv₀
  have hsp : (calleeEnv e₁.base e₁.sha (.bl 0xfffffffffffff278#64) u₁ 128).state.sp =
      (calleeEnv e₂.base e₂.sha (.bl 0xfffffffffffff278#64) u₂ 128).state.sp := by
    rw [callee_sp, callee_sp, us₁, us₂, V.S0]
  have same := Ssz.ARM64.ssz_child_level.public_narrow ent₁ ent₂ adm₁ adm₂ pr.base hsp agree w₁ w₂
  -- the child level
  have lvS : SameBytes (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p) lv 80 := fun k hk => (lv₀ k hk).symm
  have lA : levelAt (fun p => u₂.mem.read8 p) lv = levelAt (fun p => u₁.mem.read8 p) lv := levelAt_same lvS
  have hmb₁ : (fun p => u₁.mem.read8 p) = (fun p => t₁.mem.read8 p) := by rw [h₁.mem]
  have stU₁ : LevelState m₁ (fun p => u₁.mem.read8 p) a lv w i s := by rw [hmb₁]; exact h₁.cr.st
  have lf₁ := lv_fields stU₁
  have hmode : (levelAt (fun p => u₁.mem.read8 p) lv).mode ≠ modePacked := by
    show u64At _ lv ≠ _; rw [lf₁.1]; exact h₁.hmode
  have hq : q < (levelAt (fun p => u₁.mem.read8 p) lv).count := by
    show q < u64At _ (lv + 8); rw [lf₁.2.1]; exact h₁.hq
  have hL : Ssz.Contract.L0.LevelOf (descriptorAt m₁ a.type) m₁ i s (levelAt (fun p => u₁.mem.read8 p) lv) := stU₁.level
  have gapEq : Ssz.Reference.childGap (descriptorAt m₂ a.type) (levelAt (fun p => u₂.mem.read8 p) lv) q =
      Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read8 p) lv) q := by
    rw [lA]; exact Ssz.Proofs.Reference.Frame.childGap_same SA.same _ _
  refine ⟨g₁, g₂, ⟨_, _, sg₁, sg₂, SameEv.cons2 hbl (SameEv.of_eq same)⟩, c₁, c₂, p₁, p₂, r₁, r₂, gapEq, hgT₁,
    fun hg => hgT₂ hg, fun hg => ?_, un₁, un₂, trivial⟩
  obtain ⟨x₁, hc₁⟩ := hgF₁ hg
  obtain ⟨x₂, hc₂⟩ := hgF₂ (by rw [gapEq]; exact hg)
  have hc₂' := hc₂
  rw [lA, childLevel_frame SA hL hmode hq] at hc₂'
  exact ⟨x₁, x₂, hc₁, hc₂, Ssz.ARM64.ssz_hash_tree_root.holdsLevel_bytes hc₁ hc₂'⟩

end

end Ssz.ARM64.ssz_build_proof
