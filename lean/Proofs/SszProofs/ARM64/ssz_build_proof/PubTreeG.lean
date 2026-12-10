import SszProofs.ARM64.ssz_build_proof.PubTree5
import SszProofs.ARM64.ssz_build_proof.PubNext
import SszProofs.ARM64.ssz_build_proof.PubMixR
import SszProofs.ARM64.ssz_build_proof.LevelsT
import SszProofs.Reference.FrameProof

/-! The tree part of a level for the two-run proof of the ARM64 proof builder (`Pr.tree`). -/
namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Ssz.Contract.BuildProof Ssz.Contract.L0 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem OutPair.prepend {P : Nat} {acc₁ acc₂ xs : List ByteArray} {g₁ g₂ : State}
    {result : Except Nat (List ByteArray)}
    (h : OutPair e₁ e₂ m₁ m₂ a P (acc₁ ++ xs) (acc₂ ++ xs) g₁ g₂ result) :
    OutPair e₁ e₂ m₁ m₂ a P acc₁ acc₂ g₁ g₂ (result.map (xs ++ ·)) := by
  cases result with
  | error c => exact h
  | ok nodes => simpa only [Except.map, OutPair, List.append_assoc] using h

theorem AtC.read_level {e : Env} {m : Bytes} {P lv w i : Nat} {s : SlotRef}
    {used q : Nat} {acc : List ByteArray} {t u : State}
    (h : AtC e m a P lv w i s used acc q t u) :
    LevelOf (descriptorAt m a.type) m i s (levelAt (fun p => u.mem.read8 p) lv) := by
  rw [h.mem]
  exact h.cr.st.level

theorem Pr.tree (pr : Pr e₁ e₂ m₁ m₂ a)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P f lv w i used TD base : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : State}
    (IH : LevelsPair e₁ e₂ m₁ m₂ a P f) (hf : levelsOf (descriptorAt m₁ a.type) i ≤ f + 1)
    (SA : SlotAgree m₁ m₂ a.type i s)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 3828) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 3828)
    (wD₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 TD)
    (wF₁ : u₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 base)
    (wD₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 TD)
    (wF₂ : u₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 base)
    (hb : TreeBase (refL m₁ a i s).depth TD base) (lv₀ : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ OutPair e₁ e₂ m₁ m₂ a P acc₁ acc₂ g₁ g₂
      (Ssz.Reference.proofTree (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dN m₁ a - used)
        base TD) := by
  obtain ⟨x₁, x₂, init, A₁, A₂, lx⟩ := pr.tree35 big₁ big₂ h0 SA c₁ c₂ pc₁ pc₂ wD₁ wF₁ wD₂ wF₂ hb lv₀
  obtain ⟨step, q, nodes₁, nodes₂, y₁, y₂, loop, exit₁, exit₂, ly⟩ :=
    pr.treeLoop big₁ big₂ h0 SA TD 0 0 [] [] x₁ x₂ rfl A₁ A₂ lx
  have nodesSame := (At38.same pr SA exit₁ exit₂).2
  subst nodes₂
  rw [Ssz.Reference.proofTree]
  try dsimp only
  rw [exit₁.loop]
  try dsimp only
  rcases pr.seg38 big₁ big₂ h0 SA exit₁ exit₂ ly with
    ⟨limit, done, z₁, z₂, tail, out₁, out₂, pc₁, pc₂, _⟩ |
    ⟨limit, packed, z₁, z₂, tail, out₁, out₂, pc₁, pc₂⟩ |
    ⟨limit, packed, gap, z₁, z₂, tail, out₁, out₂, pc₁, pc₂⟩ |
    ⟨limit, depth, t₁, t₂, z₁, z₂, tail, call₁, call₂, lz⟩
  · rw [if_pos limit]
    rw [done] at out₁ out₂
    rw [← dN_same pr] at out₂
    exact ⟨z₁, z₂, init.trans (loop.trans tail), ⟨_, _, _, _, out₁, pc₁⟩, ⟨_, _, _, _, out₂, pc₂⟩⟩
  · rw [if_neg (by omega), if_pos packed]
    exact ⟨z₁, z₂, init.trans (loop.trans tail), out₁, out₂, Or.inr (Or.inl ⟨rfl, pc₁, pc₂⟩)⟩
  · rw [if_neg (by omega), if_neg packed, if_pos gap]
    exact ⟨z₁, z₂, init.trans (loop.trans tail), out₁, out₂, Or.inr (Or.inr (Or.inl ⟨rfl, pc₁, pc₂⟩))⟩
  · rw [if_neg (by omega), if_neg call₁.hmode, if_neg (by have := call₁.hq; omega)]
    obtain ⟨w₁, w₂, call, ctx₁, ctx₂, pc₁, pc₂, rg₁, rg₂, gapEq, hgT₁, hgT₂, hgF, un₁, un₂, _⟩ :=
      pr.callChild big₁ big₂ SA call₁ call₂ lz
    have V := pr.vals
    have hL₁ := call₁.read_level
    have hgapEq : Ssz.Reference.childGap (descriptorAt m₁ a.type) (refL m₁ a i s) (base + q) =
        Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => z₁.mem.read8 p) lv) (base + q) :=
      (gap_walk hL₁.2 _).symm
    by_cases hg : Ssz.Reference.childGap (descriptorAt m₁ a.type) (refL m₁ a i s) (base + q) = true
    · rw [if_pos hg]
      have x₀₁ := hgT₁ (by rw [← hgapEq]; exact hg)
      have x₀₂ := hgT₂ (by rw [gapEq, ← hgapEq]; exact hg)
      obtain ⟨k₁, s₁, d₁, e₁', x₁', _⟩ := child_gap_exit_x (m := m₁) ctx₁ pc₁ x₀₁
      obtain ⟨k₂, s₂, d₂, e₂', x₂', _⟩ := child_gap_exit_x (m := m₂) ctx₂ pc₂ x₀₂
      have L2 : [pev e₂.base 4092 (S0 e₂.state)] = [pev e₁.base 4092 (S0 e₁.state)] := by rw [V.base, V.S0]
      rw [L2] at s₂
      exact ⟨k₁, k₂, (init.trans (loop.trans tail)).trans (call.trans (Two.of_eq s₁ s₂)), d₁, d₂,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, e₁', e₂', x₁', x₂'⟩)))⟩
    · rw [if_neg hg]
      have hgf : Ssz.Reference.childGap (descriptorAt m₁ a.type) (refL m₁ a i s) (base + q) = false := by simpa using hg
      have hgf' : Ssz.Reference.childGap (descriptorAt m₁ a.type) (levelAt (fun p => z₁.mem.read8 p) lv) (base + q) =
          false := by rw [← hgapEq]; exact hgf
      have hgf₂' : Ssz.Reference.childGap (descriptorAt m₂ a.type) (levelAt (fun p => z₂.mem.read8 p) lv) (base + q) =
          false := by rw [gapEq]; exact hgf'
      obtain ⟨x₀₁, x₀₂, hc₁, hc₂, lw⟩ := hgF hgf'
      obtain ⟨k₁, s₁, kc₁, kp₁, km₁, kr₁⟩ := child_nz_x (m := m₁) ctx₁ pc₁ x₀₁
      obtain ⟨k₂, s₂, kc₂, kp₂, km₂, kr₂⟩ := child_nz_x (m := m₂) ctx₂ pc₂ x₀₂
      have L2 : [pev e₂.base 4092 (S0 e₂.state)] = [pev e₁.base 4092 (S0 e₁.state)] := by rw [V.base, V.S0]
      rw [L2] at s₂
      have gr₁ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → k₁.readReg64 (.gpr j) = z₁.readReg64 (.gpr j) :=
        fun j h1 h2 => by rw [kr₁ j]; exact rg₁ j h1 h2
      have gr₂ : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → k₂.readReg64 (.gpr j) = z₂.readReg64 (.gpr j) :=
        fun j h1 h2 => by rw [kr₂ j]; exact rg₂ j h1 h2
      have un₁' : ∀ p, ¬(Ssz.Layout.Within (w + 8) 96 p ∨ Ssz.Layout.Within (lv + 64) 16 p) →
          (¬stack e₁ p ∨ (S0 e₁.state).toNat ≤ p.toNat) → k₁.mem.read8 p = z₁.mem.read8 p :=
        fun p h1 h2 => by rw [km₁]; exact un₁ p h1 h2
      have un₂' : ∀ p, ¬(Ssz.Layout.Within (w + 8) 96 p ∨ Ssz.Layout.Within (lv + 64) 16 p) →
          (¬stack e₂ p ∨ (S0 e₂.state).toNat ≤ p.toNat) → k₂.mem.read8 p = z₂.mem.read8 p :=
        fun p h1 h2 => by rw [km₂]; exact un₂ p h1 h2
      have hc₁' : HoldsLevel (fun p => k₁.mem.read8 p) (w + 8)
          (Ssz.Reference.childLevel (descriptorAt m₁ a.type) m₁ (levelAt (fun p => z₁.mem.read8 p) lv) (base + q)).1 := by
        rw [km₁]; exact hc₁
      have hc₂' : HoldsLevel (fun p => k₂.mem.read8 p) (w + 8)
          (Ssz.Reference.childLevel (descriptorAt m₂ a.type) m₂ (levelAt (fun p => z₂.mem.read8 p) lv) (base + q)).1 := by
        rw [km₂]; exact hc₂
      obtain ⟨v₁, run₁, at₁, lv₁⟩ := child_next_x pr.he₁ pr.A₁ big₁ call₁ hgf' kc₁ kp₁ gr₁ hc₁' un₁'
      obtain ⟨v₂, run₂, at₂, lv₂⟩ := child_next_x pr.he₂ pr.A₂ big₂ call₂ hgf₂' kc₂ kp₂ gr₂ hc₂' un₂'
      have ht : ncTr e₂.base e₂.state w = ncTr e₁.base e₁.state w := by unfold ncTr; rw [V.base, V.S0]
      rw [ht] at run₂
      have hv := pr.he₁.1.1
      have callLevel₂ := call₂.read_level
      have initLevel : LevelOf (descriptorAt m₁ a.type) m₁ i s (refL m₁ a i s) := ⟨hL₁.1, Or.inl rfl⟩
      have hl₁ : cSlot m₁ a (levelAt (fun p => z₁.mem.read8 p) lv) (base + q) = cSlot m₁ a (refL m₁ a i s) (base + q) :=
        cslot_walk hL₁.2
      have hl₂ : cSlot m₂ a (levelAt (fun p => z₂.mem.read8 p) lv) (base + q) = cSlot m₁ a (refL m₁ a i s) (base + q) :=
        (cslot_walk callLevel₂.2).trans (by
          have same := Frame.childSlot_frame SA initLevel call₁.hq
          change cSlot m₂ a (refL m₂ a i s) (base + q) = cSlot m₁ a (refL m₁ a i s) (base + q)
          rw [refL_two SA]
          exact same)
      rw [hl₁] at at₁
      rw [hl₂] at at₂
      have slots := (Frame.child_agree SA initLevel call₁.hmode call₁.hq hgf).1
      have bound := child_levels_lt m₁ a.type i s (refL m₁ a i s) (base + q) hv initLevel call₁.hmode call₁.hq hgf
      obtain ⟨g₁, g₂, child, out⟩ := IH big₁ big₂ h0 (by omega) slots at₁ at₂ ((show LvAll (w + 8) k₁ k₂ from fun j hj => by rw [km₁, km₂]; exact lw j hj).step lv₁ lv₂)
      have hmb : (fun p => z₁.mem.read8 p) = (fun p => t₁.mem.read8 p) := by rw [call₁.mem]
      have lf := lv_fields call₁.cr.st
      rw [← hmb] at lf
      have hmode' : (levelAt (fun p => z₁.mem.read8 p) lv).mode ≠ modePacked := by
        show u64At _ lv ≠ _; rw [lf.1]; exact call₁.hmode
      have hq' : base + q < (levelAt (fun p => z₁.mem.read8 p) lv).count := by
        show base + q < u64At _ (lv + 8); rw [lf.2.1]; exact call₁.hq
      rw [child_eq pr.he₁ hL₁ hmode' hq' hgf, show dN m₁ a - used - TD = dN m₁ a - (used + step) by
        have := exit₁.hT; omega]
      refine ⟨g₁, g₂, (init.trans (loop.trans tail)).trans (call.trans ((Two.of_eq s₁ s₂).trans
        ((Two.of_eq run₁ run₂).trans child))), ?_⟩
      rw [hl₁]
      have o := out.prepend (xs := nodes₁)
      exact o
end

end Ssz.ARM64.ssz_build_proof
