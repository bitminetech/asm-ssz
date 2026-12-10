import SszProofs.ARM64.ssz_build_proof.PubTree3
import SszProofs.ARM64.ssz_build_proof.Tree3

/-!
`ssz_build_proof` public trace: the exit of the tree loop (label 36 to label 38) with exact
events (`tree_exit_x`), its pair `Pr.treeExit` and the loop `Pr.treeLoop`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events of the exit when `T ≤ step`. -/
def te1Tr (base : BitVec 64) (s : State) : List Event :=
  [aev base 3844 (S0 s) false (S0 s + BitVec.ofNat 64 168), aev base 3848 (S0 s) false (S0 s + BitVec.ofNat 64 176),
    aev base 3852 (S0 s) false (S0 s + BitVec.ofNat 64 184), pev base 3856 (S0 s), pev base 3860 (S0 s)]

/-- The own events of the exit when `step < T` (the depth is reached). -/
def te2Tr (base : BitVec 64) (s : State) : List Event :=
  te1Tr base s ++ [pev base 3864 (S0 s), pev base 3868 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- No turn left: label 38. -/
theorem tree_exit_x (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef}
    {used0 : Nat} {acc0 : List ByteArray} {TD base T step q : Nat} {accT : List ByteArray} {t : State}
    (h : At36 e m a P lv w i s used0 acc0 TD base T step q accT t) (hs : ¬(step < T ∧ step < TD)) :
    (T ≤ step ∧ ∃ g, Seg e.base e.sha (ret e) t g (te1Tr e.base e.state) ∧
      At38 e m a P lv w i s used0 acc0 TD base T step q accT g ∧ LvSame lv t g) ∨
    (¬T ≤ step ∧ ∃ g, Seg e.base e.sha (ret e) t g (te2Tr e.base e.state) ∧
      At38 e m a P lv w i s used0 acc0 TD base T step q accT g ∧ LvSame lv t g) := by
  have c := h.cr
  have dl := dN_lt h0
  have hT := h.hT
  have sT := h.sT
  have dD := h.hb.le64 (refL_depth m a i s)
  obtain ⟨u1, p1, c1, r1⟩ := fload_x A c.ctx (k := 168) (by decide) i3844 rfl (by decide) (by decide) h.pc (by omega)
  obtain ⟨u2, p2, c2, r2⟩ := fload_x A c1 (k := 176) (by decide) i3848 rfl (by decide) (by decide) r1.pc (by omega)
  obtain ⟨u3, p3, c3, r3⟩ := fload_x A c2 (k := 184) (by decide) i3852 rfl (by decide) (by decide) r2.pc (by omega)
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by
    rw [r3.other 11#5 (by decide), r2.other 11#5 (by decide), r1.val, h.ws]
  have v9 : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T := by
    rw [r3.other 9#5 (by decide), r2.val, r1.mem, h.wT]
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by
    rw [r3.val, r2.mem, r1.mem, h.wD]
  have cr3 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u3 :=
    Cr.regOut he A (Cr.regOut he A (Cr.regOut he A c c1 r1 (by decide)) c2 r2 (by decide)) c3 r3 (by decide)
  have m3 : u3.mem = t.mem := by rw [r3.mem, r2.mem, r1.mem]
  have done : ∀ g : State, Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) g →
      g.pc = e.base + BitVec.ofNat 64 4012 → g.mem = t.mem → At38 e m a P lv w i s used0 acc0 TD base T step q accT g := by
    intro g cg pg mg
    refine ⟨cg, pg, by rw [mg]; exact h.wT, by rw [mg]; exact h.wD, by rw [mg]; exact h.wF, h.hb, by rw [mg]; exact h.wq, h.hT, h.sT, h.sD, hs,
      h.qlt, ?_⟩
    rw [← h.loop, Ssz.Reference.treeLoop, if_neg hs]
  obtain ⟨u4, s4, c4, f4⟩ := hstep_cmp (ret := ret e) c3 r3.pc (by decide) i3856
  have A3 : Seg e.base e.sha (ret e) t u3 [aev e.base 3844 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 168),
      aev e.base 3848 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 176),
      aev e.base 3852 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 184)] := p1.trans (p2.trans p3)
  by_cases h1 : T ≤ step
  · obtain ⟨u5, s5, c5, j5⟩ := hstep_bcond_taken (ret := ret e) (d := 4012) c4 f4.pc (by decide) i3860 (by decide)
      (by
        rw [f4.pstate, ConditionHolds, flags_c, v11, v9, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp; omega)
    have mg : u5.mem = t.mem := by rw [j5.mem, f4.mem, m3]
    exact Or.inl ⟨h1, u5, A3.trans (s4.trans s5),
      done u5 (Cr.jump he A (Cr.flag he A cr3 c4 f4) c5 j5) j5.pc mg, LvSame.of_mem mg⟩
  · obtain ⟨u5, s5, c5, j5⟩ := hstep_bcond_next (ret := ret e) c4 f4.pc (by decide) i3860
      (by
        rw [f4.pstate, ConditionHolds, flags_c, v11, v9, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp; omega)
    obtain ⟨u6, s6, c6, f6⟩ := hstep_cmp (ret := ret e) c5 j5.pc (by decide) i3864
    have v11' : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by rw [j5.regs, f4.regs, v11]
    have v10' : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by rw [j5.regs, f4.regs, v10]
    obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_taken (ret := ret e) (d := 4012) c6 f6.pc (by decide) i3868 (by decide)
      (by
        rw [f6.pstate, ConditionHolds, flags_c, v11', v10', toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp; omega)
    have mg : u7.mem = t.mem := by rw [j7.mem, f6.mem, j5.mem, f4.mem, m3]
    have B5 : Seg e.base e.sha (ret e) t u5 [aev e.base 3844 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 168),
        aev e.base 3848 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 176),
        aev e.base 3852 (S0 e.state) false (S0 e.state + BitVec.ofNat 64 184), pev e.base 3856 (S0 e.state),
        pev e.base 3860 (S0 e.state)] := A3.trans (s4.trans s5)
    exact Or.inr ⟨h1, u7, B5.trans (s6.trans s7),
      done u7 (Cr.jump he A (Cr.flag he A (Cr.jump he A (Cr.flag he A cr3 c4 f4) c5 j5) c6 f6) c7 j7) j7.pc mg,
      LvSame.of_mem mg⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The exit of the tree loop of both runs. -/
theorem Pr.treeExit (pr : Pr e₁ e₂ m₁ m₂ a) (h0 : index m₁ a ≠ 0)
    {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc0₁ acc0₂ : List ByteArray} {TD base T step q : Nat}
    {accT₁ accT₂ : List ByteArray} {t₁ t₂ : State} (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : At36 e₁ m₁ a P lv w i s used0 acc0₁ TD base T step q accT₁ t₁)
    (h₂ : At36 e₂ m₂ a P lv w i s used0 acc0₂ TD base T step q accT₂ t₂)
    (hs : ¬(step < T ∧ step < TD)) (lv₀ : LvAll lv t₁ t₂) :
    ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧ At38 e₁ m₁ a P lv w i s used0 acc0₁ TD base T step q accT₁ g₁ ∧
      At38 e₂ m₂ a P lv w i s used0 acc0₂ TD base T step q accT₂ g₂ ∧ LvAll lv g₁ g₂ := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have hs₂ : ¬(step < T ∧ step < TD) := hs
  have L1 : te1Tr e₂.base e₂.state = te1Tr e₁.base e₁.state := by unfold te1Tr; rw [V.base, V.S0]
  have L2 : te2Tr e₂.base e₂.state = te2Tr e₁.base e₁.state := by unfold te2Tr; rw [L1, V.base, V.S0]
  rcases tree_exit_x pr.he₁ pr.A₁ h0 h₁ hs with ⟨c₁, g₁, q₁, A₁, l₁⟩ | ⟨c₁, g₁, q₁, A₁, l₁⟩ <;>
    rcases tree_exit_x pr.he₂ pr.A₂ h0₂ h₂ hs₂ with ⟨c₂, g₂, q₂, A₂, l₂⟩ | ⟨c₂, g₂, q₂, A₂, l₂⟩
  · rw [L1] at q₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, A₁, A₂, lv₀.step l₁ l₂⟩
  · exact absurd c₁ c₂
  · exact absurd c₂ c₁
  · rw [L2] at q₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, A₁, A₂, lv₀.step l₁ l₂⟩

/-- The two loops end with the same path and nodes. -/
theorem At38.same (pr : Pr e₁ e₂ m₁ m₂ a) {i : Nat} {s : SlotRef} (SA : SlotAgree m₁ m₂ a.type i s)
    {P lv w : Nat} {used0 : Nat} {acc0₁ acc0₂ : List ByteArray} {TD base T step₁ step₂ q₁ q₂ : Nat}
    {accT₁ accT₂ : List ByteArray} {g₁ g₂ : State}
    (h₁ : At38 e₁ m₁ a P lv w i s used0 acc0₁ TD base T step₁ q₁ accT₁ g₁)
    (h₂ : At38 e₂ m₂ a P lv w i s used0 acc0₂ TD base T step₂ q₂ accT₂ g₂) : q₂ = q₁ ∧ accT₂ = accT₁ := by
  have l₁ := h₁.loop
  have l₂ := h₂.loop
  rw [sibF_two SA, index_same pr.he₁ pr.ag, l₁] at l₂
  exact ⟨(Prod.mk.inj l₂).1.symm, (Prod.mk.inj l₂).2.symm⟩

/-- The whole tree loop of both runs. -/
theorem Pr.treeLoop (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc0₁ acc0₂ : List ByteArray} {TD base T : Nat}
    (SA : SlotAgree m₁ m₂ a.type i s) :
    ∀ n step q (accT₁ accT₂ : List ByteArray) (t₁ t₂ : State), TD - step = n →
      At36 e₁ m₁ a P lv w i s used0 acc0₁ TD base T step q accT₁ t₁ →
      At36 e₂ m₂ a P lv w i s used0 acc0₂ TD base T step q accT₂ t₂ → LvAll lv t₁ t₂ →
      ∃ step' q' accT₁' accT₂' g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
        At38 e₁ m₁ a P lv w i s used0 acc0₁ TD base T step' q' accT₁' g₁ ∧
        At38 e₂ m₂ a P lv w i s used0 acc0₂ TD base T step' q' accT₂' g₂ ∧ LvAll lv g₁ g₂
  | 0, step, q, accT₁, accT₂, t₁, t₂, hn, h₁, h₂, lv₀ => by
    obtain ⟨g₁, g₂, tw, A₁, A₂, lv⟩ := Pr.treeExit pr h0 SA h₁ h₂ (by omega) lv₀
    exact ⟨step, q, accT₁, accT₂, g₁, g₂, tw, A₁, A₂, lv⟩
  | n + 1, step, q, accT₁, accT₂, t₁, t₂, hn, h₁, h₂, lv₀ => by
    by_cases hs : step < T ∧ step < TD
    · obtain ⟨g₁, g₂, tw, A₁, A₂, lv⟩ := Pr.treeStep pr big₁ big₂ h0 SA h₁ h₂ hs lv₀
      obtain ⟨step', q', a₁', a₂', f₁, f₂, tw', B₁, B₂, lv'⟩ :=
        Pr.treeLoop pr big₁ big₂ h0 SA n _ _ _ _ g₁ g₂ (by omega) A₁ A₂ lv
      exact ⟨step', q', a₁', a₂', f₁, f₂, tw.trans tw', B₁, B₂, lv'⟩
    · obtain ⟨g₁, g₂, tw, A₁, A₂, lv⟩ := Pr.treeExit pr h0 SA h₁ h₂ hs lv₀
      exact ⟨step, q, accT₁, accT₂, g₁, g₂, tw, A₁, A₂, lv⟩

end

end Ssz.ARM64.ssz_build_proof
