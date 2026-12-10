import SszProofs.ARM64.ssz_level_leaf.Measure
import SszProofs.ARM64.ssz_subtree_root.PubLeafTwo

/-!
`leaf_two`: one leaf call in both runs of `ssz_subtree_root`: `SameEv` of the BL and the
callee's walks (the induction hypothesis at the call memories, which agree on `RdL`), and
the first 80 bytes of `level` stay equal.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
  Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args}

/-- The induction hypothesis of `SubPubStep` for the arguments `a` at `m`. -/
def IHP (m : Bytes) (a : SubtreeRoot.Args) : Prop :=
  ∀ m' a', LevelLeaf.entry m' a' →
    Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelLeaf.D m' a') a'.node .leaf < Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (SubtreeRoot.D m a) a.node .subtree → PubL m' a'

theorem leaf_two (P : P2 e₁ e₂ m₁ m₂ a) (ih : IHP m₁ a)
    {t₁ t₂ g₁ g₂ : State} {evs₁ evs₂ : List Event} {k B₁ B₂ : Nat} (hk : k < mm m₁ a)
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) t₁)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) t₂)
    (pc : t₁.pc = t₂.pc) (ne : t₁.pc + 0xfffffffffffffd74#64 ≠ e₁.sha)
    (hx₁ : t₁.mem.read64 (S0 e₁.state + 96#64) = BitVec.ofNat 64 (lo m₁ a + k))
    (hx₂ : t₂.mem.read64 (S0 e₂.state + 96#64) = BitVec.ofNat 64 (lo m₂ a + k))
    (lv : LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p))
    (en₁ : LevelLeaf.entry (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)))
    (en₂ : LevelLeaf.entry (fun p => t₂.mem.read8 p) (SubtreeCall.leafArgs m₂ a (xI e₂.state)))
    (ad₁ : leafM.admissible (calleeEnv e₁.base e₁.sha (.bl 0xfffffffffffffd74#64) t₁ B₁) (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)))
    (ad₂ : leafM.admissible (calleeEnv e₂.base e₂.sha (.bl 0xfffffffffffffd74#64) t₂ B₂) (fun p => t₂.mem.read8 p) (SubtreeCall.leafArgs m₂ a (xI e₂.state)))
    (w₁ : DWalk e₁.base e₁.sha 0 (calleeEnv e₁.base e₁.sha (.bl 0xfffffffffffffd74#64) t₁ B₁).state g₁ evs₁)
    (w₂ : DWalk e₂.base e₂.sha 0 (calleeEnv e₂.base e₂.sha (.bl 0xfffffffffffffd74#64) t₂ B₂).state g₂ evs₂)
    (r₁ : ∃ st, LevelLeaf.result (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)) st (fun p => g₁.mem.read8 p))
    (r₂ : ∃ st, LevelLeaf.result (fun p => t₂.mem.read8 p) (SubtreeCall.leafArgs m₂ a (xI e₂.state)) st (fun p => g₂.mem.read8 p))
    (k₁ : ∀ i, i < 64 → g₁.mem.read8 (addr (a.level + i)) = t₁.mem.read8 (addr (a.level + i)))
    (k₂ : ∀ i, i < 64 → g₂.mem.read8 (addr (a.level + i)) = t₂.mem.read8 (addr (a.level + i))) :
    SameEv e₁.sha (mkEvent e₁.sha (.bl 0xfffffffffffffd74#64) t₁ :: evs₁) (mkEvent e₂.sha (.bl 0xfffffffffffffd74#64) t₂ :: evs₂) ∧
      LvEq a (fun p => g₁.mem.read8 p) (fun p => g₂.mem.read8 p) := by
  have tsp : t₁.sp = t₂.sp := by rw [c₁.sp, c₂.sp]; exact P.S0
  have agL := rdL_two P hk c₁ c₂ hx₁ hx₂ lv
  rw [P.leafArgs_eq] at en₂ ad₂ r₂
  have hv := P.he₁.1.1
  have l1 := l0_of P.he₁ P.A₁ c₁
  have hmeas : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelLeaf.D (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))) (SubtreeCall.leafArgs m₁ a (xI e₁.state)).node .leaf < Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (SubtreeRoot.D m₁ a) a.node .subtree := by
    show Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt (fun p => t₁.mem.read8 p) a.desc) a.node .leaf < Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m₁ a.desc) a.node .subtree
    rw [Ssz.ARM64.ssz_level_leaf.measure4_agree hv l1.desc]
    exact Ssz.Proofs.Reference.CallSite.MeasureP.measure4_sub_leaf _ _
  refine ⟨SameEv.cons2 (by rw [← P.hs]; exact mkEvent_bl_congr pc tsp ne)
    (ih _ _ en₁ hmeas (calleeEnv e₁.base e₁.sha (.bl 0xfffffffffffffd74#64) t₁ B₁)
      (calleeEnv e₂.base e₂.sha (.bl 0xfffffffffffffd74#64) t₂ B₂) (fun p => t₂.mem.read8 p) g₁ g₂ evs₁ evs₂ en₂ ad₁ ad₂ P.hb P.hs (by rw [callee_sp, callee_sp, tsp]) agL w₁ w₂), ?_⟩
  have u1 := idx_u64 (e := e₁) P.he₁ hk hx₁
  have u2 := idx_u64 (e := e₂) P.he₂ (by rw [P.mm]; exact hk) hx₂
  rw [P.xI_eq, P.lo] at u2
  have hL : LevelLeaf.L (fun p => t₂.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)) = LevelLeaf.L (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)) :=
    Ssz.Proofs.Reference.Frame.levelAt_same (fun i hi => (lv i hi).symm)
  have hI : LevelLeaf.idx (fun p => t₂.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)) = LevelLeaf.idx (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)) := by
    show u64At _ (xI e₁.state) = u64At _ (xI e₁.state); rw [u1, u2]
  have SAt : SlotAgree (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p) a.desc a.node a.slot :=
    ⟨en₁.1.1, en₁.2.1.1, fun p hp => (agL p (Or.inl (Or.inl hp))).symm,
      fun p hp => (agL p (Or.inr (Or.inr (Or.inr hp)))).symm⟩
  obtain ⟨st₁, R₁⟩ := r₁
  obtain ⟨st₂, R₂⟩ := r₂
  unfold LevelLeaf.result at R₁ R₂
  simp only at R₁ R₂
  rw [hL, hI] at R₂
  obtain ⟨-, -, a1, a2, -⟩ := R₁
  obtain ⟨-, -, b1, b2, -⟩ := R₂
  have e64 : u64At (fun p => g₁.mem.read8 p) (a.level + 64) = u64At (fun p => g₂.mem.read8 p) (a.level + 64) ∧
      u64At (fun p => g₁.mem.read8 p) (a.level + 72) = u64At (fun p => g₂.mem.read8 p) (a.level + 72) := by
    by_cases hm : (LevelLeaf.L (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))).mode = modePacked
    · rw [if_pos hm] at a1 a2 b1 b2
      exact ⟨a1.2.trans b1.2.symm, a2.2.trans b2.2.symm⟩
    · rw [if_neg hm] at a1 a2 b1 b2
      have cf : childLevel (LevelLeaf.D (fun p => t₂.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))) (fun p => t₂.mem.read8 p) (LevelLeaf.L (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))) (LevelLeaf.idx (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))) =
          childLevel (LevelLeaf.D (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))) (fun p => t₁.mem.read8 p) (LevelLeaf.L (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))) (LevelLeaf.idx (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state))) :=
        childLevel_frame SAt en₁.2.1 hm en₁.2.2.2.2.2.2.1
      rw [cf] at b1 b2
      exact ⟨a1.2.trans b1.2.symm, a2.2.trans b2.2.symm⟩
  intro i hi
  by_cases h64 : i < 64
  · show g₁.mem.read8 _ = g₂.mem.read8 _
    rw [k₁ i h64, k₂ i h64]; exact lv i hi
  · by_cases h72 : i < 72
    · have := byte_of_u64 (a := a.level + 64) e64.1 (i := i - 64) (by omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
    · have := byte_of_u64 (a := a.level + 72) e64.2 (i := i - 72) (by omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this

end

end Ssz.ARM64.ssz_subtree_root
