import SszProofs.ARM64.ssz_hash_tree_root.PTSub.PubTwo
/-!
`leaf_two`: one leaf call in both runs of `ssz_subtree_root`. The two call memories agree
on the callee's `RdLn` (`rdL_two`), so the walks have `SameEv` by the induction
hypothesis; the `level` bytes stay equal (bytes 0..64 are kept, the walk fields are
`childLevel` of agreeing memories).
-/

namespace Ssz.ARM64.ssz_subtree_root.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
  Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args}

/-- The two leaf call memories agree on the callee's `RdLn`. -/
theorem rdL_two (P : P2 e₁ e₂ m₁ m₂ a) {t₁ t₂ : State} {k : Nat} (hk : k < mm m₁ a)
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) t₁)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) t₂)
    (hx₁ : t₁.mem.read64 (S0 e₁.state + 96#64) = BitVec.ofNat 64 (lo m₁ a + k))
    (hx₂ : t₂.mem.read64 (S0 e₂.state + 96#64) = BitVec.ofNat 64 (lo m₂ a + k))
    (lv : LvEq a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p)) :
    ∀ p, RdLn (fun p => t₁.mem.read8 p) (SubtreeCall.leafArgs m₁ a (xI e₁.state)) p →
      t₁.mem.read8 p = t₂.mem.read8 p := by
  have l1 := l0_of P.he₁ P.A₁ c₁
  have l2 := l0_of P.he₂ P.A₂ c₂
  have hv := P.he₁.1.1
  have hv2 := P.he₂.1.1
  have SA1 : SlotAgree m₁ (fun p => t₁.mem.read8 p) a.desc a.node a.slot :=
    ⟨hv, P.he₁.2.1.1, l1.desc, span_of P.he₁ P.A₁ c₁⟩
  have SA2 : SlotAgree m₂ (fun p => t₂.mem.read8 p) a.desc a.node a.slot :=
    ⟨hv2, P.he₂.2.1.1, l2.desc, span_of P.he₂ P.A₂ c₂⟩
  have SA12 : SlotAgree m₁ m₂ a.desc a.node a.slot :=
    ⟨hv, P.he₁.2.1.1, P.desc, P.agS.mono fun _ hp => Or.inr (Or.inr (Or.inr hp))⟩
  have span1 := SA1.slotSame.span
  have span2 := SA2.slotSame.span
  have span12 := SA12.slotSame.span
  have u1 := idx_u64 (e := e₁) P.he₁ hk hx₁
  have u2 := idx_u64 (e := e₂) P.he₂ (by rw [P.mm]; exact hk) hx₂
  rw [P.xI_eq, P.lo] at u2
  intro p hp
  rcases hp with h | h | h | h
  · have h1 : pubSh m₁ a.ctx a.desc p := by rw [← pub_eq_l0_narrow hv l1]; exact h
    have h2 : pubSh m₂ a.ctx a.desc p := by rw [pub_eq_l0_narrow hv P.l0]; exact h1
    exact (pub_val_l0_narrow l1 h1).trans ((P.ag p (Or.inl h1)).trans (pub_val_l0_narrow l2 h2).symm)
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    exact lv i hi
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    exact byte_of_u64 (m₁ := fun p => t₁.mem.read8 p) (m₂ := fun p => t₂.mem.read8 p) (by show u64At _ (xI e₁.state) = u64At _ (xI e₁.state); rw [u1, u2]) hi
  · have h1 : slotSpan (SubtreeRoot.D m₁ a) m₁ a.node a.slot p := by
      have h' : slotSpan (descriptorAt (fun p => t₁.mem.read8 p) a.desc) (fun p => t₁.mem.read8 p) a.node a.slot p := h
      rw [span1] at h'; exact h'
    have h2 : slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot p := by rw [span12]; exact h1
    exact (span_of P.he₁ P.A₁ c₁ p h1).trans ((P.ag p (Or.inr (Or.inr (Or.inr h1)))).trans
      (span_of P.he₂ P.A₂ c₂ p h2).symm)

end

end Ssz.ARM64.ssz_subtree_root.T