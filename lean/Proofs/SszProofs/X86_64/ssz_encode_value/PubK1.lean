import SszProofs.X86_64.ssz_encode_value.PubTwoDef

/-! The walk state `elemPre` of the composite element loop is the same in both runs.

- `Setup.elemPre_step`: one element appends `cb` of the element's size.
- `Setup.elemPre_size`, `Setup.elemPre_split`: the size of `elemPre k` and its prefix property.
- `Pr.elemPre_eq`: from the walk bytes `W0` (equal in both runs) and the sizes, `elemPre k` of
  run 2 equals that of run 1 for every `k ≤ c`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
set_option maxHeartbeats 4000000

theorem ba_prefix {p q x y : ByteArray} (h : p ++ x = q ++ y) (hs : p.size = q.size) : p = q := by
  have := congrArg ByteArray.data h
  rw [ByteArray.data_append, ByteArray.data_append] at this
  exact ByteArray.ext (Array.append_inj this hs).1

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem elemPre_step {ee c A k : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m a).nodesCount) (hk : k < c) :
    ∃ cb, elemPre (D m a) (cw m a) ee A (k + 1) .empty = elemPre (D m a) (cw m a) ee A k .empty ++ cb ∧
      cb.size = (nodeRec (D m a) ee).sszSize := by
  have pc0 : PCall m a ee (elemSlot (D m a) ee A k) (elemPre (D m a) (cw m a) ee A k .empty) :=
    .elemFixed hbd hes hbk hk
  obtain ⟨cb, ok, hcb0, _, _, _, hfx, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
  have hN := h.allValid
  have hne : (D m a).NoEmptyVector := h.dv.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨nee, hnee⟩ := Ssz.Proofs.Reference.MerkleLinks.node_some _ ee hee
  have hre : nodeRec (D m a) ee = nee := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hnee
  refine ⟨cb, ?_, ?_⟩
  · rw [h.elemPre_succ]; exact hcb0.2.1 _
  · have hes' : nee.sszSize ≠ 0 := by rw [← hre]; exact hes
    have pcs := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot h.entry pc0
    have fs := Ssz.Proofs.Reference.CallSite.EncodeChild.fixed_size hN hne hnee hes' pcs.1.2.1
    rw [hre, ← hcb0.2.2.2]; exact fs

theorem elemPre_size {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m a).nodesCount) :
    ∀ k, k ≤ c → (elemPre (D m a) (cw m a) ee A k .empty).size = k * (nodeRec (D m a) ee).sszSize := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.zero_mul]; rfl
  | succ k ih =>
    intro hk
    obtain ⟨cb, e1, e2⟩ := h.elemPre_step hbd hes hbk hee (by omega : k < c)
    rw [e1, ByteArray.size_append, e2, ih (by omega), Nat.succ_mul]

theorem elemPre_split {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m a).nodesCount) :
    ∀ j k, k + j ≤ c → ∃ X, elemPre (D m a) (cw m a) ee A (k + j) .empty =
      elemPre (D m a) (cw m a) ee A k .empty ++ X := by
  intro j
  induction j with
  | zero => intro k _; exact ⟨.empty, by rw [Nat.add_zero, ByteArray.append_empty]⟩
  | succ j ih =>
    intro k hk
    obtain ⟨X, hX⟩ := ih k (by omega)
    obtain ⟨cb, e1, _⟩ := h.elemPre_step hbd hes hbk hee (by omega : k + j < c)
    refine ⟨X ++ cb, ?_⟩
    show elemPre (D m a) (cw m a) ee A (k + j + 1) .empty = _
    rw [e1, hX]
    apply ByteArray.ext
    simp [ByteArray.data_append, Array.append_assoc]

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- `W0` is the walk state after all `c` elements. -/
theorem Setup.w0_elemPre {e : Env} {m : Bytes} (h : Setup e m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean) :
    W0 m a = elemPre (D m a) (cw m a) ee A c .empty := by
  rw [h.w0_elems hbd, Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp _ hes hk]; rfl

theorem Pr.elemPre_eq (P : Pr e₁ e₂ m₁ m₂ a) {ee c A : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hes : (Ssz.Reference.nodeRec (D m₁ a) ee).sszSize ≠ 0) (hbk : ¬(Ssz.Reference.nodeRec (D m₁ a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m₁ a).nodesCount) {k : Nat} (hk : k ≤ c) :
    elemPre (D m₂ a) (cw m₂ a) ee A k .empty = elemPre (D m₁ a) (cw m₁ a) ee A k .empty := by
  have hbd₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems ee c A := by rw [P.body]; exact hbd
  have hee₂ : ee < (D m₂ a).nodesCount := by rw [P.desc.nodesCount]; exact hee
  have hn : Ssz.Reference.nodeRec (D m₂ a) ee = Ssz.Reference.nodeRec (D m₁ a) ee := P.nodeRec hee
  have hes₂ : (Ssz.Reference.nodeRec (D m₂ a) ee).sszSize ≠ 0 := by rw [hn]; exact hes
  have hk₂ : ¬(Ssz.Reference.nodeRec (D m₂ a) ee).kind ≤ kindBoolean := by rw [hn]; exact hbk
  have W : elemPre (D m₂ a) (cw m₂ a) ee A c .empty = elemPre (D m₁ a) (cw m₁ a) ee A c .empty := by
    rw [← P.h₂.w0_elemPre hbd₂ hes₂ hk₂, ← P.h₁.w0_elemPre hbd hes hbk, P.W0Eq]
  obtain ⟨X₁, h₁⟩ := P.h₁.elemPre_split hbd hes hbk hee (c - k) k (by omega)
  obtain ⟨X₂, h₂⟩ := P.h₂.elemPre_split hbd₂ hes₂ hk₂ hee₂ (c - k) k (by omega)
  rw [Nat.add_sub_cancel' hk] at h₁ h₂
  refine ba_prefix (x := X₂) (y := X₁) (by rw [← h₂, ← h₁]; exact W) ?_
  rw [P.h₂.elemPre_size hbd₂ hes₂ hk₂ hee₂ k hk, P.h₁.elemPre_size hbd hes hbk hee k hk, hn]

theorem Pr.elemSlot_eq (P : Pr e₁ e₂ m₁ m₂ a) {ee : Nat} (hee : ee < (D m₁ a).nodesCount) (A k : Nat) :
    elemSlot (D m₂ a) ee A k = elemSlot (D m₁ a) ee A k := by
  unfold elemSlot; rw [P.nodeRec hee]

end

end Ssz.X86_64.ssz_encode_value
