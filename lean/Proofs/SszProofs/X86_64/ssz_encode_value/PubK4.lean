import SszProofs.X86_64.ssz_encode_value.PubK3

/-! `TwoElemLoop`: the whole loop of composite elements in both runs, by induction on the
elements left (`two_iter` for each turn, `TwoElemExit` at turn `c`). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
set_option maxHeartbeats 4000000

theorem two_elem_loop (hc : TwoCall) (hx : TwoElemExit) : TwoElemLoop := by
  intro e₁ e₂ m₁ m₂ a P ihp ee c A hbd hes hbk hee hfit
  suffices H : ∀ (r k : Nat) (u₁ u₂ : Cpu), c - k = r → LoopE e₁ m₁ a u₁ ee c A k → LoopE e₂ m₂ a u₂ ee c A k →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
        Done e₁ m₁ a t₁ (elemPre (D m₁ a) (cw m₁ a) ee A c .empty) ∧
        Done e₂ m₂ a t₂ (elemPre (D m₂ a) (cw m₂ a) ee A c .empty) by
    intro k u₁ u₂ L₁ L₂
    exact H (c - k) k u₁ u₂ rfl L₁ L₂
  intro r
  induction r with
  | zero =>
    intro k u₁ u₂ hr L₁ L₂
    have hkc : k = c := by have := L₁.hk; omega
    subst hkc
    exact hx e₁ e₂ m₁ m₂ a P ee k A u₁ u₂ L₁ L₂
  | succ r ih =>
    intro k u₁ u₂ hr L₁ L₂
    have hk : k < c := by omega
    obtain ⟨t₁, t₂, T, N₁, N₂⟩ := two_iter hc P ihp hbd hes hbk hee hfit hk L₁ L₂
    obtain ⟨y₁, y₂, T', d₁, d₂⟩ := ih (k + 1) t₁ t₂ (by omega) N₁ N₂
    exact ⟨y₁, y₂, T.append T', d₁, d₂⟩

end Ssz.X86_64.ssz_encode_value
