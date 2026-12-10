import SszProofs.RISCV64.ssz_build_proof.PubTree2

/-! `ssz_build_proof` public trace, level induction: the whole tree loop for two runs (`Pr.treeRun`, by
induction on `depth - step`): one access list, the same `step` and `q`, the `Level` bytes kept equal. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.Proofs.Reference.Frame (SlotAgree)

local notation "ofN" => BitVec.ofNat 64

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The tree loop in both runs.** -/
theorem Pr.treeRun (hsf : SubFin) (hbig : ¬scr m₁ a < nScr m₁ a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc₁ acc₂ : List ByteArray} {base TD T : Nat} (hag : SlotAgree m₁ m₂ a.type i s) :
    ∀ k step q nodes₁ nodes₂ u₁ u₂, TD - step = k →
      At36 bound e₁ m₁ a P lv w i s used0 acc₁ base TD T step q nodes₁ u₁ →
      At36 bound e₂ m₂ a P lv w i s used0 acc₂ base TD T step q nodes₂ u₂ → LvB lv u₁ u₂ →
      ∃ t₁ t₂ A n cs step' q' nodes₁' nodes₂', SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs ∧
        At38 bound e₁ m₁ a P lv w i s used0 acc₁ base TD T step' q' nodes₁' t₁ ∧
        At38 bound e₂ m₂ a P lv w i s used0 acc₂ base TD T step' q' nodes₂' t₂ ∧ LvB lv t₁ t₂ := by
  have hs₁ : 144 ≤ scr m₁ a := by have := big_scr pr.ent₁.1.1 hbig; omega
  intro k
  induction k with
  | zero =>
    intro step q nodes₁ nodes₂ u₁ u₂ hk h₁ h₂ lvb
    obtain ⟨t₁, t₂, A, n, S, -, A₁, A₂, lv⟩ := pr.treeExit hs₁ h₁ h₂ (by omega) lvb
    exact ⟨t₁, t₂, _, _, _, step, q, nodes₁, nodes₂, S, A₁, A₂, lv⟩
  | succ k ih =>
    intro step q nodes₁ nodes₂ u₁ u₂ hk h₁ h₂ lvb
    by_cases hc : step < T ∧ step < TD
    · have hP := h₁.cr.p01
      by_cases hP0 : P = 0
      · subst hP0
        obtain ⟨t₁, t₂, A, S, A₁, A₂, lv⟩ := pr.turn0 hs₁ hag h₁ h₂ hc.1 hc.2 lvb
        obtain ⟨r₁, r₂, A', n', cs', st', q', nd₁, nd₂, S', B₁, B₂, lv'⟩ := ih _ _ _ _ t₁ t₂ (by omega) A₁ A₂ lv
        exact ⟨r₁, r₂, _, _, _, st', q', nd₁, nd₂, S.trans S', B₁, B₂, lv'⟩
      · have hP1 : P = 1 := by omega
        subst hP1
        by_cases hcc : sibLo m₁ a base TD T step q < 2 ^ 64
        · obtain ⟨t₁, t₂, A, n, cs, S, A₁, A₂, lv⟩ := pr.turn1n hsf hbig hag h₁ h₂ hc.1 hc.2 hcc lvb
          obtain ⟨r₁, r₂, A', n', cs', st', q', nd₁, nd₂, S', B₁, B₂, lv'⟩ := ih _ _ _ _ t₁ t₂ (by omega) A₁ A₂ lv
          exact ⟨r₁, r₂, _, _, _, st', q', nd₁, nd₂, S.trans S', B₁, B₂, lv'⟩
        · obtain ⟨t₁, t₂, A, n, cs, S, A₁, A₂, lv⟩ := pr.turn1c hbig hag h₁ h₂ hc.1 hc.2 hcc lvb
          obtain ⟨r₁, r₂, A', n', cs', st', q', nd₁, nd₂, S', B₁, B₂, lv'⟩ := ih _ _ _ _ t₁ t₂ (by omega) A₁ A₂ lv
          exact ⟨r₁, r₂, _, _, _, st', q', nd₁, nd₂, S.trans S', B₁, B₂, lv'⟩
    · obtain ⟨t₁, t₂, A, n, S, -, A₁, A₂, lv⟩ := pr.treeExit hs₁ h₁ h₂ hc lvb
      exact ⟨t₁, t₂, _, _, _, step, q, nodes₁, nodes₂, S, A₁, A₂, lv⟩

end

end Ssz.RISCV64.ssz_build_proof
