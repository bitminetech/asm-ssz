import SszProofs.ARM64.ssz_build_proof.PubTree2
import SszProofs.ARM64.ssz_build_proof.Tree3

/-!
`ssz_build_proof` public trace: one turn down the tree in both runs (`Pr.treeStep`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem qNext_two (pr : Pr e₁ e₂ m₁ m₂ a) (T step q : Nat) : qNext m₂ a T step q = qNext m₁ a T step q := by
  unfold qNext; rw [index_same pr.he₁ pr.ag]

theorem sibF_two {i : Nat} {s : SlotRef} (SA : SlotAgree m₁ m₂ a.type i s) : sibF m₂ a i s = sibF m₁ a i s :=
  funext fun x => funext fun y => sibRoot_two SA x y

/-- One turn down the tree of both runs. -/
theorem Pr.treeStep (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc0₁ acc0₂ : List ByteArray} {TD base T step q : Nat}
    {accT₁ accT₂ : List ByteArray} {t₁ t₂ : State} (SA : SlotAgree m₁ m₂ a.type i s)
    (h₁ : At36 e₁ m₁ a P lv w i s used0 acc0₁ TD base T step q accT₁ t₁)
    (h₂ : At36 e₂ m₂ a P lv w i s used0 acc0₂ TD base T step q accT₂ t₂)
    (hs : step < T ∧ step < TD) (lv₀ : LvAll lv t₁ t₂) :
    ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
      At36 e₁ m₁ a P lv w i s used0 acc0₁ TD base T (step + 1) (qNext m₁ a T step q)
        (accT₁ ++ [sibF m₁ a i s (base + ((qNext m₁ a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) g₁ ∧
      At36 e₂ m₂ a P lv w i s used0 acc0₂ TD base T (step + 1) (qNext m₁ a T step q)
        (accT₂ ++ [sibF m₁ a i s (base + ((qNext m₁ a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) g₂ ∧
      LvAll lv g₁ g₂ := by
  have V := pr.vals
  have h0₂ : index m₂ a ≠ 0 := by rw [index_same pr.he₁ pr.ag]; exact h0
  have hq := qNext_two pr T step q
  have hsf := sibF_two SA
  have L0 : ts0Tr e₂.base e₂.state = ts0Tr e₁.base e₁.state := by unfold ts0Tr; rw [V.base, V.S0]
  have LA : tsATr e₂.base e₂.state = tsATr e₁.base e₁.state := by unfold tsATr; rw [L0, V.base, V.S0]
  have L1 : ts1Tr e₂.base e₂.state = ts1Tr e₁.base e₁.state := by unfold ts1Tr; rw [LA, V.base, V.S0]
  have bn : brNode m₂ a (used0 + step) = brNode m₁ a (used0 + step) := by unfold brNode; rw [dN_same pr]
  have LZ : tsZTr e₂.base e₂.state a.scratch (TD - (step + 1)) (brNode m₂ a (used0 + step)) =
      tsZTr e₁.base e₁.state a.scratch (TD - (step + 1)) (brNode m₁ a (used0 + step)) := by
    unfold tsZTr zeroTr; rw [LA, bn, V.base, V.S0]
  have pre₁ := tree_step_pre pr.he₁ pr.A₁ big₁ pr.b8₁ h0 h₁ hs
  have pre₂ := tree_step_pre pr.he₂ pr.A₂ big₂ pr.b8₂ h0₂ h₂ hs
  rcases pre₁ with ⟨hP₁, g₁, q₁, A₁, l₁⟩ | ⟨hP₁, hc₁, u15₁, u30₁, q₁, at₁, pc₁, lv15₁, M₁⟩ | ⟨hP₁, hc₁, g₁, q₁, A₁, l₁⟩ <;>
    rcases pre₂ with ⟨hP₂, g₂, q₂, A₂, l₂⟩ | ⟨hP₂, hc₂, u15₂, u30₂, q₂, at₂, pc₂, lv15₂, M₂⟩ | ⟨hP₂, hc₂, g₂, q₂, A₂, l₂⟩
  · rw [L0] at q₂
    rw [hsf, hq] at A₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, A₁, A₂, lv₀.step l₁ l₂⟩
  · omega
  · omega
  · omega
  · subst hP₁
    rw [L1] at q₂
    rw [hq] at at₂
    obtain ⟨f₁, f₂, tw, C₁, C₂, fp₁, fp₂, lvf, fk₁, fk₂⟩ := Pr.callSub_raw pr big₁ big₂ (j := 3976) (by decide) i3976
      (by decide) at₁ at₂ pc₁ pc₂ (lv₀.step lv15₁ lv15₂)
    obtain ⟨k₁, s₁, B₁, l₁⟩ := tree_step_post pr.he₁ pr.A₁ h₁ hs M₁ C₁ fp₁ fk₁
    obtain ⟨k₂, s₂, B₂, l₂⟩ := tree_step_post pr.he₂ pr.A₂ h₂ hs M₂ (by rw [hq]; exact C₂) fp₂ fk₂
    have L2 : [pev e₂.base 3980 (S0 e₂.state)] = [pev e₁.base 3980 (S0 e₁.state)] := by rw [V.base, V.S0]
    rw [L2] at s₂
    rw [hsf, hq] at B₂
    exact ⟨k₁, k₂, (Two.of_eq q₁ q₂).trans (tw.trans (Two.of_eq s₁ s₂)), B₁, B₂, lvf.step l₁ l₂⟩
  · exfalso; rw [hq] at hc₂; exact hc₂ hc₁
  · omega
  · exfalso; rw [hq] at hc₂; exact hc₁ hc₂
  · subst hP₁
    rw [LZ] at q₂
    rw [hsf, hq] at A₂
    exact ⟨g₁, g₂, Two.of_eq q₁ q₂, A₁, A₂, lv₀.step l₁ l₂⟩

end

end Ssz.ARM64.ssz_build_proof
