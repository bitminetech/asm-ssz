import SszProofs.ARM64.ssz_build_proof.PubSpineTurn
import SszProofs.ARM64.ssz_build_proof.PubTreeG

/-! `ssz_build_proof` public trace: the turns on a spine of both runs (`Pr.spine`). -/
namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Ssz.Contract.BuildProof Ssz.Contract.L0 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The spine of a level of both runs. -/
theorem Pr.spine (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0) {P f : Nat}
    (IH : LevelsPair e₁ e₂ m₁ m₂ a P f) :
    ∀ (n : Nat) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {lw lo d : Nat}
      {u₁ u₂ : State},
      SpIn e₁ m₁ a P lv w i s used acc₁ lw lo d u₁ → SpIn e₂ m₂ a P lv w i s used acc₂ lw lo d u₂ →
      dN m₁ a - used = n → levelsOf (descriptorAt m₁ a.type) i ≤ f + 1 → SlotAgree m₁ m₂ a.type i s →
      LvAll lv u₁ u₂ →
      ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ OutPair e₁ e₂ m₁ m₂ a P acc₁ acc₂ g₁ g₂
        (Ssz.Reference.proofSpine (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) n lo d) := by
  intro n
  induction n with
  | zero =>
    intro lv w i s used acc₁ acc₂ lw lo d u₁ u₂ hin₁ hin₂ hn hlev SA lv₀
    rw [Ssz.Reference.proofSpine]
    rcases pr.spineHead h0 SA hin₁ hin₂ lv₀ with ⟨hu, g₁, g₂, tw, c₁, c₂, p₁, p₂⟩ | ⟨hlt, _⟩ | ⟨hlt, _⟩
    · refine ⟨g₁, g₂, tw, ⟨lv, w, i, s, ?_, p₁⟩, ⟨lv, w, i, s, ?_, p₂⟩⟩
      · rw [List.append_nil, ← hu]; exact c₁
      · rw [List.append_nil, dN_same pr, ← hu]; exact c₂
    · omega
    · omega
  | succ n ih =>
    intro lv w i s used acc₁ acc₂ lw lo d u₁ u₂ hin₁ hin₂ hn hlev SA lv₀
    rw [Ssz.Reference.proofSpine]
    rcases pr.spineHead h0 SA hin₁ hin₂ lv₀ with ⟨hu, _⟩ | ⟨hlt, hc, g₁, g₂, tw, C₁, C₂, p₁, p₂⟩ |
      ⟨hlt, hlc, g₁, g₂, tw, M₁, M₂, hb, lu⟩
    · omega
    · rw [if_pos ((spRel_cmp hin₁.rel (count_lt64 hin₁.cr.st)).mp hc)]
      exact ⟨g₁, g₂, tw, C₁, C₂, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, p₁, p₂⟩)))⟩
    · rw [if_neg (fun h' => by have := (spRel_cmp hin₁.rel (count_lt64 hin₁.cr.st)).mpr h'; omega)]
      have live : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k := by
        have cl := count_lt64 hin₁.cr.st
        rcases hin₁.rel with h1 | ⟨h1, h2⟩
        · exact h1
        · omega
      have wLo₁ : g₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw := by
        rw [M₁.mem]; exact hin₁.wLo
      have wLo₂ : g₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw := by
        rw [M₂.mem]; exact hin₂.wLo
      have wD₁ : g₁.mem.read64 (S0 e₁.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d := by
        rw [M₁.mem]; exact hin₁.wD
      have wD₂ : g₂.mem.read64 (S0 e₂.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d := by
        rw [M₂.mem]; exact hin₂.wD
      rw [show dN m₁ a - used - 1 = n by omega] at hb
      rcases hb with ⟨hbit, pc₁, pc₂⟩ | ⟨hbit, pc₁, pc₂⟩
      · rw [if_pos hbit]
        obtain ⟨z₁, z₂, tw2, N₁, N₂, lz⟩ := Pr.spineOne pr big₁ big₂ h0 SA M₁ M₂ pc₁ pc₂ wLo₁ wLo₂ wD₁ wD₂ live
          hin₁.hd lv₀ lu
        obtain ⟨y₁, y₂, tw3, out⟩ := ih N₁ N₂ (by omega) hlev SA lz
        exact ⟨y₁, y₂, (tw.trans tw2).trans tw3, OutPair.prepend (xs := [sibF m₁ a i s lo d]) out⟩
      · rw [if_neg (by omega)]
        obtain ⟨z₁, z₂, tw2, C₁, C₂, q₁, q₂, a₁, a₂, b₁, b₂, lz⟩ := Pr.spineZero pr big₁ big₂ h0 SA M₁ M₂ pc₁ pc₂
          wLo₁ wLo₂ wD₁ wD₂ live hin₁.hd lv₀ lu
        obtain ⟨y₁, y₂, tw3, out⟩ := pr.tree big₁ big₂ h0 (P := P) (f := f) (used := used + 1) IH hlev SA C₁ C₂ q₁ q₂
          a₁ b₁ a₂ b₂ (Or.inr ⟨hin₁.hd, live.2⟩) lz
        rw [show dN m₁ a - (used + 1) = n by omega] at out
        exact ⟨y₁, y₂, (tw.trans tw2).trans tw3,
          OutPair.prepend (xs := [Ssz.Reference.proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (lo + 2 ^ d)
            (d + 2)]) out⟩

end

end Ssz.ARM64.ssz_build_proof
