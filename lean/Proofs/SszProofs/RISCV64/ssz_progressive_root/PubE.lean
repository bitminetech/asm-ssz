import SszProofs.RISCV64.ssz_progressive_root.PubD

/-! `ssz_progressive_root`, the second loop in both runs (`fold2`). -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (spineFold subtreeWith hashPair)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (stArgs)

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

set_option maxHeartbeats 6400000 in
theorem fold2 (T : Two b e₁ e₂ m₁ m₂ a) (hb : 144 ≤ b) {bS : Nat} (hbS : bS + 144 ≤ b)
    (hbh : ssz_hash_pair.bound + 144 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS₁ : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m₁ a.desc) m₁ mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t))
    (eqS₂ : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m₂ a.desc) m₂ mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t))
    (pubS : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m₁ a.desc) m₁ mc →
      PubS bS mc (stArgs a r t)) :
    ∀ j lo d k acc₁ acc₂ u₁ u₂, d = dp m₁ a + 2 * j → AtF b e₁ m₁ a lo d k acc₁ u₁ → AtF b e₂ m₂ a lo d k acc₂ u₂ →
      (∀ p, Within a.level 80 p → u₁.mem.read8 p = u₂.mem.read8 p) →
      ∃ x₁ x₂ n cs, Pr e₁ e₂ u₁ u₂ x₁ x₂ n cs ∧
        AtX b e₁ m₁ a (spineFold (leafF m₁ a) (cnt m₁ a) (dp m₁ a) lo d acc₁) x₁ ∧
        AtX b e₂ m₂ a (spineFold (leafF m₂ a) (cnt m₂ a) (dp m₂ a) lo d acc₂) x₂ ∧
        (∀ p, Within a.level 80 p → x₁.mem.read8 p = x₂.mem.read8 p) := by
  have hdp := T.dp
  have B1 : exitRun_x_A (e := e₂) = exitRun_x_A (e := e₁) := by simp only [exitRun_x_A, T.hB]
  have B2 : nextRun_x_A (e := e₂) = nextRun_x_A (e := e₁) := by simp only [nextRun_x_A, T.hB]
  intro j
  induction j with
  | zero =>
    intro lo d k acc₁ acc₂ u₁ u₂ hd h₁ h₂ hLv
    obtain ⟨v₁, v₂, n, cs, P, h1, h2, lv⟩ := turn2 T hb hbS hbh eqS₁ eqS₂ pubS h₁ h₂ hLv
    obtain ⟨x₁, g₁, -, X₁, y₁⟩ := exitRun_x T.ent₁ T.adm₁ h1 (by omega)
    obtain ⟨x₂, g₂, -, X₂, y₂⟩ := exitRun_x T.ent₂ T.adm₂ h2 (by omega)
    refine ⟨x₁, x₂, _, _, P.trans (Pr.mk' g₁ g₂ B1.symm rfl rfl), ?_, ?_, fun p hp => by rw [y₁, y₂]; exact lv p hp⟩
    · rw [spineFold, if_pos (by omega)]; exact X₁
    · rw [spineFold, if_pos (by omega)]; exact X₂
  | succ j ih =>
    intro lo d k acc₁ acc₂ u₁ u₂ hd h₁ h₂ hLv
    obtain ⟨v₁, v₂, n, cs, P, h1, h2, lv⟩ := turn2 T hb hbS hbh eqS₁ eqS₂ pubS h₁ h₂ hLv
    obtain ⟨w₁, g₁, -, W₁, m1⟩ := nextRun_x T.ent₁ T.adm₁ h₁.inv (by omega) h1 rfl
    obtain ⟨w₂, g₂, -, W₂, m2⟩ := nextRun_x T.ent₂ T.adm₂ h₂.inv (by omega) h2 rfl
    obtain ⟨x₁, x₂, n', cs', Q, X₁, X₂, lvx⟩ := ih _ _ _ _ _ w₁ w₂ (by omega) W₁ W₂
      (fun p hp => by rw [m1, m2]; exact lv p hp)
    refine ⟨x₁, x₂, _, _, (P.trans (Pr.mk' g₁ g₂ B2.symm rfl rfl)).trans Q, ?_, ?_, lvx⟩
    · rw [spineFold, if_neg (by omega)]; exact X₁
    · rw [spineFold, if_neg (by omega)]; exact X₂

end

end Ssz.RISCV64.ssz_progressive_root
