import SszProofs.ARM64.ssz_build_proof.LevelsT
import SszProofs.ARM64.ssz_build_proof.SpineTurn

/-!
`ssz_build_proof`: the spine of a level. `spine_goal`: from label 41 (4132) with `n` bits left, a
pass reaches what `proofSpine` gives (`Goal`), given the induction hypothesis for the child
levels. The frame word `lw` of `lo` is `2 ^ 64 - 1` after a right turn at depth 64 (`SpRel`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.L0 Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem spRel_cmp {count lw lo d : Nat} (h : SpRel count lw lo d) (hc : count < 2 ^ 64) : count ≤ lw ↔ count ≤ lo := by
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rw [h1]
  · constructor <;> intro _ <;> omega

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The spine of a level from label 41. -/
theorem spine_goal (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P f : Nat}
    (IH : ∀ lv w i s used acc t, At31 e m a P lv w i s used acc t →
      levelsOf (descriptorAt m a.type) i ≤ f →
      Goal e m a P (f * levelB) t acc
        (Ssz.Reference.proofLevels (descriptorAt m a.type) m f (refL m a i s) (index m a) (dN m a - used))) :
    ∀ (n : Nat) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : State},
      SpIn e m a P lv w i s used acc lw lo d u → dN m a - used = n →
      levelsOf (descriptorAt m a.type) i ≤ f + 1 →
      Goal e m a P (n * spIter + 8 + treeB + f * levelB) u acc
        (Ssz.Reference.proofSpine (descriptorAt m a.type) m (f + 1) (refL m a i s) (index m a) n lo d)
  | 0, lv, w, i, s, used, acc, lw, lo, d, u, hin, hn, hlev => by
    rw [Ssz.Reference.proofSpine]
    rcases spine_head he A h0 hin with ⟨hu, g, p, c, pc⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
    · rw [hu] at c
      exact (Goal.ok (nodes := []) p (by rw [List.append_nil]; exact c) pc).mono (by omega)
    · omega
    · omega
  | n + 1, lv, w, i, s, used, acc, lw, lo, d, u, hin, hn, hlev => by
    rw [Ssz.Reference.proofSpine]
    rcases spine_head he A h0 hin with ⟨hu, _, _⟩ | ⟨hlt, hc, g, p, cg, pc⟩ | ⟨hlt, hlc, g, p, sm, hb⟩
    · omega
    · rw [if_pos ((spRel_cmp hin.rel (count_lt64 hin.cr.st)).mp hc)]
      exact (Goal.err p cg (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, pc⟩))))).mono (by omega)
    · rw [if_neg (fun h' => by have := (spRel_cmp hin.rel (count_lt64 hin.cr.st)).mpr h'; omega)]
      have live : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = Ssz.Reference.spineLo k := by
        have cl := count_lt64 hin.cr.st
        rcases hin.rel with h1 | ⟨h1, h2⟩
        · exact h1
        · omega
      have wLo : g.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 lw := by rw [sm.mem]; exact hin.wLo
      have wD : g.mem.read64 (S0 e.state + BitVec.ofNat 64 200) = BitVec.ofNat 64 d := by rw [sm.mem]; exact hin.wD
      rw [show dN m a - used - 1 = n by omega] at hb
      rcases hb with ⟨hbit, pc1⟩ | ⟨hbit, pc1⟩
      · rw [if_pos hbit]
        obtain ⟨g2, p2, hg2⟩ := spine_one he A big b8 h0 sm pc1 wLo wD live hin.hd
        have ih := spine_goal he A big b8 h0 IH n hg2 (by omega) hlev
        have := Goal.mapL (xs := [sibF m a i s lo d]) ih
        exact (this.pre (p.trans p2)).mono (by
          unfold spIter; generalize subB = s1 at *; generalize progB = p1 at *; rw [Nat.add_mul, Nat.one_mul]; omega)
      · rw [if_neg (by omega)]
        obtain ⟨g2, p2, c2, pc2, w2, w3⟩ := spine_zero he A big b8 h0 sm pc1 wLo wD live hin.hd
        have tg := tree_goal he A big b8 h0 IH c2 pc2 w2 w3 (Or.inr ⟨hin.hd, live.2⟩) hlev
        have := Goal.mapL (xs := [Ssz.Reference.proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2)])
          (by rw [show dN m a - (used + 1) = n by omega] at tg; exact tg)
        exact (this.pre (p.trans p2)).mono (by
          unfold spIter; generalize subB = s1 at *; generalize progB = p1 at *; rw [Nat.add_mul, Nat.one_mul]; omega)

end

end Ssz.ARM64.ssz_build_proof
