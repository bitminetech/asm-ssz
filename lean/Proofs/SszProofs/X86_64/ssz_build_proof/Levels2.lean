import SszProofs.X86_64.ssz_build_proof.Levels

/-! **The level induction** (continued): label 35 to the end of the pass (`tree_out`), one
level from label 31 (`level_step`), and the induction on the fuel (`levels`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 35 to the end of the pass: the tree part of `proofLevels`. -/
theorem tree_out (hb : Big m a) {P f lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hf : levelsOf (descriptorAt m a.type) i ≤ f) (ih : ∀ f', f = f' + 1 → LevelsAt e m a P f')
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 443) :
    ∃ tr v n, BPiece e m a u v tr n ∧
      n ≤ 143 + dOf m a * (36 + subS 12) + 5 * index m a + (levelsOf (descriptorAt m a.type) i - 1) * lvS m a ∧
      Out e m a P acc v
        (BuildProofWalk.treePart (descriptorAt m a.type) m f (refL m a i s) (index m a) (dOf m a - used)) := by
  obtain ⟨t1, v1, n1, p1, n1le, a1⟩ := h.tree_run hb hP hbig c rip
  obtain ⟨t2, v2, n2, p2, n2le, o2⟩ := h.leaf_out hb hbig hf ih a1
  have l12 : levelsOf (descriptorAt m a.type) i ≤ 12 := c.st.lev
  have ts : turnS m a i ≤ 36 + subS 12 := by
    show 36 + subS _ ≤ 36 + subS 12
    have := subS_mono l12; omega
  have mm : (dOf m a - used) * turnS m a i ≤ dOf m a * (36 + subS 12) := Nat.mul_le_mul (Nat.sub_le _ _) ts
  exact ⟨_, _, _, p1.append p2, by omega, o2⟩

/-- One level from label 31, with the levels below it. -/
theorem level_step (hb : Big m a) {P f : Nat} (hP : P ≤ 1)
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (ih : ∀ f', f = f' + 1 → LevelsAt e m a P f') : LevelsAt e m a P f := by
  unfold LevelsAt
  intro lv w i s used acc u hf hu
  have hv := h.entry.1.1
  have lp := CallSite.Bounds.levelsOf_pos hv hu.st.level
  have l12 : levelsOf (descriptorAt m a.type) i ≤ 12 := hu.st.lev
  have sm := subS_mono l12
  have ls : lvS m a = 200 + subS 12 + dOf m a * (36 + subS 12) + 5 * index m a := rfl
  have kk : levelsOf (descriptorAt m a.type) i * lvS m a =
      (levelsOf (descriptorAt m a.type) i - 1) * lvS m a + lvS m a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel lp]
  rw [BuildProofWalk.proofLevels_unfold]
  obtain ⟨t1, v1, n1, p1, n1le, c1, hcase⟩ := h.seg31 hu
  rcases hcase with ⟨hd, rip1⟩ | ⟨hd, hmx, rip1⟩ | ⟨hd, hmx, rip1, rcx1⟩
  · rw [if_pos (show dOf m a - used = 0 by omega)]
    refine ⟨_, _, _, p1, by omega, Out.ok' ?_⟩
    rw [List.append_nil]; exact c1.at70 rip1
  · rw [if_neg (show ¬dOf m a - used = 0 by omega), if_neg (fun q => q hmx)]
    obtain ⟨t2, v2, n2, p2, n2le, o2⟩ := h.tree_out hb hP hbig hf ih c1 rip1
    exact ⟨_, _, _, p1.append p2, by omega, o2⟩
  · rw [if_neg (show ¬dOf m a - used = 0 by omega), if_pos hmx]
    obtain ⟨t2, v2, n2, p2, n2le, hm⟩ := h.seg_mix hb hP hbig c1 rip1 rcx1 hd
    rcases hm with ⟨b0, rip2, c2⟩ | ⟨b1, hne, a2, i2⟩ | ⟨b1, h0, a2⟩
    · rw [if_neg (by omega), show dOf m a - used - 1 = dOf m a - (used + 1) by omega]
      obtain ⟨t3, v3, n3, p3, n3le, o3⟩ := h.tree_out hb hP hbig hf ih c2 rip2
      exact ⟨_, _, _, (p1.append p2).append p3, by omega, Out.cons o3⟩
    · rw [if_pos b1, if_pos hne]
      exact ⟨_, _, _, p1.append p2, by omega, Out.mixin i2 a2⟩
    · rw [if_pos b1, if_neg (fun q => q h0)]
      exact ⟨_, _, _, p1.append p2, by omega, Out.ok' a2⟩

/-- **The level induction**: the pass from every level of at most `f` nesting levels. -/
theorem levels (hb : Big m a) {P : Nat} (hP : P ≤ 1)
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch) : ∀ f, LevelsAt e m a P f := by
  intro f
  induction f with
  | zero => exact h.level_step hb hP hbig (fun f' h' => absurd h' (by omega))
  | succ f ih => exact h.level_step hb hP hbig (fun f' h' => by obtain rfl : f = f' := (by omega); exact ih)

end Setup

end Ssz.X86_64.ssz_build_proof
