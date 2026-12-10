import SszProofs.X86_64.ssz_build_proof.Levels

/-! **The level induction** (continued): label 35 to the end of the pass (`tree_out`), one
level from label 31 (`level_step`), and the induction on the fuel (`levels`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)


theorem proofSpine_zero (D : Descriptor) (m : Bytes) (fuel : Nat) (L : Level) (index lo d : Nat) :
    proofSpine D m fuel L index 0 lo d = .ok [] := by
  rw [proofSpine]

theorem proofSpine_succ (D : Descriptor) (m : Bytes) (fuel : Nat) (L : Level) (index t lo d : Nat) :
    proofSpine D m fuel L index (t + 1) lo d =
      if L.count ≤ lo then .error Status.PATH_PAST_SPINE
      else if idxBit index t = 1 then
        (proofSpine D m fuel L index t (lo + 2 ^ d) (d + 2)).map (subtreeRoot D m (valueFuel D) L lo d :: ·)
      else
        (proofTree D m fuel L index t lo d).map (proofSpineRoot D m L (lo + 2 ^ d) (d + 2) :: ·) := by
  rw [proofSpine]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The spine from label 967: the turns of `proofSpine`. -/
theorem spine_run (hb : Big m a) {P f lv w i : Nat} {s : SlotRef} (hP : P ≤ 1)
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hf : levelsOf (descriptorAt m a.type) i ≤ f) (ih : ∀ f', f = f' + 1 → LevelsAt e m a P f') :
    ∀ n {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : Cpu}, dOf m a - used = n →
      SpIn e m a P lv w i s used acc lw lo d u →
      ∃ tr v n', BPiece e m a u v tr n' ∧
        n' ≤ n * spT m + 175 + progS 12 + 14 * 2 ^ 64 + 5 * index m a +
          (levelsOf (descriptorAt m a.type) i - 1) * lvS m a ∧
        Out e m a P acc v (proofSpine (descriptorAt m a.type) m f (refL m a i s) (index m a) n lo d) := by
  intro n
  induction n with
  | zero =>
    intro used acc lw lo d u hn c
    obtain ⟨t1, v1, n1, p1, n1le, hc⟩ := h.spine_head c
    rw [proofSpine_zero]
    rcases hc with ⟨hu, c1, rip1⟩ | ⟨hlt, -⟩ | ⟨hlt, -⟩
    · refine ⟨_, _, _, p1, by omega, Out.ok' ?_⟩
      rw [List.append_nil]; exact c1.at70 rip1
    · omega
    · omega
  | succ n ihn =>
    intro used acc lw lo d u hn c
    have l12 : levelsOf (descriptorAt m a.type) i ≤ 12 := c.cr.st.lev
    have sm := subS_mono l12
    have pm := progS_mono l12
    have spd : spT m = 60 + subS 12 + progS 12 := rfl
    have sn1 : (n + 1) * spT m = n * spT m + spT m := Nat.succ_mul n (spT m)
    obtain ⟨t1, v1, n1, p1, n1le, hc⟩ := h.spine_head c
    rw [proofSpine_succ]
    rcases hc with ⟨hu, -⟩ | ⟨hlt, hcnt, c1, rip1⟩ | ⟨hlt, hlw, sp, hbit⟩
    · omega
    · have hlo : (refL m a i s).count ≤ lo := by
        rcases c.rel with ⟨h1, -⟩ | ⟨-, h2⟩
        · omega
        · exact h2
      rw [if_pos hlo]
      exact ⟨_, _, _, p1, by omega, Out.past c1.inv (h.Cr_at c1 rip1)⟩
    · have hlo : lw = lo := by
        rcases c.rel with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact h1
        · have := count_lt64 c.cr.st; omega
      rw [if_neg (by omega)]
      rcases hbit with ⟨b1, rip1⟩ | ⟨b0, rip1⟩
      · rw [show dOf m a - used - 1 = n by omega] at b1
        rw [if_pos b1]
        obtain ⟨t2, v2, n2, p2, n2le, sn, rip2⟩ := h.spine_right hb hP hbig sp rip1 hlw
        obtain ⟨t3, v3, n3, p3, n3le, sp3⟩ := h.spine_next hb hbig sn rip2
        obtain ⟨t4, v4, n4, p4, n4le, o4⟩ := ihn (used := used + 1) (by omega) sp3
        exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega, Out.cons o4⟩
      · rw [show dOf m a - used - 1 = n by omega] at b0
        rw [if_neg (by omega)]
        obtain ⟨t2, v2, n2, p2, n2le, a37⟩ := h.spine_left hb hP hbig sp rip1 hlw
        obtain ⟨t3, v3, n3, p3, n3le, a38⟩ := h.tree_run37 hb hP hbig a37
        rw [show dOf m a - (used + 1) = n by omega] at a38 n3le
        obtain ⟨t4, v4, n4, p4, n4le, o4⟩ := h.tree_out38 (f := f) (used := used + 1) hb hbig hf ih (by
          rw [show dOf m a - (used + 1) = n by omega]; exact a38)
        rw [show dOf m a - (used + 1) = n by omega] at o4
        have ts : turnS m a i ≤ spT m := by
          show 41 + subS _ ≤ _
          omega
        have mm : n * turnS m a i ≤ n * spT m := Nat.mul_le_mul_left _ ts
        exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega, Out.cons o4⟩

/-- Label 35 to the end of the pass: the data tree of `proofLevels` (`proofData`). -/
theorem data_out (hb : Big m a) {P f lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hf : levelsOf (descriptorAt m a.type) i ≤ f) (ih : ∀ f', f = f' + 1 → LevelsAt e m a P f')
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 497) :
    ∃ tr v n, BPiece e m a u v tr n ∧
      n ≤ 181 + progS 12 + 14 * 2 ^ 64 + dOf m a * spT m + 5 * index m a +
        (levelsOf (descriptorAt m a.type) i - 1) * lvS m a ∧
      Out e m a P acc v (proofData (descriptorAt m a.type) m f (refL m a i s) (index m a) (dOf m a - used)) := by
  have l12 : levelsOf (descriptorAt m a.type) i ≤ 12 := c.st.lev
  have sm := subS_mono l12
  have spd : spT m = 60 + subS 12 + progS 12 := rfl
  have mm0 : (dOf m a - used) * spT m ≤ dOf m a * spT m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  obtain ⟨t1, v1, n1, p1, n1le, -, hcase⟩ := h.tree_entry35 hb hbig c rip
  rw [proofData]
  rcases hcase with ⟨hne, a37⟩ | ⟨hd, a59⟩
  · rw [if_neg (by unfold depthSpine; exact hne)]
    obtain ⟨t2, v2, n2, p2, n2le, a38⟩ := h.tree_run37 hb hP hbig a37
    obtain ⟨t3, v3, n3, p3, n3le, o3⟩ := h.tree_out38 (f := f) hb hbig hf ih a38
    have ts : turnS m a i ≤ spT m := by
      show 41 + subS _ ≤ _
      omega
    have mm : (dOf m a - used) * turnS m a i ≤ (dOf m a - used) * spT m := Nat.mul_le_mul_left _ ts
    exact ⟨_, _, _, (p1.append p2).append p3, by omega, o3⟩
  · rw [if_pos (by unfold depthSpine; exact hd)]
    obtain ⟨t2, v2, n2, p2, n2le, sp⟩ := h.spine_init hb hbig a59 (by unfold depthSpine; exact hd)
    obtain ⟨t3, v3, n3, p3, n3le, o3⟩ := h.spine_run hb hP hbig hf ih _ rfl sp
    exact ⟨_, _, _, (p1.append p2).append p3, by omega, o3⟩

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
  have pm := progS_mono l12
  have afd : afN = 13 * 2 ^ 64 + 12 := rfl
  have ls : lvS m a = 300 + 28 * 2 ^ 64 + subS 12 + 2 * progS 12 + dOf m a * spT m + 5 * index m a := rfl
  have kk : levelsOf (descriptorAt m a.type) i * lvS m a =
      (levelsOf (descriptorAt m a.type) i - 1) * lvS m a + lvS m a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel lp]
  rw [proofLevels]
  obtain ⟨t1, v1, n1, p1, n1le, c1, hcase⟩ := h.seg31 hu
  rcases hcase with ⟨hd, rip1⟩ | ⟨hd, hmx, rip1⟩ | ⟨hd, hmx, rip1, rcx1⟩
  · rw [if_pos (show dOf m a - used = 0 by omega)]
    refine ⟨_, _, _, p1, by omega, Out.ok' ?_⟩
    rw [List.append_nil]; exact c1.at70 rip1
  · rw [if_neg (show ¬dOf m a - used = 0 by omega), if_neg (fun q => q hmx)]
    obtain ⟨t2, v2, n2, p2, n2le, o2⟩ := h.data_out hb hP hbig hf ih c1 rip1
    exact ⟨_, _, _, p1.append p2, by omega, o2⟩
  · rw [if_neg (show ¬dOf m a - used = 0 by omega), if_pos (show (refL m a i s).mixin ≠ mixinNone from hmx)]
    obtain ⟨t2, v2, n2, p2, n2le, hm⟩ := h.seg_mix hb hP hbig c1 rip1 rcx1 hd hmx
    rcases hm with ⟨b0, rip2, c2⟩ | ⟨b1, hne, a2, i2⟩ | ⟨b1, h0, a2⟩
    · rw [if_neg (by omega), show dOf m a - used - 1 = dOf m a - (used + 1) by omega]
      obtain ⟨t3, v3, n3, p3, n3le, o3⟩ := h.data_out hb hP hbig hf ih c2 rip2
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
