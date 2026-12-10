import SszProofs.X86_64.ssz_build_proof.PubSpine4
import SszProofs.X86_64.ssz_build_proof.PubOut2
import SszProofs.X86_64.ssz_build_proof.Levels2
import SszProofs.X86_64.ssz_build_proof.PubTrace

/-! The level loop of both runs (`Pr.levels`) and `ssz_build_proof.publicTrace`: the spine
(`Pr.spine_run`), the data part of a level (`Pr.data_out`), one level (`Pr.level_step`) and the
induction on the fuel. -/
namespace Ssz.X86_64.ssz_build_proof

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The spine of a level in both runs. -/
theorem Pr.spine_run {P f lv w i : Nat} {s : SlotRef} (hP : P ≤ 1) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (hf : levelsOf (descriptorAt m₁ a.type) i ≤ f)
    (ih : ∀ f', f = f' + 1 → LevelsPair e₁ e₂ m₁ m₂ a P f') :
    ∀ n {used : Nat} {acc₁ acc₂ : List ByteArray} {lw lo d : Nat} {u₁ u₂ : Cpu}, dOf m₁ a - used = n →
      SpIn e₁ m₁ a P lv w i s used acc₁ lw lo d u₁ → SpIn e₂ m₂ a P lv w i s used acc₂ lw lo d u₂ →
      LvB lv u₁ u₂ →
      ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
        OutP e₁ e₂ m₁ m₂ a P acc₁ acc₂ v₁ v₂
          (proofSpine (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) n lo d) := by
  intro n
  induction n with
  | zero =>
    intro used acc₁ acc₂ lw lo d u₁ u₂ hn c₁ c₂ lvb
    obtain ⟨v₁, v₂, T1, lv1, hc⟩ := pr.spine_head sa lvb c₁ c₂
    rw [proofSpine_zero]
    rcases hc with ⟨hu, x₁, r₁, x₂, r₂⟩ | ⟨hlt, -⟩ | ⟨hlt, -⟩
    · exact ⟨v₁, v₂, T1, Out.ok' (by rw [List.append_nil]; exact x₁.at70 r₁),
        Out.ok' (by rw [List.append_nil]; exact x₂.at70 r₂), trivial⟩
    · omega
    · omega
  | succ n ihn =>
    intro used acc₁ acc₂ lw lo d u₁ u₂ hn c₁ c₂ lvb
    obtain ⟨v₁, v₂, T1, lv1, hc⟩ := pr.spine_head sa lvb c₁ c₂
    rw [proofSpine_succ]
    rcases hc with ⟨hu, -⟩ | ⟨hlt, hcnt, x₁, r₁, x₂, r₂⟩ | ⟨hlt, hlw, sp₁, sp₂, hbit⟩
    · omega
    · have hlo : (refL m₁ a i s).count ≤ lo := by
        rcases c₁.rel with ⟨h1, -⟩ | ⟨-, h2⟩
        · omega
        · exact h2
      rw [if_pos hlo]
      exact ⟨v₁, v₂, T1, Out.past x₁.inv (pr.h₁.Cr_at x₁ r₁), Out.past x₂.inv (pr.h₂.Cr_at x₂ r₂),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨pr.h₁.Cr_at x₁ r₁, pr.h₂.Cr_at x₂ r₂⟩)))⟩
    · have hlo : lw = lo := by
        rcases c₁.rel with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact h1
        · have := count_lt64 c₁.cr.st; omega
      rw [if_neg (by omega)]
      rcases hbit with ⟨b1, r₁, r₂⟩ | ⟨b0, r₁, r₂⟩
      · rw [show dOf m₁ a - used - 1 = n by omega] at b1
        rw [if_pos b1]
        obtain ⟨w₁, w₂, T2, lv2, sn₁, sn₂, rs₁, rs₂⟩ := pr.spine_right hb₁ hb₂ hP hbig₁ hbig₂ sa lv1 sp₁ sp₂ r₁ r₂ hlw
        obtain ⟨x₁, x₂, T3, lv3, nx₁, nx₂⟩ := pr.spine_next hb₁ hb₂ hbig₁ hbig₂ lv2 sn₁ sn₂ rs₁ rs₂
        obtain ⟨y₁, y₂, T4, o⟩ := ihn (used := used + 1) (by omega) nx₁ nx₂ lv3
        exact ⟨y₁, y₂, ((T1.append T2).append T3).append T4, OutP.cons o⟩
      · rw [show dOf m₁ a - used - 1 = n by omega] at b0
        rw [if_neg (by omega)]
        obtain ⟨w₁, w₂, T2, lv2, a₁, a₂⟩ := pr.spine_left hb₁ hb₂ hP hbig₁ hbig₂ sa lv1 sp₁ sp₂ r₁ r₂ hlw
        obtain ⟨x₁, x₂, T3, t₁, t₂, lv3⟩ := pr.tree_run37 hb₁ hb₂ hP hbig₁ hbig₂ sa a₁ a₂ lv2
        rw [show dOf m₁ a - (used + 1) = n by omega] at t₁ t₂
        obtain ⟨y₁, y₂, T4, o⟩ := pr.tree_out38 (f := f) (used := used + 1) hP hb₁ hb₂ hbig₁ hbig₂ sa hf ih
          (by rw [show dOf m₁ a - (used + 1) = n by omega]; exact t₁)
          (by rw [show dOf m₁ a - (used + 1) = n by omega]; exact t₂) lv3
        rw [show dOf m₁ a - (used + 1) = n by omega] at o
        exact ⟨y₁, y₂, ((T1.append T2).append T3).append T4, OutP.cons o⟩

/-- The data part of a level (label 35 to the end of the pass) in both runs. -/
theorem Pr.data_out {P f lv w i used : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (hP : P ≤ 1) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (hf : levelsOf (descriptorAt m₁ a.type) i ≤ f)
    (ih : ∀ f', f = f' + 1 → LevelsPair e₁ e₂ m₁ m₂ a P f')
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂) (lvb : LvB lv u₁ u₂)
    (rip₁ : u₁.rip = pcAt e₁.link 497) (rip₂ : u₂.rip = pcAt e₂.link 497) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      OutP e₁ e₂ m₁ m₂ a P acc₁ acc₂ v₁ v₂
        (proofData (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dOf m₁ a - used)) := by
  obtain ⟨x₁, x₂, T1, K₁, K₂, hcase⟩ := pr.tree_entry35 hb₁ hb₂ sa hbig₁ hbig₂ c₁ c₂ rip₁ rip₂
  have lv1 := lvb.keep K₁ K₂
  rw [proofData]
  rcases hcase with ⟨hne, a₁, a₂⟩ | ⟨hd, a₁, a₂⟩
  · rw [if_neg (by unfold depthSpine; exact hne)]
    obtain ⟨y₁, y₂, T2, t₁, t₂, lv2⟩ := pr.tree_run37 hb₁ hb₂ hP hbig₁ hbig₂ sa a₁ a₂ lv1
    obtain ⟨z₁, z₂, T3, o⟩ := pr.tree_out38 (f := f) hP hb₁ hb₂ hbig₁ hbig₂ sa hf ih t₁ t₂ lv2
    exact ⟨z₁, z₂, (T1.append T2).append T3, o⟩
  · rw [if_pos (by unfold depthSpine; exact hd)]
    obtain ⟨y₁, y₂, T2, lv2, s₁, s₂⟩ := pr.spine_init hb₁ hb₂ hbig₁ hbig₂ sa lv1 a₁ a₂ (by unfold depthSpine; exact hd)
    obtain ⟨z₁, z₂, T3, o⟩ := pr.spine_run hP hb₁ hb₂ hbig₁ hbig₂ sa hf ih _ rfl s₁ s₂ lv2
    exact ⟨z₁, z₂, (T1.append T2).append T3, o⟩

/-- One level of a pass in both runs. -/
theorem Pr.level_step {P f : Nat} (ih : ∀ f', f = f' + 1 → LevelsPair e₁ e₂ m₁ m₂ a P f') :
    LevelsPair e₁ e₂ m₁ m₂ a P f := by
  intro lv w i s used acc₁ acc₂ u₁ u₂ hf sa hb₁ hb₂ hP hbig₁ hbig₂ at₁ at₂ lvb
  have rl := pr.refL_same sa
  rw [proofLevels]
  obtain ⟨v₁, v₂, T1, c₁, c₂, lv1, hcase⟩ := pr.seg31 sa at₁ at₂ lvb
  rcases hcase with ⟨hd, r₁, r₂⟩ | ⟨hd, hmx, r₁, r₂⟩ | ⟨hd, hmx, r₁, r₂, rc₁, rc₂⟩
  · rw [if_pos (show dOf m₁ a - used = 0 by omega)]
    exact ⟨v₁, v₂, T1, Out.ok' (by rw [List.append_nil]; exact c₁.at70 r₁),
      Out.ok' (by rw [List.append_nil]; exact c₂.at70 r₂), trivial⟩
  · rw [if_neg (show ¬dOf m₁ a - used = 0 by omega), if_neg (fun q => q hmx)]
    obtain ⟨z₁, z₂, T2, o⟩ := pr.data_out hP hb₁ hb₂ hbig₁ hbig₂ sa hf ih c₁ c₂ lv1 r₁ r₂
    exact ⟨z₁, z₂, T1.append T2, o⟩
  · rw [if_neg (show ¬dOf m₁ a - used = 0 by omega), if_pos (show (refL m₁ a i s).mixin ≠ mixinNone from hmx)]
    obtain ⟨y₁, y₂, T2, lv2, hm⟩ := pr.seg_mix hb₁ hb₂ hP sa hbig₁ hbig₂ c₁ c₂ lv1 r₁ r₂ rc₁ rc₂ hd hmx
      (by rw [rl]; exact hmx)
    rcases hm with ⟨b0, p₁, p₂, k₁, k₂⟩ | ⟨b1, hne, a₁, i₁, a₂, i₂⟩ | ⟨b1, h0, o₁, o₂⟩
    · rw [if_neg (by omega), show dOf m₁ a - used - 1 = dOf m₁ a - (used + 1) by omega]
      obtain ⟨z₁, z₂, T3, o⟩ := pr.data_out hP hb₁ hb₂ hbig₁ hbig₂ sa hf ih k₁ k₂ lv2 p₁ p₂
      exact ⟨z₁, z₂, (T1.append T2).append T3, OutP.cons o⟩
    · rw [if_pos b1, if_pos hne]
      exact ⟨y₁, y₂, T1.append T2, Out.mixin i₁ a₁, Out.mixin i₂ a₂, Or.inl ⟨a₁, a₂⟩⟩
    · rw [if_pos b1, if_neg (fun q => q h0)]
      exact ⟨y₁, y₂, T1.append T2, Out.ok' o₁, Out.ok' o₂, trivial⟩

/-- **The level loop** of both runs. -/
theorem Pr.levels (P f : Nat) : LevelsPair e₁ e₂ m₁ m₂ a P f := by
  induction f with
  | zero => exact pr.level_step (fun f' h => absurd h (by omega))
  | succ f ih => exact pr.level_step (fun f' h => by obtain rfl : f = f' := (by omega); exact ih)

end

/-- **`ssz_build_proof` on x86-64: public trace.** -/
theorem publicTrace : spec.PublicTrace machine :=
  publicTrace_of_levels fun pr => pr.levels

end Ssz.X86_64.ssz_build_proof
