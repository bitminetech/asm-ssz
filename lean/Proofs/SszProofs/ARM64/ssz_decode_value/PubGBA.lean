import SszProofs.ARM64.ssz_decode_value.PubGB9

/-!
Public trace, group B: the `ByteList` part for two runs (`bytelist_pair`).

The two runs are at 6912 with the same events so far (`L₂ = L₁`). `bytelist_ev` gives each run its
outcome; the conditions are equal for the two runs (`RefAgree`), so the outcomes match: both refused
alike, or both at 8300 with the same walk state `blSt` (`st_agree`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At byteAt)
open Ssz.Reference (DState decStep decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {m : Bytes} {a : Args}

/-- The accepted `ByteList` part. -/
theorem bl_step_ok {r b : Nat} {stp : DState} (he : entry m a) (bl : BaseLe)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindByteList) (hl : ¬ (nd m a).length < scope m a)
    (ht : ¬ endAddr m a - pos m a < scope m a) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (blSt m a r b stp)) := by
  obtain ⟨hsw, hsp, hs0, hbc⟩ := part_facts he bl hp
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have htr' : ¬ endAddr m a < pos m a + scope m a :=
    (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ pe).not.mpr ht
  rw [bl_part hp hk, if_neg hl, if_neg (by rw [hsp]; exact htr')]

end

/-- A `ByteList` part for two runs, from 5664. -/
theorem bytelist_pair (T : TailErrN) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
    (ra : RefAgree m₁ m₂ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {u₀₁ u₀₂ u₁ u₂ : State} {evs₁ evs₂ L₁ L₂ : List Event} {r b : Nat} {stp : DState}
    (hp₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b stp)
    (hp₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b stp)
    (hk : (nd m₁ a).kind = Ssz.Layout.kindByteList)
    (acc₁ : Acc e₁ m₁ a u₀₁ evs₁ u₁ L₁) (acc₂ : Acc e₂ m₂ a u₀₂ evs₂ u₂ L₂) (hL : L₂ = L₁)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6912) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6912)
    (pr₁ : PartRegs m₁ a u₁ r b) (pr₂ : PartRegs m₂ a u₂ r b)
    (cur₁ : CurAt m₁ a u₁ stp) (cur₂ : CurAt m₂ a u₂ stp) : RestTwo e₁ e₂ u₀₁ u₀₂ := by
  have hB : e₂.base = e₁.base := pr.base.symm
  have hS : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have hT : (T0 e₂).sp = (T0 e₁).sp := by rw [sp_T0, sp_T0, hS]
  have hk₂ : (nd m₂ a).kind = Ssz.Layout.kindByteList := by rw [ra.nd]; exact hk
  have o₁ := bytelist_ev pr.he₁ pr.A₁ baseLe acc₁ pc₁ hp₁ hk pr₁ cur₁
  have o₂ := bytelist_ev pr.he₂ pr.A₂ baseLe acc₂ pc₂ hp₂ hk₂ pr₂ cur₂
  simp only [ra.nd, ra.scope, ra.endA, ra.pos, ra.writes] at o₂
  rcases o₁ with ⟨hl₁, d₁⟩ | ⟨hl₁, ht₁, d₁⟩ | ⟨hl₁, ht₁, v₁, a₁, p₁, c₁⟩
  · rcases o₂ with ⟨_, d₂⟩ | ⟨hl₂, _⟩ | ⟨hl₂, _⟩
    · exact pair_err T pr d₁ d₂ (by rw [hL, hB, hT])
    · exact absurd hl₁ hl₂
    · exact absurd hl₁ hl₂
  · rcases o₂ with ⟨hl₂, _⟩ | ⟨_, _, d₂⟩ | ⟨_, ht₂, _⟩
    · exact absurd hl₂ hl₁
    · exact pair_err T pr d₁ d₂ (by rw [hL, hB, hT])
    · exact absurd ht₁ ht₂
  · rcases o₂ with ⟨hl₂, _⟩ | ⟨_, ht₂, _⟩ | ⟨_, _, v₂, a₂, p₂, c₂⟩
    · exact absurd hl₂ hl₁
    · exact absurd ht₂ ht₁
    · have hst₁ := bl_step_ok pr.he₁ baseLe hp₁ hk hl₁ ht₁
      have hst₂ := bl_step_ok pr.he₂ baseLe hp₂ hk₂ (by rw [ra.nd, ra.scope]; exact hl₁)
        (by rw [ra.endA, ra.pos, ra.scope]; exact ht₁)
      have hb := st_agree ra hst₁ hst₂
      rw [hb] at c₂
      exact pair_at J hst₁ (AtOut.of_acc a₁ p₁ c₁) (AtOut.of_acc a₂ p₂ c₂) (by rw [hL, hB, hT])

/-- The bit-list continuation after dispatch. -/
def JBitListP : Prop :=
  ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → RefAgree m₁ m₂ a →
    J288P e₁ e₂ m₁ m₂ a →
    ∀ u₁ evs₁ u₂ evs₂ r b stp,
      PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b stp →
      PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b stp →
      (nd m₁ a).kind = Ssz.Layout.kindBitList →
      AtPart e₁ m₁ a u₁ evs₁ 7048 r b stp → AtPart e₂ m₂ a u₂ evs₂ 7048 r b stp →
      RestTwo e₁ e₂ u₁ u₂

theorem pathBP_of (R : RefAgreeP) (T : TailErrN) (B : JBitListP) : PathBP := by
  intro e₁ e₂ m₁ m₂ a pr j50 j288 u₁ evs₁ u₂ evs₂ r b stp hp₁ hp₂ hn p₁ p₂
  have ra := R pr
  have hb := pr.base
  have hs : (T0 e₁).sp = (T0 e₂).sp := by rw [sp_T0, sp_T0]; unfold S0; rw [pr.sp]
  have d₁ := disp31_ev pr.he₁ pr.A₁ (Acc.start p₁.core) p₁.pc p₁.regs p₁.cur
  have d₂ := disp31_ev pr.he₂ pr.A₂ (Acc.start p₂.core) p₂.pc p₂.regs p₂.cur
  rw [ra.nd] at d₂
  rcases d₁ with ⟨h₁, v₁, a₁, pc₁, r₁, c₁⟩ | ⟨n₁, h₁, v₁, a₁, pc₁, r₁, c₁⟩ |
    ⟨n₁, n₁', v₁, a₁, pc₁, r₁, c₁⟩
  · rcases d₂ with ⟨_, v₂, a₂, pc₂, r₂, c₂⟩ | ⟨n₂, _⟩ | ⟨n₂, _⟩
    · exact bytelist_pair T pr ra j288 hp₁ hp₂ h₁ a₁ a₂ (by rw [hb, hs]) pc₁ pc₂ r₁ r₂ c₁ c₂
    · exact (n₂ h₁).elim
    · exact (n₂ h₁).elim
  · rcases d₂ with ⟨h₂, _⟩ | ⟨_, _, v₂, a₂, pc₂, r₂, c₂⟩ | ⟨_, n₂, _⟩
    · exact (n₁ h₂).elim
    · have hEv : Acc e₂ m₂ a u₂ evs₂ v₂ ([] ++ [pev e₁.base 6904 (T0 e₁).sp, pev e₁.base 6908 (T0 e₁).sp,
        pev e₁.base 7040 (T0 e₁).sp, pev e₁.base 7044 (T0 e₁).sp]) :=
        a₂.of_eq (by rw [hb, hs])
      exact (Two.of_eq a₁.seg hEv.seg).rest
        (B pr ra j288 v₁ _ v₂ _ r b stp hp₁ hp₂ h₁ ⟨a₁.core, pc₁, r₁, c₁⟩ ⟨a₂.core, pc₂, r₂, c₂⟩)
    · exact (n₂ h₁).elim
  · rcases d₂ with ⟨h₂, _⟩ | ⟨_, h₂, _⟩ | ⟨_, _, v₂, a₂, pc₂, r₂, c₂⟩
    · exact (n₁ h₂).elim
    · exact (n₁' h₂).elim
    · have hEv : Acc e₂ m₂ a u₂ evs₂ v₂ ([] ++ [pev e₁.base 6904 (T0 e₁).sp, pev e₁.base 6908 (T0 e₁).sp,
        pev e₁.base 7040 (T0 e₁).sp, pev e₁.base 7044 (T0 e₁).sp]) :=
        a₂.of_eq (by rw [hb, hs])
      exact (Two.of_eq a₁.seg hEv.seg).rest
        (j50 v₁ _ v₂ _ r b stp hp₁ hp₂ hn n₁ n₁' ⟨a₁.core, pc₁, r₁, c₁⟩ ⟨a₂.core, pc₂, r₂, c₂⟩)

end Ssz.ARM64.ssz_decode_value.Pub
