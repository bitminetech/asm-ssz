import SszProofs.ARM64.ssz_encode_value.PubTwo
import SszProofs.ARM64.ssz_encode_value.Equal

/-!
The dispatch of both runs (`two_184`: label 30; `step_two`: from the entry) and the
contract's `PublicTrace` from the three two-run continuations with child calls
(`publicTrace_of_calls`): label 40 (`K420`), label 65 (`K736`), label 70 (`K792`).
Each continuation may use `PubE` at every entry of fewer levels (`IHP`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeNode kindContainer kindVector kindByteList kindBitList kindBoolean formPlace partOffset
  partCount)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt encBody partBody)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Label 30 in both runs. -/
theorem two_184 (P : Run2 e₁ e₂ m₁ m₂ a) (k420 : K420 e₁ e₂ m₁ m₂ a) (k736 : K736 e₁ e₂ m₁ m₂ a)
    (k792 : K792 e₁ e₂ m₁ m₂ a) {r b : Nat} {u₁ u₂ : State} {evs : List Event}
    (h : Pair e₁ e₂ m₁ m₂ a 3824 u₁ u₂ evs)
    (x22₁ : u₁.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x22₂ : u₂.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r)
    (x23₁ : u₁.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b) (x23₂ : u₂.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (x24₁ : u₁.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m₁ a).kind)
    (x24₂ : u₂.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m₁ a).kind)
    (hrb : PartAt (slotRef m₁ a) (nd m₁ a) r b) : DoneW2 e₁ e₂ m₁ m₂ a := by
  obtain ⟨o, c⟩ := P.part_same hrb
  have hB := body_part (m := m₁) hrb
  obtain ⟨c₁, bl₁, bi₁, o₁⟩ := part_x P.he₁.entry P.A₁ h.h₁ h.pc₁ x22₁ x23₁ x24₁ hrb h.m₁
  obtain ⟨c₂, bl₂, bi₂, o₂⟩ := part_x P.he₂ P.A₂ h.h₂ h.pc₂ x22₂ x23₂ (by rw [P.nd]; exact x24₂) (P.partAt hrb) h.m₂
  by_cases hc : (nd m₁ a).kind = kindContainer
  · obtain ⟨w₁, g₁, q₁, y₁, k₁⟩ := c₁ hc
    obtain ⟨w₂, g₂, q₂, y₂, k₂⟩ := c₂ (by rw [P.nd]; exact hc)
    rw [P.hb, P.hT] at g₂
    rw [o] at y₂
    refine k420 _ w₁ w₂ _ ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y₁ y₂ ?_
    rw [hB]; unfold partBody; rw [if_pos hc]
  by_cases h4 : (nd m₁ a).kind = kindByteList
  · obtain ⟨w₁, d₁⟩ := bl₁ h4
    obtain ⟨w₂, d₂⟩ := bl₂ (by rw [P.nd]; exact h4)
    rw [o, c, P.oc, P.wrc, P.hb, P.hT] at d₂
    exact ⟨w₁, w₂, _, d₁, d₂⟩
  by_cases h6 : (nd m₁ a).kind = kindBitList
  · obtain ⟨w₁, g₁, q₁, y6₁, y7₁, k₁⟩ := bi₁ h6
    obtain ⟨w₂, g₂, q₂, y6₂, y7₂, k₂⟩ := bi₂ (by rw [P.nd]; exact h6)
    rw [P.hb, P.hT] at g₂
    rw [c] at y6₂
    rw [o] at y7₂
    exact two_280 P ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y6₁ y6₂ y7₁ y7₂ hrb h6
  · obtain ⟨w₁, g₁, q₁, y5₁, y6₁, y7₁, k₁⟩ := o₁ hc h4 h6
    obtain ⟨w₂, g₂, q₂, y5₂, y6₂, y7₂, k₂⟩ := o₂ (by rw [P.nd]; exact hc) (by rw [P.nd]; exact h4)
      (by rw [P.nd]; exact h6)
    rw [P.hb, P.hT] at g₂
    rw [P.nd, P.nodeAddr] at y5₂
    rw [c] at y6₂
    rw [o] at y7₂
    refine two_664 P k736 k792 ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y5₁ y5₂ y6₁ y6₂ y7₁ y7₂ ?_
      (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)
    rw [hB]; unfold partBody; rw [if_neg hc, if_neg h4, if_neg h6]

/-- Both runs from the entry to label 90 with the same events. -/
theorem step_two (P : Run2 e₁ e₂ m₁ m₂ a) (k420 : K420 e₁ e₂ m₁ m₂ a) (k736 : K736 e₁ e₂ m₁ m₂ a)
    (k792 : K792 e₁ e₂ m₁ m₂ a) : DoneW2 e₁ e₂ m₁ m₂ a := by
  obtain ⟨a₁, b₁, c₁, d₁, f₁⟩ := disp_x P.he₁.entry P.A₁
  obtain ⟨a₂, b₂, c₂, d₂, f₂⟩ := disp_x P.k₂.entry P.A₂
  have sl := P.slot
  have ns := P.nd
  rw [sl, ns] at a₂ b₂ c₂ d₂ f₂
  by_cases hf : (slotRef m₁ a).form = formPlace
  · by_cases hs : (nd m₁ a).sszSize = 0
    · obtain ⟨w₁, g₁, q₁, y2₁, y3₁, y4₁, k₁⟩ := a₁ hf hs
      obtain ⟨w₂, g₂, q₂, y2₂, y3₂, y4₂, k₂⟩ := a₂ hf hs
      rw [P.hb, P.hT] at g₂
      exact two_184 P k420 k736 k792 ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y2₁ y2₂ y3₁ y3₂ y4₁ y4₂ (Or.inr ⟨hf, hs, rfl, rfl⟩)
    by_cases hc : (nd m₁ a).kind = kindContainer
    · obtain ⟨w₁, g₁, q₁, y₁, k₁⟩ := b₁ hf hs hc
      obtain ⟨w₂, g₂, q₂, y₂, k₂⟩ := b₂ hf hs hc
      rw [P.hb, P.hT] at g₂
      refine k420 _ w₁ w₂ _ ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y₁ y₂ ?_
      unfold encBody
      rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_pos hc]
    by_cases hv : (nd m₁ a).kind = kindVector
    · obtain ⟨w₁, g₁, q₁, y5₁, y6₁, y7₁, k₁⟩ := c₁ hf hs hc hv
      obtain ⟨w₂, g₂, q₂, y5₂, y6₂, y7₂, k₂⟩ := c₂ hf hs hc hv
      rw [P.hb, P.hT] at g₂
      rw [P.nodeAddr] at y5₂
      refine two_664 P k736 k792 ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y5₁ y5₂ y6₁ y6₂ y7₁ y7₂ ?_ (nd_lt P.he₁.entry).2.2.1
      unfold encBody
      rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_neg hc, if_pos hv]
    · exact leaf_two P hf hs hc hv
  · by_cases hc : (nd m₁ a).kind = kindContainer
    · obtain ⟨w₁, g₁, q₁, y₁, k₁⟩ := d₁ hf hc
      obtain ⟨w₂, g₂, q₂, y₂, k₂⟩ := d₂ hf hc
      rw [P.hb, P.hT] at g₂
      refine k420 _ w₁ w₂ _ ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y₁ y₂ ?_
      unfold encBody
      rw [if_pos hf, if_pos hc]
    · obtain ⟨w₁, g₁, q₁, y2₁, y3₁, y4₁, k₁⟩ := f₁ hf hc
      obtain ⟨w₂, g₂, q₂, y2₂, y3₂, y4₂, k₂⟩ := f₂ hf hc
      rw [P.hb, P.hT] at g₂
      exact two_184 P k420 k736 k792 ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y2₁ y2₂ y3₁ y3₂ y4₁ y4₂ (Or.inl ⟨hf, hc, rfl, rfl⟩)

end

/-- The induction hypothesis of the one-run proof holds at every entry, from the accepted step
(`step_ok`) and the refusal step by `equal_of_induction`. -/
theorem ihyp_all (hr : RefusalStep) (m : Bytes) (a : Args) : IHyp m a := fun e' m' a' _ he' adm' =>
  (equal_of_induction (spec := bspec) (stepBound := stepBound) (M := bmachine) encMeasure
    (fun e m a he adm ih => by
      by_cases hok : ∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes
      · exact step_ok e m a ⟨he, hok⟩ adm ih
      · exact hr e m a he hok adm ih)) e' m' a' he' adm'

/-- `PubE` at every entry of fewer levels. -/
def IHP (m : Bytes) (a : Args) : Prop :=
  (∀ m' a', entry m' a' → encMeasure m' a' < encMeasure m a → PubE m' a') ∧ ∀ m'' a'', IHyp m'' a''

/-- The two-run statement at an entry where the reference refuses (status `RANGE`): NOT proved
here. `publicTrace_of_calls` takes it as a hypothesis. -/
def PubRefusalStep : Prop :=
  ∀ m a, entry m a → (¬∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes) →
    (∀ m' a', entry m' a' → encMeasure m' a' < encMeasure m a → PubE m' a') → PubE m a

/-- The induction step from the three two-run continuations with child calls (accepted
calls) and the refusal step. -/
theorem pubStep_of
    (h420 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K420 e₁ e₂ m₁ m₂ a)
    (h736 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K736 e₁ e₂ m₁ m₂ a)
    (h792 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K792 e₁ e₂ m₁ m₂ a)
    (hr : PubRefusalStep) (hr1 : RefusalStep) : PubStep := by
  intro m a he ih
  by_cases hok : ∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes
  · have ihp : IHP m a := ⟨ih, ihyp_all hr1⟩
    exact pubE_of_doneW2 (fun e₁ e₂ m₂ P => step_two P (h420 _ _ _ _ _ P ihp) (h736 _ _ _ _ _ P ihp)
      (h792 _ _ _ _ _ P ihp)) ⟨he, hok⟩
  · exact hr m a he hok ih

/-- The contract's `PublicTrace` from the three two-run continuations with child calls and
the refusal step. -/
theorem publicTrace_of_calls
    (h420 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K420 e₁ e₂ m₁ m₂ a)
    (h736 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K736 e₁ e₂ m₁ m₂ a)
    (h792 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K792 e₁ e₂ m₁ m₂ a)
    (hr : PubRefusalStep) (hr1 : RefusalStep) :
    spec.PublicTrace machine :=
  publicTrace_of (pubStep_of h420 h736 h792 hr hr1)

/-- The narrow public trace from the same hypotheses. -/
theorem publicTraceN_of_calls
    (h420 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K420 e₁ e₂ m₁ m₂ a)
    (h736 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K736 e₁ e₂ m₁ m₂ a)
    (h792 : ∀ e₁ e₂ m₁ m₂ a, Run2 e₁ e₂ m₁ m₂ a → IHP m₁ a → K792 e₁ e₂ m₁ m₂ a)
    (hr : PubRefusalStep) (hr1 : RefusalStep) : PublicTraceN :=
  publicTraceN_of (pubStep_of h420 h736 h792 hr hr1)

end Ssz.ARM64.ssz_encode_value
