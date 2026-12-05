import SszProofs.ARM64.ssz_encode_value.PubTwo
import SszProofs.ARM64.ssz_encode_value.PubRefused
import SszProofs.ARM64.ssz_encode_value.RefusalSpec

/-! Both runs dispatch to the same recursive encoder path before a refusal. -/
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


/-- Label 40 in both runs: the container passes. -/
def K420R (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ (v : Nat) (u₁ u₂ : State) (evs : List Event), Pair e₁ e₂ m₁ m₂ a 4060 u₁ u₂ evs →
    u₁.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v → u₂.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v →
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v → RefusedW2 e₁ e₂ m₁ m₂ a

/-- Label 70 in both runs: variable-size elements. -/
def K792R (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ (E c v : Nat) (u₁ u₂ : State) (evs : List Event), Pair e₁ e₂ m₁ m₂ a 4452 u₁ u₂ evs →
    u₁.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E) →
    u₂.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E) →
    u₁.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c → u₂.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c →
    u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v → u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v →
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v →
    (nodeRec (D m₁ a) E).sszSize = 0 → c < 2 ^ 64 → RefusedW2 e₁ e₂ m₁ m₂ a

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem two_refused_elems (P : EntryPair e₁ e₂ m₁ m₂ a) (k792 : K792R e₁ e₂ m₁ m₂ a) (refuses : ¬Accepted m₁ a)
    {E c v : Nat} {u₁ u₂ : State} {evs : List Event} (h : Pair e₁ e₂ m₁ m₂ a 4320 u₁ u₂ evs)
    (x25₁ : u₁.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E))
    (x25₂ : u₂.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E))
    (x26₁ : u₁.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c) (x26₂ : u₂.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c)
    (x27₁ : u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v) (x27₂ : u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v) (hc64 : c < 2 ^ 64) :
    RefusedW2 e₁ e₂ m₁ m₂ a := by
  have hE := elem_lt P.he₁ hb
  have hR := P.nodeRec hE
  have hA := P.nodeAddr E
  obtain ⟨z₁, _, _⟩ := elems_x P.he₁ P.A₁ h.h₁ h.pc₁ x25₁ x26₁ x27₁ hb hc64 h.m₁
  obtain ⟨z₂, _, _⟩ := elems_x P.he₂ P.A₂ h.h₂ h.pc₂ (by rw [hA]; exact x25₂) x26₂ x27₂
    (by rw [P.body_eq]; exact hb) hc64 h.m₂
  rw [hR, hA] at z₂
  by_cases hs : (nodeRec (D m₁ a) E).sszSize = 0
  · obtain ⟨w₁, g₁, q₁, y5₁, y6₁, y7₁, k₁⟩ := z₁ hs
    obtain ⟨w₂, g₂, q₂, y5₂, y6₂, y7₂, k₂⟩ := z₂ hs
    rw [P.hb, P.hT] at g₂
    exact k792 E c v w₁ w₂ _ ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y5₁ y5₂ y6₁ y6₂ y7₁ y7₂ hb hs hc64
  · exact False.elim (refuses (accepted_fixed_elems P.he₁ hb hs))

theorem two_refused_part (P : EntryPair e₁ e₂ m₁ m₂ a) (k420 : K420R e₁ e₂ m₁ m₂ a)
    (k792 : K792R e₁ e₂ m₁ m₂ a) (refuses : ¬Accepted m₁ a) {r b : Nat} {u₁ u₂ : State} {evs : List Event}
    (h : Pair e₁ e₂ m₁ m₂ a 3824 u₁ u₂ evs)
    (x22₁ : u₁.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x22₂ : u₂.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r)
    (x23₁ : u₁.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b) (x23₂ : u₂.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (x24₁ : u₁.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m₁ a).kind)
    (x24₂ : u₂.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m₁ a).kind)
    (hrb : PartAt (slotRef m₁ a) (nd m₁ a) r b) : RefusedW2 e₁ e₂ m₁ m₂ a := by
  obtain ⟨o, c⟩ := P.part_same hrb
  have hB := body_part (m := m₁) hrb
  obtain ⟨c₁, _, _, o₁⟩ := part_x P.he₁ P.A₁ h.h₁ h.pc₁ x22₁ x23₁ x24₁ hrb h.m₁
  obtain ⟨c₂, _, _, o₂⟩ := part_x P.he₂ P.A₂ h.h₂ h.pc₂ x22₂ x23₂ (by rw [P.nd]; exact x24₂) (P.partAt hrb) h.m₂
  by_cases hc : (nd m₁ a).kind = kindContainer
  · obtain ⟨w₁, g₁, q₁, y₁, k₁⟩ := c₁ hc
    obtain ⟨w₂, g₂, q₂, y₂, k₂⟩ := c₂ (by rw [P.nd]; exact hc)
    rw [P.hb, P.hT] at g₂
    rw [o] at y₂
    refine k420 _ w₁ w₂ _ ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y₁ y₂ ?_
    rw [hB]; unfold partBody; rw [if_pos hc]
  by_cases h4 : (nd m₁ a).kind = kindByteList
  · apply False.elim (refuses (accepted_leaf P.he₁ ?_))
    rw [hB]
    unfold partBody
    rw [if_neg hc, if_pos h4]
  by_cases h6 : (nd m₁ a).kind = kindBitList
  · apply False.elim (refuses (accepted_leaf P.he₁ ?_))
    rw [hB]
    unfold partBody
    rw [if_neg hc, if_neg h4, if_pos h6]
  · obtain ⟨w₁, g₁, q₁, y5₁, y6₁, y7₁, k₁⟩ := o₁ hc h4 h6
    obtain ⟨w₂, g₂, q₂, y5₂, y6₂, y7₂, k₂⟩ := o₂ (by rw [P.nd]; exact hc) (by rw [P.nd]; exact h4)
      (by rw [P.nd]; exact h6)
    rw [P.hb, P.hT] at g₂
    rw [P.nd, P.nodeAddr] at y5₂
    rw [c] at y6₂
    rw [o] at y7₂
    refine two_refused_elems P k792 refuses ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y5₁ y5₂ y6₁ y6₂ y7₁ y7₂ ?_
      (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)
    rw [hB]; unfold partBody; rw [if_neg hc, if_neg h4, if_neg h6]

theorem step_refused_two (P : EntryPair e₁ e₂ m₁ m₂ a) (k420 : K420R e₁ e₂ m₁ m₂ a)
    (k792 : K792R e₁ e₂ m₁ m₂ a) (refuses : ¬Accepted m₁ a) : RefusedW2 e₁ e₂ m₁ m₂ a := by
  obtain ⟨a₁, b₁, c₁, d₁, f₁⟩ := disp_x P.he₁ P.A₁
  obtain ⟨a₂, b₂, c₂, d₂, f₂⟩ := disp_x P.he₂ P.A₂
  have sl := P.slot
  have ns := P.nd
  rw [sl, ns] at a₂ b₂ c₂ d₂ f₂
  by_cases hf : (slotRef m₁ a).form = formPlace
  · by_cases hs : (nd m₁ a).sszSize = 0
    · obtain ⟨w₁, g₁, q₁, y2₁, y3₁, y4₁, k₁⟩ := a₁ hf hs
      obtain ⟨w₂, g₂, q₂, y2₂, y3₂, y4₂, k₂⟩ := a₂ hf hs
      rw [P.hb, P.hT] at g₂
      exact two_refused_part P k420 k792 refuses ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y2₁ y2₂ y3₁ y3₂ y4₁ y4₂ (Or.inr ⟨hf, hs, rfl, rfl⟩)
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
      refine two_refused_elems P k792 refuses ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y5₁ y5₂ y6₁ y6₂ y7₁ y7₂ ?_ (nd_lt P.he₁).2.2.1
      unfold encBody
      rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_neg hc, if_pos hv]
    · apply False.elim (refuses (accepted_leaf P.he₁ ?_))
      unfold encBody
      rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_neg hc, if_neg hv]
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
      exact two_refused_part P k420 k792 refuses ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y2₁ y2₂ y3₁ y3₂ y4₁ y4₂ (Or.inl ⟨hf, hc, rfl, rfl⟩)


end

end Ssz.ARM64.ssz_encode_value
