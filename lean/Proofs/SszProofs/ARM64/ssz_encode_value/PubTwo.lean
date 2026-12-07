import SszProofs.ARM64.ssz_encode_value.PubDisp

/-!
Two runs of one call side by side, from the exact-event lemmas of one run
(`disp_x`, `leaf_x`, `part_x`, `bits_x`, `elems_x`).

- `Pair … L u₁ u₂ evs`: both runs at label offset `L` with the same events and the
  memory of the state after ENTER.
- `K420`, `K736`, `K792`: the two-run continuations at label 40 (container passes),
  label 65 (composite elements) and label 70 (variable-size elements): the paths with
  child calls.
- `two_280`, `two_664`, `two_184`: the `BitList` path, label 60 and label 30 for both runs.
- `step_two`: both runs reach label 90 with the same events, given the three continuations.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeNode kindContainer kindVector kindByteList kindBitList kindBoolean formPlace partOffset
  partCount)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt encBody partBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Both runs at label offset `L` with the same events. -/
structure Pair (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (L : Nat) (u₁ u₂ : State) (evs : List Event) : Prop where
  h₁ : AtW e₁ m₁ a u₁ evs
  h₂ : AtW e₂ m₂ a u₂ evs
  pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 L
  pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 L
  m₁ : u₁.mem = M1 e₁ m₁ a
  m₂ : u₂.mem = M1 e₂ m₂ a

/-- Label 40 in both runs: the container passes. -/
def K420 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ (v : Nat) (u₁ u₂ : State) (evs : List Event), Pair e₁ e₂ m₁ m₂ a 4060 u₁ u₂ evs →
    u₁.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v → u₂.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v →
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v → DoneW2 e₁ e₂ m₁ m₂ a

/-- Label 65 in both runs: composite fixed-size elements. -/
def K736 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ (E c v : Nat) (u₁ u₂ : State) (evs : List Event), Pair e₁ e₂ m₁ m₂ a 4392 u₁ u₂ evs →
    u₁.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E) →
    u₂.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E) →
    u₁.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c → u₂.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c →
    u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v → u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v →
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v →
    (nodeRec (D m₁ a) E).sszSize ≠ 0 → ¬(nodeRec (D m₁ a) E).kind ≤ kindBoolean → c < 2 ^ 64 →
    DoneW2 e₁ e₂ m₁ m₂ a

/-- Label 70 in both runs: variable-size elements. -/
def K792 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ (E c v : Nat) (u₁ u₂ : State) (evs : List Event), Pair e₁ e₂ m₁ m₂ a 4452 u₁ u₂ evs →
    u₁.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E) →
    u₂.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E) →
    u₁.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c → u₂.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c →
    u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v → u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v →
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v →
    (nodeRec (D m₁ a) E).sszSize = 0 → c < 2 ^ 64 → DoneW2 e₁ e₂ m₁ m₂ a

namespace EntryPair

variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : EntryPair e₁ e₂ m₁ m₂ a)
include P

theorem part_same {r b : Nat} (hrb : PartAt (slotRef m₁ a) (ssz_encode_value.nd m₁ a) r b) :
    partOffset m₂ r = partOffset m₁ r ∧ partCount m₂ r = partCount m₁ r := by
  have sp : Ssz.Proofs.Reference.CallSite.EncodeChild.InSpan (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) r 16 := by
    rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
    · exact Ssz.Proofs.Reference.CallSite.EncodeChild.ref_top (allValid P.he₁) (slotValid P.he₁) hf hk
    · exact Ssz.Proofs.Reference.CallSite.EncodeChild.ref_place (slotValid P.he₁) hf hs
  have rf := sp.1
  exact ⟨P.u64 (x := r) (by omega) fun q hq => Or.inr (Or.inr (Or.inr (sp.2 q (by
      unfold Ssz.Layout.Within at hq ⊢; omega)))),
    P.u64 (x := r + 8) (by omega) fun q hq => Or.inr (Or.inr (Or.inr (sp.2 q (by
      unfold Ssz.Layout.Within at hq ⊢; omega))))⟩

theorem partAt {r b : Nat} (hrb : PartAt (slotRef m₁ a) (ssz_encode_value.nd m₁ a) r b) :
    PartAt (slotRef m₂ a) (ssz_encode_value.nd m₂ a) r b := by
  rw [P.slot, P.nd]; exact hrb

theorem body_eq : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) =
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) := by
  have hn : Ssz.Reference.nodeRec (D m₂ a) (nodeIndex m₂ a) = Ssz.Reference.nodeRec (D m₁ a) (nodeIndex m₁ a) := P.nd
  have pb : ∀ r b, PartAt (slotRef m₁ a) (ssz_encode_value.nd m₁ a) r b →
      partBody m₂ (ssz_encode_value.nd m₁ a) r b = partBody m₁ (ssz_encode_value.nd m₁ a) r b := by
    intro r b hrb
    obtain ⟨o, c⟩ := P.part_same hrb
    unfold partBody; rw [o, c]
  unfold encBody
  rw [P.slot, hn]
  by_cases hf : (slotRef m₁ a).form = formPlace
  · rw [if_neg (not_not.mpr hf), if_neg (not_not.mpr hf)]
    by_cases hs : (Ssz.Reference.nodeRec (D m₁ a) (nodeIndex m₁ a)).sszSize = 0
    · rw [if_pos hs, if_pos hs]; exact pb _ _ (Or.inr ⟨hf, hs, rfl, rfl⟩)
    · rw [if_neg hs, if_neg hs]
  · rw [if_pos hf, if_pos hf]
    by_cases hc : (Ssz.Reference.nodeRec (D m₁ a) (nodeIndex m₁ a)).kind = kindContainer
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]; exact pb _ _ (Or.inl ⟨hf, hc, rfl, rfl⟩)

end EntryPair

namespace Run2

variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : Run2 e₁ e₂ m₁ m₂ a)
include P

theorem part_same {r b : Nat} (hrb : PartAt (slotRef m₁ a) (ssz_encode_value.nd m₁ a) r b) :
    partOffset m₂ r = partOffset m₁ r ∧ partCount m₂ r = partCount m₁ r := P.entries.part_same hrb

theorem partAt {r b : Nat} (hrb : PartAt (slotRef m₁ a) (ssz_encode_value.nd m₁ a) r b) :
    PartAt (slotRef m₂ a) (ssz_encode_value.nd m₂ a) r b := P.entries.partAt hrb

theorem body_eq : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) =
    encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) := P.entries.body_eq

end Run2

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The `BitList` path in both runs. -/
theorem two_280 (P : Run2 e₁ e₂ m₁ m₂ a) {r b : Nat} {u₁ u₂ : State} {evs : List Event}
    (h : Pair e₁ e₂ m₁ m₂ a 3920 u₁ u₂ evs)
    (x26₁ : u₁.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m₁ r))
    (x26₂ : u₂.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m₁ r))
    (x27₁ : u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m₁ r))
    (x27₂ : u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m₁ r))
    (hrb : PartAt (slotRef m₁ a) (nd m₁ a) r b) (hk : (nd m₁ a).kind = kindBitList) :
    DoneW2 e₁ e₂ m₁ m₂ a := by
  obtain ⟨o, c⟩ := P.part_same hrb
  obtain ⟨w₁, d₁⟩ := bits_x P.he₁ P.A₁ h.h₁ h.pc₁ x26₁ x27₁ hrb hk h.m₁
  obtain ⟨w₂, d₂⟩ := bits_x P.k₂ P.A₂ h.h₂ h.pc₂ (by rw [c]; exact x26₂) (by rw [o]; exact x27₂)
    (P.partAt hrb) (by rw [P.nd]; exact hk) h.m₂
  rw [o, c, P.oc, P.wrc, P.hb, P.hT] at d₂
  exact ⟨w₁, w₂, _, d₁, d₂⟩

/-- Label 60 in both runs. -/
theorem two_664 (P : Run2 e₁ e₂ m₁ m₂ a) (k736 : K736 e₁ e₂ m₁ m₂ a) (k792 : K792 e₁ e₂ m₁ m₂ a)
    {E c v : Nat} {u₁ u₂ : State} {evs : List Event} (h : Pair e₁ e₂ m₁ m₂ a 4320 u₁ u₂ evs)
    (x25₁ : u₁.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E))
    (x25₂ : u₂.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr E))
    (x26₁ : u₁.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c) (x26₂ : u₂.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c)
    (x27₁ : u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v) (x27₂ : u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v) (hc64 : c < 2 ^ 64) :
    DoneW2 e₁ e₂ m₁ m₂ a := by
  have hE := elem_lt P.he₁.entry hb
  have hR := P.nodeRec hE
  have hA := P.nodeAddr E
  obtain ⟨z₁, p₁, n₁⟩ := elems_x P.he₁.entry P.A₁ h.h₁ h.pc₁ x25₁ x26₁ x27₁ hb hc64 h.m₁
  obtain ⟨z₂, p₂, n₂⟩ := elems_x P.he₂ P.A₂ h.h₂ h.pc₂ (by rw [hA]; exact x25₂) x26₂ x27₂
    (by rw [P.body_eq]; exact hb) hc64 h.m₂
  rw [hR, hA] at z₂ p₂ n₂
  by_cases hs : (nodeRec (D m₁ a) E).sszSize = 0
  · obtain ⟨w₁, g₁, q₁, y5₁, y6₁, y7₁, k₁⟩ := z₁ hs
    obtain ⟨w₂, g₂, q₂, y5₂, y6₂, y7₂, k₂⟩ := z₂ hs
    rw [P.hb, P.hT] at g₂
    exact k792 E c v w₁ w₂ _ ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y5₁ y5₂ y6₁ y6₂ y7₁ y7₂ hb hs hc64
  · by_cases hk : (nodeRec (D m₁ a) E).kind ≤ kindBoolean
    · obtain ⟨w₁, d₁⟩ := p₁ hs hk
      obtain ⟨w₂, d₂⟩ := p₂ hs hk
      rw [P.oc, P.wrc, P.hb, P.hT] at d₂
      exact ⟨w₁, w₂, _, d₁, d₂⟩
    · obtain ⟨w₁, g₁, q₁, y5₁, y6₁, y7₁, k₁⟩ := n₁ hs hk
      obtain ⟨w₂, g₂, q₂, y5₂, y6₂, y7₂, k₂⟩ := n₂ hs hk
      rw [P.hb, P.hT] at g₂
      exact k736 E c v w₁ w₂ _ ⟨g₁, g₂, q₁, q₂, k₁, k₂⟩ y5₁ y5₂ y6₁ y6₂ y7₁ y7₂ hb hs hk hc64

end

end Ssz.ARM64.ssz_encode_value
