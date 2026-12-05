import SszProofs.RISCV64.ssz_encode_value.Store32

/-! Acceptance of the two loops that can refuse (label 70 and pass 2 of label 40) in terms of
the reference's checked folds (`encElemsC`, `encVarPassC`).

`foldlM_cons_iff`: a checked fold from step `k` accepts exactly when step `k` accepts and the fold
from step `k + 1` accepts from the step's (total) result. The loops of the machine proofs
(`RunO`) take this as their condition. -/

set_option maxHeartbeats 2000000

namespace Ssz.RISCV64.ssz_encode_value

open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.CallSite.EncodeChild

/-- A fold of checked steps from index `k`, step by step. -/
theorem foldlM_range_iff {β : Type} (fC : β → Nat → Except Nat β) (f : β → Nat → β)
    (h : ∀ o x r, fC o x = .ok r → r = f o x) {c k : Nat} (hk : k < c) (o : β) :
    (∃ r, (List.range' k (c - k)).foldlM fC o = .ok r) ↔
      (∃ r, fC o k = .ok r) ∧ ∃ r, (List.range' (k + 1) (c - (k + 1))).foldlM fC (f o k) = .ok r := by
  rw [show c - k = (c - (k + 1)) + 1 by omega, List.range'_succ, List.foldlM_cons]
  constructor
  · rintro ⟨r, hr⟩
    cases hx : fC o k with
    | error c' => rw [hx] at hr; cases hr
    | ok o' =>
      rw [hx] at hr
      exact ⟨⟨o', rfl⟩, ⟨r, by rw [← h o k o' hx]; exact hr⟩⟩
  · rintro ⟨⟨o', ho'⟩, ⟨r, hr⟩⟩
    refine ⟨r, ?_⟩
    simp only [ho', bind, Except.bind]
    rw [h o k o' ho']; exact hr

/-- A fold of checked steps over a list, step by step. -/
theorem foldlM_cons_iff {α β : Type} (fC : β → α → Except Nat β) (f : β → α → β)
    (h : ∀ o x r, fC o x = .ok r → r = f o x) (x : α) (l : List α) (o : β) :
    (∃ r, (x :: l).foldlM fC o = .ok r) ↔ (∃ r, fC o x = .ok r) ∧ ∃ r, l.foldlM fC (f o x) = .ok r := by
  rw [List.foldlM_cons]
  constructor
  · rintro ⟨r, hr⟩
    cases hx : fC o x with
    | error c' => rw [hx] at hr; cases hr
    | ok o' =>
      rw [hx] at hr
      exact ⟨⟨o', rfl⟩, ⟨r, by rw [← h o x o' hx]; exact hr⟩⟩
  · rintro ⟨⟨o', ho'⟩, ⟨r, hr⟩⟩
    refine ⟨r, ?_⟩
    simp only [ho', bind, Except.bind]
    rw [h o x o' ho']; exact hr

/-- A fold whose steps accept from every state accepts. -/
theorem foldlM_ok_mem {α β : Type} (fC : β → α → Except Nat β) :
    ∀ (l : List α) (o : β), (∀ o x, x ∈ l → ∃ r, fC o x = .ok r) → ∃ r, l.foldlM fC o = .ok r
  | [], o, _ => ⟨o, by simp [pure, Except.pure]⟩
  | x :: l, o, h => by
    obtain ⟨o', ho'⟩ := h o x (List.mem_cons_self)
    obtain ⟨r, hr⟩ := foldlM_ok_mem fC l o' (fun o y hy => h o y (List.mem_cons_of_mem _ hy))
    exact ⟨r, by rw [List.foldlM_cons, ho']; exact hr⟩

/-- The empty fold accepts. -/
theorem foldlM_range_end {β : Type} (fC : β → Nat → Except Nat β) (c : Nat) (o : β) :
    ∃ r, (List.range' c (c - c)).foldlM fC o = .ok r := ⟨o, by simp [pure, Except.pure]⟩

/-! ## Label 70 -/

/-- The walk state of label 70 before entry `k`. -/
abbrev W70 (C : Call) (e0 c a k : Nat) : ByteArray :=
  nestBefore C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty

/-- The checked step of entry `k` of label 70: its offset must fit 4 bytes, then the child. -/
def nest70C (C : Call) (e0 a : Nat) (o : ByteArray) (k : Nat) : Except Nat ByteArray :=
  if o.size - ByteArray.empty.size < 2 ^ 32 then
    encWalkC (D C.m C.a) C.m (fuelC (D C.m C.a)) e0 (nestSlot C.m a k)
      (patchOffset o (ByteArray.empty.size + 4 * k) (o.size - ByteArray.empty.size))
  else .error Status.RANGE

/-- The total step of entry `k` of label 70. -/
def nest70 (C : Call) (e0 a : Nat) (o : ByteArray) (k : Nat) : ByteArray :=
  nestStep C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 a ByteArray.empty.size o k

theorem nest70C_f (C : Call) (e0 a : Nat) : ∀ o k r, nest70C C e0 a o k = .ok r → r = nest70 C e0 a o k := by
  intro o k r h
  unfold nest70C at h
  split at h
  · unfold nest70 nestStep
    exact Ssz.Proofs.Reference.EncodeWalk.encWalkC_ok _ _ _ _ _ _ _ h
  · cases h

/-- Acceptance of entries `k` and on of label 70. -/
def Acc70 (C : Call) (e0 c a k : Nat) : Prop :=
  ∃ r, (List.range' k (c - k)).foldlM (nest70C C e0 a) (W70 C e0 c a k) = .ok r

theorem W70_succ (C : Call) (e0 c a k : Nat) : W70 C e0 c a (k + 1) = nest70 C e0 a (W70 C e0 c a k) k := by
  unfold W70 nestBefore nest70
  rw [List.range_succ, List.foldl_append]; rfl

theorem acc70_succ (C : Call) (e0 c a : Nat) {k : Nat} (hk : k < c) :
    Acc70 C e0 c a k ↔ (∃ r, nest70C C e0 a (W70 C e0 c a k) k = .ok r) ∧ Acc70 C e0 c a (k + 1) := by
  unfold Acc70
  rw [foldlM_range_iff (nest70C C e0 a) (nest70 C e0 a) (nest70C_f C e0 a) hk, W70_succ]

theorem acc70_end (C : Call) (e0 c a : Nat) : Acc70 C e0 c a c := foldlM_range_end _ _ _

/-- One entry of label 70 accepts when its offset fits and its child accepts. -/
theorem nest70C_iff {C : Call} (href : entry C.m C.a) {e0 c a k : Nat}
    (hpc : ParentCall C.m C.a e0 (nestSlot C.m a k)
      (patchOffset (W70 C e0 c a k) (ByteArray.empty.size + 4 * k) ((W70 C e0 c a k).size - ByteArray.empty.size))) :
    (∃ r, nest70C C e0 a (W70 C e0 c a k) k = .ok r) ↔
      ((W70 C e0 c a k).size < 2 ^ 32 ∧ okOf C e0 (nestSlot C.m a k) = true) := by
  obtain ⟨cb, ok, hok, -⟩ := child_walk href hpc
  unfold nest70C
  simp only [ByteArray.size_empty, Nat.zero_add, Nat.sub_zero] at hpc ⊢
  rw [okOf_eq hok]
  by_cases h32 : (W70 C e0 c a k).size < 2 ^ 32
  · rw [if_pos h32]
    simp only [D]
    rw [hok.2.2.1]
    cases ok <;> simp [Ssz.Proofs.Reference.EncodeComposes.verdict] <;> omega
  · rw [if_neg h32]
    constructor
    · rintro ⟨r, h⟩; cases h
    · rintro ⟨h, _⟩; exact absurd h h32

end Ssz.RISCV64.ssz_encode_value
