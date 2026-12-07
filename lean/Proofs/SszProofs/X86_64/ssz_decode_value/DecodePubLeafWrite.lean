import SszProofs.X86_64.ssz_decode_value.DecodePubLeafBits

/-! Fixed leaf executions pair their stores and cursor update in write mode. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_leaf (copyAcc movsbI)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem leaf_write_checks {m : Bytes} {a : Args} (h : entry m a) (wr : writes m a = true)
    (place : (slotRef m a).form = formPlace) (fixed : (nd m a).sszSize ≠ 0)
    (cont : (nd m a).kind ≠ kindContainer) (vec : (nd m a).kind ≠ kindVector) :
    scope m a = (nd m a).sszSize ∧ pos m a + (nd m a).sszSize ≤ endAddr m a ∧
      ¬((nd m a).kind = kindBoolean ∧ 1 < (byteAt m (pos m a)).toNat) ∧
      ¬((nd m a).kind = kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
        (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0) := by
  obtain ⟨r, ok, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h wr
  have accept : walk m a = .ok r := by rw [walk_eq, ok]
  rw [walk_step, pa_step_leaf place fixed cont vec] at accept
  unfold decLeaf at accept
  have sc : scope m a = (nd m a).sszSize := by
    by_contra bad
    rw [if_pos bad] at accept
    cases accept
  rw [if_neg (not_not.mpr sc)] at accept
  have fits : ¬endAddr m a < (st0 m a).pos + (nd m a).sszSize := by
    intro bad
    rw [if_pos bad] at accept
    cases accept
  rw [if_neg fits] at accept
  have boolean : ¬((nd m a).kind = kindBoolean ∧ 1 < (byteAt m (st0 m a).pos).toNat) := by
    intro bad
    rw [if_pos bad] at accept
    cases accept
  rw [if_neg boolean] at accept
  have padding : ¬((nd m a).kind = kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
      (byteAt m ((st0 m a).pos + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0) := by
    intro bad
    rw [if_pos bad] at accept
    cases accept
  exact ⟨sc, Nat.le_of_not_gt fits, boolean, padding⟩

private theorem leaf_tail_plain {m : Bytes} {a : Args} {i : Instr}
    (hi : i ∈ leafTailCode m a) : isCall i = false := by
  unfold leafTailCode at hi
  simp only [List.mem_append] at hi
  rcases hi with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · split at h
    · simp at h
    · rw [List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl
      · have eq := (List.mem_replicate.mp h).2
        subst i
        rfl
  · have eq := List.mem_singleton.mp h
    subst i
    rfl

/-- The successful native leaf after offset 223 has identical writes in both runs. -/
theorem leaf_finish_write_pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0)
    (cont : (nd m₁ a).kind ≠ kindContainer) (vec : (nd m₁ a).kind ≠ kindVector)
    (wr : writes m₁ a = true) : LeafFinishPair e₁ e₂ m₁ m₂ a := by
  intro u₁ u₂ c₁ c₂ pc₁ pc₂ cu₁ cu₂ LR₁ LR₂
  have nd₂ : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have wr₂ : writes m₂ a = true := by rw [writes_iff, A.write]; exact (writes_iff _ _).mp wr
  have place₂ : (slotRef m₂ a).form = formPlace := by rwa [A.slot]
  have fixed₂ : (nd m₂ a).sszSize ≠ 0 := by rwa [nd₂]
  have cont₂ : (nd m₂ a).kind ≠ kindContainer := by rwa [nd₂]
  have vec₂ : (nd m₂ a).kind ≠ kindVector := by rwa [nd₂]
  obtain ⟨sc₁, fits₁, bool₁, pad₁⟩ := leaf_write_checks h₁.entry wr place fixed cont vec
  obtain ⟨sc₂, fits₂, bool₂, pad₂⟩ := leaf_write_checks h₂.entry wr₂ place₂ fixed₂ cont₂ vec₂
  obtain ⟨v₁, t₁, s₁, p₁, C₁, y₁, cur₁, _, code₁, obs₁⟩ :=
    h₁.pa_leaf_path c₁ pc₁ place fixed cont vec sc₁ fits₁ bool₁ pad₁ LR₁ cu₁
  obtain ⟨v₂, t₂, s₂, p₂, C₂, y₂, cur₂, _, code₂, obs₂⟩ :=
    h₂.pa_leaf_path c₂ pc₂ place₂ fixed₂ cont₂ vec₂ sc₂ fits₂ bool₂ pad₂ LR₂ cu₂
  have code : leafTailCode m₂ a = leafTailCode m₁ a := by unfold leafTailCode; rw [A.write, nd₂]
  have acc : leafTailAccess m₂ a = leafTailAccess m₁ a := by
    unfold leafTailAccess
    rw [A.write, A.cursorPos, A.slot, nd₂]
  rw [code] at p₂ code₂
  refine ⟨_, _, _, _, _, p₁, p₂, BodyEnd.success C₁ C₂ y₁ y₂ cur₁ cur₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E code₁ code₂
      (fun _ hi => leaf_tail_plain (m := m₁) (a := a) hi) ?_⟩
  rw [code₁] at obs₁
  rw [code₂] at obs₂
  exact obs₁.trans (acc.symm.trans obs₂.symm)

/-- Paired fixed-size leaf dispatch for a write-mode call. -/
theorem fixed_leaf_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (P₁ : PlacedState e₁ m₁ a u₁) (P₂ : PlacedState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0)
    (cont : (nd m₁ a).kind ≠ kindContainer) (vec : (nd m₁ a).kind ≠ kindVector)
    (wr : writes m₁ a = true) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨sc, fit, _, _⟩ := leaf_write_checks h₁.entry wr place fixed cont vec
  have enough : ¬endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize := by omega
  have close : LeafFinishPair e₁ e₂ m₁ m₂ a := leaf_finish_write_pair h₁ h₂ E A place fixed cont vec wr
  obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, L₁, L₂, S⟩ := leaf_bounds_same h₁ h₂ E A P₁ P₂ fixed cont vec sc
  have rest : PairedRest e₁ e₂ m₁ m₂ a v₁ v₂ := by
    by_cases bool : (nd m₁ a).kind = kindBoolean
    · exact leaf_boolean_of_finish h₁ h₂ E A L₁ L₂ place fixed bool sc enough close
    · by_cases bits : (nd m₁ a).kind = kindBitVector
      · exact bitvector_of_finish h₁ h₂ E A L₁ L₂ place fixed bits sc enough close
      · exact leaf_scalar_of_finish h₁ h₂ E A L₁ L₂ enough bool bits close
  obtain ⟨n, x₁, z₁, x₂, z₂, q₁, q₂, done, T⟩ := rest
  exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, done, SameObs.run_app p₁.run p₂.run S T⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
