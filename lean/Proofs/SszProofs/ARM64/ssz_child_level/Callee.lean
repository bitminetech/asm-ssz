import SszProofs.ARM64.ssz_child_level.MEntryOf

/-!
The call of `ssz_value_level` at 924 against its contract. The memory at the BL
(`memBl`) is the contract memory outside the stack and the walk fields of
`level`, and holds the child slot at SP + 96 (`slot_at`). The reference lemma
`Frame.calleeFrame` then gives the callee's entry in that memory, its reference
`Level` as the child `Level`, and its readable bytes inside ours or the slot.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Level levelAt formPlace formNested modeFixed modeVariable modeFields Descriptor
  descriptorAt SlotRef slotAt)
open Ssz.Reference (walkFrom childGap)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The contract memory at the BL. -/
def mcOf (s : State) : Crypto.Baseline.Memory := fun p => (memBl s).read8 p

/-- The callee's slot address. -/
def slotOf (s : State) : Nat := (S0 s).toNat + 96

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem stack_slot (adm : Adm e m a) (c : Nat) (hc : c + 8 ≤ 32) {p : BitVec 64}
    (h : Within (S0 e.state + (96#64 + BitVec.ofNat 64 c)) 8 p) : stack e p := by
  rw [← BitVec.add_assoc] at h
  exact frame_stack adm (c := 96) (k := 32) (by omega)
    (within_shift_n (c := c) (n := 32) (hc := by omega) (hn := by norm_num) (h := h))

theorem memW_byte (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (hs : ¬stack e p)
    (hw : ¬walkBytes a.level p) : (memW e.state).read8 p = m p := by
  unfold memW
  split_ifs
  · exact m0_byte adm hs
  · have o : ∀ c, c + 8 ≤ 16 → ¬Within (cL e.state + 64#64 + BitVec.ofNat 64 c) 8 p := fun c hc h =>
      hw (walk_within he adm (within_shift_n (c := c) (n := 16) (hc := by omega) (hn := by norm_num) (h := h)))
    rw [read8_write64_out _ _ _ _ (by have := o 8 (by omega); rwa [BitVec.add_assoc] at this),
      read8_write64_out _ _ _ _ (by simpa using o 0 (by omega))]
    exact m0_byte adm hs
  · exact m0_byte adm hs

theorem memBl_byte (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (hs : ¬stack e p)
    (hw : ¬walkBytes a.level p) : mcOf e.state p = m p := by
  unfold mcOf memBl
  rw [read8_write64_out _ _ _ _ (fun h => hs (stack_slot adm 16 (by omega) (by simpa using h))),
    read8_write64_out _ _ _ _ (fun h => hs (stack_slot adm 8 (by omega) (by simpa using h))),
    read8_write64_out _ _ _ _ (fun h => hs (stack_slot adm 0 (by omega) (by simpa using h)))]
  exact memW_byte he adm hs hw

theorem S0_aligned (adm : Adm e m a) : (S0 e.state).toNat % 16 = 0 := by
  rw [S0_toNat adm]; have := adm.spAligned; have := room adm; omega

theorem slotOf_eq (adm : Adm e m a) : BitVec.ofNat 64 (slotOf e.state) = S0 e.state + 96#64 := by
  unfold slotOf
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem slot_fit (adm : Adm e m a) : slotOf e.state + 32 ≤ 2 ^ 64 := by
  unfold slotOf; rw [S0_toNat adm]; have := e.state.sp.isLt; have := room adm; omega

/-- The slot words at the BL. -/
theorem slot_read (s : State) :
    (memBl s).read64 (S0 s + 96#64) = slotP s ∧ (memBl s).read64 (S0 s + 104#64) = slotB s ∧
      (memBl s).read64 (S0 s + 112#64) = slotF s := by
  unfold memBl
  refine ⟨?_, ?_, ?_⟩
  · rw [read64_write64_sep _ _ _ _ (sep8_offsets (S0 s) 112 96 (by omega) (by norm_num) (by norm_num)),
      read64_write64_sep _ _ _ _ (sep8_offsets (S0 s) 104 96 (by omega) (by norm_num) (by norm_num)),
      read64_write64_same]
  · rw [read64_write64_sep _ _ _ _ (sep8_offsets (S0 s) 112 104 (by omega) (by norm_num) (by norm_num)),
      read64_write64_same]
  · rw [read64_write64_same]

theorem cs_lt (he : entry m a) (hg : childGap (D m a) (L m a) (idx m a) = false) :
    (Ref.cs m a).2.p < 2 ^ 64 ∧ (Ref.cs m a).2.b < 2 ^ 64 ∧ (Ref.cs m a).2.form < 2 ^ 64 := by
  have hp : (Ref.cs m a).2.p < 2 ^ 64 := by
    by_cases hmp : (L m a).mode = Ssz.Layout.modePositions
    · exact MerkleWalkBounds.ChildLevel.child_nowrap_pos m a he hmp hg
    · exact MerkleWalkBounds.child_p_lt m a.desc a.node a.slot (L m a) (idx m a) he.1.1 he.2.1
        he.2.2.2.2.2.2.1 hmp he.2.2.2.2.2.2.2.1
  by_cases h1 : (L m a).mode = modeFixed
  · have := Ref.fixed_cs (m := m) (a := a) h1
    refine ⟨hp, ?_, ?_⟩ <;> rw [this] at hp ⊢ <;> simp only at hp ⊢
    · exact hp
    · decide
  by_cases h2 : (L m a).mode = modeVariable
  · have := Ref.var_cs (m := m) (a := a) h2
    refine ⟨hp, ?_, ?_⟩ <;> rw [this] at hp ⊢ <;> simp only at hp ⊢
    · exact hp
    · decide
  by_cases h3 : (L m a).mode = Ssz.Layout.modePositions
  · obtain ⟨f, hf⟩ := ChildSlot.positionField_of_not_gap _ _ _ h3 hg
    have := ChildSlot.childSlot_pos (D m a) m (L m a) (idx m a) h3 f hf
    refine ⟨hp, ?_, ?_⟩ <;> rw [show Ref.cs m a = _ from this] <;> simp only
    · exact lt64 (m := m) (a.level + 24)
    · decide
  · obtain ⟨n, f, -, -, -, -, hcs, -⟩ := Ref.fields_facts he h1 h2 h3
    refine ⟨hp, ?_, ?_⟩ <;> rw [hcs] <;> simp only
    · exact lt64 _
    · decide

end

end Ssz.ARM64.ssz_child_level
