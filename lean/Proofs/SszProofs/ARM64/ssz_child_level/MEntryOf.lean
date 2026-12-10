import SszProofs.ARM64.ssz_child_level.PosVals

/-!
The machine facts `MEntry` of the run from the contract entry and `Admissible`,
and the child slot and node at the BL (`slotP`, `slotB`, `slotF`, `argA`) as the
reference child slot `Ref.cs`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Level levelAt formPlace formNested modeFixed modeVariable modeFields Descriptor
  descriptorAt)
open Ssz.Reference (walkFrom childGap)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem fixed_iff (he : entry m a) (adm : Adm e m a) : cM e.state = 1#64 ↔ (L m a).mode = modeFixed :=
  mode_eq he adm 1 (by norm_num)
theorem var_iff (he : entry m a) (adm : Adm e m a) : cM e.state = 2#64 ↔ (L m a).mode = modeVariable :=
  mode_eq he adm 2 (by norm_num)

theorem writable_notStack (adm : Adm e m a) {p : BitVec 64} (h : writable m a p) : ¬stack e p :=
  notStack adm (Or.inr h)

theorem frame_notW' (he : entry m a) (adm : Adm e m a) (p : BitVec 64)
    (h : Within (e.state.sp + (0 - BitVec.ofNat 64 128)) 96 p) : ¬W e.state p := by
  rw [← S0_eq] at h
  have hs : stack e p := frame_stack0 adm (by omega) h
  rintro ((h1 | h1) | h1)
  · unfold Within at h h1
    rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl] at h1
    bv_omega
  · exact writable_notStack adm (Or.inl (child_within he adm h1)) hs
  · exact writable_notStack adm (Or.inr (walk_within he adm h1)) hs

theorem walk_room (he : entry m a) (adm : Adm e m a) : WalkRoom (s0 e.state) (W e.state) (cL e.state) := by
  have hf := lvl_fit he
  refine ⟨fun i hi => ?_, fun p hp => Or.inr hp⟩
  have := enter_canWrite e.state.mem (e.state.sp + (0 - BitVec.ofNat 64 128)) (fun n => e.state.readReg64 (x n))
    (cL e.state + 64#64 + BitVec.ofNat 64 i) 1
  rw [← m0_eq] at this
  rw [this]
  apply (adm.writePerm _ _).2
  right
  rw [cL_eq adm, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, off_ofNat, off_ofNat]
  unfold walkBytes Ssz.Layout.Within
  rw [toNat_ofNat_lt (by omega)]; omega

theorem stack_perm (adm : Adm e m a) (k : Nat) (hk : k < 128) :
    e.state.mem.canRead (e.state.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true ∧
      e.state.mem.canWrite (e.state.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true := by
  rw [← S0_eq]
  exact adm.stackPerm _ (frame_stack0 adm (k := 128) (by omega) (within_offset _ k 128 hk (by omega)))

theorem rI_of (he : entry m a) (adm : Adm e m a) : RdOk (s0 e.state) (W0 e.state) (cX e.state + 0#64) := by
  have hf := idx_fit he
  rw [cX_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, off_ofNat]
  have hr : ∀ p, Ssz.Layout.Within (a.index + 0) 8 p → readable m a p := fun p hp => Or.inr (Or.inr (Or.inl hp))
  exact rdok0 adm (by omega) hr fun p hp => notW0 he adm (hr p hp)

theorem var_of (he : entry m a) (adm : Adm e m a) (h2 : cM e.state = 2#64) :
    RdOk (s0 e.state) (W0 e.state) (cL e.state + 64#64) ∧ RdOk (s0 e.state) (W0 e.state) (cL e.state + 72#64) ∧
    RdOk (s0 e.state) (W e.state) (cL e.state + 24#64) ∧
    (∀ k, k < nOf (m0 e.state) (cL e.state) (cI e.state) →
      RdOk (s0 e.state) (W e.state) (vAt (m0 e.state) k (v0Of (m0 e.state) (cL e.state) (cI e.state)) + 0#64)) ∧
    WalkRoom (s0 e.state) (W e.state) (cL e.state) := by
  have hm := (var_iff he adm).mp h2
  refine ⟨rdokL0 he adm 64 (by omega), rdokL0 he adm 72 (by omega), rdokL he adm 24 (by omega), ?_,
    walk_room he adm⟩
  intro k hk
  obtain ⟨i0, hi0, hn, hv⟩ := var_start he adm hm
  rw [hn] at hk
  rw [hv, var_scan he adm hm i0 hi0 k (by omega), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
  have hc := he.2.2.2.2.2.2.2.1
  obtain ⟨hf, hs⟩ := Ref.var_header he hm (i0 + k) (by omega)
  exact rdokA he adm (by omega) fun p hp => Or.inr (Or.inl (hs p hp))

theorem pos_iff (he : entry m a) (adm : Adm e m a) : cM e.state = 4#64 ↔ (L m a).mode = Ssz.Layout.modePositions :=
  (mode_eq he adm 4 (by norm_num)).trans Iff.rfl

theorem mentry (he : entry m a) (adm : Adm e m a) : MEntry e.base e.sha e.state :=
  ⟨adm.linked, adm.running, adm.pc, adm.spAligned, room adm, stack_perm adm, frame_notW' he adm, rI_of he adm,
    rdokL he adm 0 (by omega), rdokL he adm 16 (by omega),
    fun _ => ⟨rdokL he adm 24 (by omega), rdokL he adm 32 (by omega)⟩, var_of he adm,
    fun h1 h2 h4 => (cont_vals he adm (fun h => h1 ((fixed_iff he adm).mpr h))
      (fun h => h2 ((var_iff he adm).mpr h)) (fun h => h4 ((pos_iff he adm).mpr h))).ok,
    fun h4 => (pos_vals he adm ((pos_iff he adm).mp h4)).ok⟩

/-- The child slot and node at the BL. -/
theorem slot_vals (he : entry m a) (adm : Adm e m a) (hg : childGap (D m a) (L m a) (idx m a) = false) :
    slotP e.state = BitVec.ofNat 64 (Ref.cs m a).2.p ∧ slotB e.state = BitVec.ofNat 64 (Ref.cs m a).2.b ∧
      slotF e.state = BitVec.ofNat 64 (Ref.cs m a).2.form ∧
      argA e.state = BitVec.ofNat 64 ((D m a).nodeAddr (Ref.cs m a).1) := by
  have rA : (m0 e.state).read64 (cL e.state + 16#64) = BitVec.ofNat 64 (L m a).a := by
    have ha : u64At m (a.level + 16) = (L m a).a := rfl
    rw [rdL he adm 16 (by omega), ha]
  by_cases h1 : cM e.state = 1#64
  · have hm := (fixed_iff he adm).mp h1
    have hb : u64At m (a.level + 24) = (L m a).b := rfl
    have hc : u64At m (a.level + 32) = (L m a).c := rfl
    have hp : (m0 e.state).read64 (cL e.state + 24#64) + cI e.state * (m0 e.state).read64 (cL e.state + 32#64) =
        BitVec.ofNat 64 ((L m a).b + idx m a * (L m a).c) := by
      rw [rdL he adm 24 (by omega), rdL he adm 32 (by omega), cI_eq he adm, ← BitVec.ofNat_mul,
        ← BitVec.ofNat_add, hb, hc]
    have c1 : (Ref.cs m a).2.p = (L m a).b + idx m a * (L m a).c := by rw [Ref.fixed_cs hm]
    have c2 : (Ref.cs m a).2.b = (L m a).b + idx m a * (L m a).c := by rw [Ref.fixed_cs hm]
    have c3 : (Ref.cs m a).2.form = 0 := by rw [Ref.fixed_cs hm]; rfl
    unfold slotP slotB slotF argA
    simp only [if_pos h1, fP]
    rw [hp, rA, (Ref.node_addr he hg).2.2 (Or.inl hm), c1, c2, c3]
    exact ⟨rfl, rfl, rfl, rfl⟩
  by_cases h2 : cM e.state = 2#64
  · have hm := (var_iff he adm).mp h2
    have c1 : (Ref.cs m a).2.p = walkFrom m (idx m a) (L m a).b := by rw [Ref.var_cs hm]
    have c2 : (Ref.cs m a).2.b = walkFrom m (idx m a) (L m a).b := by rw [Ref.var_cs hm]
    have c3 : (Ref.cs m a).2.form = 1 := by rw [Ref.var_cs hm]; rfl
    unfold slotP slotB slotF argA
    simp only [if_neg h1, if_pos h2]
    rw [varV_eq he adm hm, rA, (Ref.node_addr he hg).2.2 (Or.inr hm), c1, c2, c3]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · by_cases h4 : cM e.state = 4#64
    · have pv := pos_vals he adm ((pos_iff he adm).mp h4)
      cases hp : posIdx e.state with
      | none => exact absurd (pv.gap.mp hp) (by rw [hg]; decide)
      | some k =>
        obtain ⟨hP, hA, hB, hF⟩ := pv.found k hp
        unfold slotP slotB slotF argA
        simp only [if_neg h1, if_neg h2, if_pos h4]
        rw [hP, hB, hA, hF]
        exact ⟨rfl, rfl, rfl, rfl⟩
    · have cv := cont_vals he adm (fun h => h1 ((fixed_iff he adm).mpr h)) (fun h => h2 ((var_iff he adm).mpr h))
        (fun h => h4 ((pos_iff he adm).mpr h))
      unfold slotP slotB slotF argA
      simp only [if_neg h1, if_neg h2, if_neg h4]
      rw [cv.p, cv.b, cv.node, cv.form]
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem childGap_mode (h : childGap (D m a) (L m a) (idx m a) = true) : (L m a).mode = Ssz.Layout.modePositions := by
  unfold childGap at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem found_of (he : entry m a) (adm : Adm e m a) (hg : childGap (D m a) (L m a) (idx m a) = false) :
    cM e.state = 4#64 → ∃ k, posIdx e.state = some k := by
  intro h4
  have pv := pos_vals he adm ((pos_iff he adm).mp h4)
  cases hp : posIdx e.state with
  | none => exact absurd (pv.gap.mp hp) (by rw [hg]; decide)
  | some k => exact ⟨k, rfl⟩

end

end Ssz.ARM64.ssz_child_level
