import SszProofs.ARM64.ssz_decode_value.Disp

/-!
Group (a), the dispatch at 6524 for a value in place (`slot.form = SSZ_FORM_PLACE`):
6524 `cbz x9` to 6560, `ssz_size` to X10, then 6564 to label 30 (variable size), 6572 to
label 40 (container), 6580 to label 20 (vector), else 6584 (label 10, the leaf).

- `JLeaf`: the continuation at 5336.
- `CurAt.mem_eq`, `kind_lt`.
- `disp_place`: from the state at 6524 with a place slot, `Done` by `J30`, `J40`, `J20`,
  `JLeaf`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 6584 (label 10), the fixed size leaf: X10 = `ssz_size`. -/
def JLeaf (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 6584 →
    (slotRef m a).form = Ssz.Layout.formPlace → (nd m a).sszSize ≠ 0 →
    (nd m a).kind ≠ Ssz.Layout.kindContainer → (nd m a).kind ≠ Ssz.Layout.kindVector →
    PartRegs m a u (slotRef m a).p (slotRef m a).b →
    u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize → CurAt m a u (st0 m a) → Done e m a stB

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem CurAt.mem_eq {u v : State} {st : Ssz.Reference.DState} (h : CurAt m a u st) (hm : v.mem = u.mem) :
    CurAt m a v st := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [hm]; exact h1, by rw [hm]; exact h2, fun w => by rw [hm]; exact h3 w⟩

theorem kind_lt (he : entry m a) : (nd m a).kind < 2 ^ 64 := by
  rw [nd, (node_of he).2.2]; exact u64_lt m _

/-- The registers kept by a stretch that writes only X10 and the flags. -/
theorem keep_regs {u v : State} (h : ∀ j, j ≠ 10#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) :
    ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
  intro j hj; apply h; rcases hj with rfl | rfl | rfl <;> decide

theorem partRegs_keep {u v : State} {r b : Nat} (h : ∀ j, j ≠ 10#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (p : PartRegs m a u r b) : PartRegs m a v r b :=
  ⟨by rw [h _ (by decide)]; exact p.x22, by rw [h _ (by decide)]; exact p.x23,
    by rw [h _ (by decide)]; exact p.x24, by rw [h _ (by decide)]; exact p.x25⟩

theorem disp_place (he : entry m a) (A : Adm e m a) (j20 : J20 stB e m a) (j30 : J30 stB e m a)
    (j40 : J40 stB e m a) (jl : JLeaf stB e m a) {u : State} {evs : List Event} (core : Core e m a u evs)
    (hl : evs.length ≤ 16) (pc : u.pc = e.base + BitVec.ofNat 64 6524)
    (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form = Ssz.Layout.formPlace) : Done e m a stB := by
  have klt := kind_lt he
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 6560) core.ctx pc (by decide) i6524 (by decide)
    (by rw [r9, hpl]; rfl)
  obtain ⟨ok, val, g2⟩ := node_word he A (c := 24) (by omega) 6560
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i6560 rfl (by decide)
    (by rw [j1.regs]; exact core.x20) ok
  have hs : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize := by
    rw [r2.val, val, nd, (node_of he).2.2]; rfl
  have k2 : ∀ j, j ≠ 10#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have m2 : u2.mem = u.mem := by rw [r2.mem, j1.mem]
  have sslt : (nd m a).sszSize < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  by_cases hz : (nd m a).sszSize = 0
  · -- label 30, a part in place
    obtain ⟨u3, s3, c3, j3⟩ := step_cbz_taken (ret := ret e) (d := 6820) c2 r2.pc (by decide) i6564 (by decide)
      (by rw [hs, hz])
    have k3 : ∀ j, j ≠ 10#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by rw [j3.regs, k2 j hj]
    have core3 := core.ext (s1.trans (s2.trans s3)) c3
      ((good_pev1 A 6524).append (g2.append (good_pev1 A 6564))) (keep_regs k3)
      (fun p _ => by rw [j3.mem, m2])
    exact j30 u3 _ _ _ _ core3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j3.pc (Or.inr ⟨hpl, hz, rfl, rfl, rfl⟩) (partRegs_keep k3 pr) (cur.mem_eq (by rw [j3.mem, m2]))
  · obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := ret e) c2 r2.pc (by decide) i6564
      (by rw [hs]; intro h; exact hz ((ofNat_eq_iff sslt (by decide)).mp h))
    obtain ⟨u4, s4, c4, f4⟩ := step_cmpi (ret := ret e) c3 j3.pc (by decide) i6568
    have k4 : ∀ j, j ≠ 10#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
      rw [f4.regs, j3.regs, k2 j hj]
    have m4 : u4.mem = u.mem := by rw [f4.mem, j3.mem, m2]
    have x24 : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by
      rw [j3.regs, k2 _ (by decide)]; exact pr.x24
    have hs4 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize := by rw [f4.regs, j3.regs, hs]
    by_cases hk9 : (nd m a).kind = Ssz.Layout.kindContainer
    · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 7276) c4 f4.pc (by decide) i6572 (by decide)
        (by rw [f4.pstate, eq_iff', x24, hk9]; rfl)
      have k5 : ∀ j, j ≠ 10#5 → u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
        rw [j5.regs, k4 j hj]
      have core5 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans s5)))) c5
        ((good_pev1 A 6524).append (g2.append ((good_pev1 A 6564).append ((good_pev1 A 6568).append
          (good_pev1 A 6572))))) (keep_regs k5) (fun p _ => by rw [j5.mem, m4])
      exact j40 u5 _ _ _ core5 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        j5.pc ⟨hk9, rfl, Or.inr ⟨hpl, hz, rfl⟩⟩ (by rw [k5 _ (by decide)]; exact pr.x22)
        (by rw [k5 _ (by decide)]; exact pr.x24) (by rw [k5 _ (by decide)]; exact pr.x25)
        (cur.mem_eq (by rw [j5.mem, m4]))
    · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) c4 f4.pc (by decide) i6572
        (by rw [f4.pstate, eq_iff', x24]; simp only [decide_eq_false_iff_not]; intro h
            exact hk9 ((ofNat_eq_iff klt (by decide)).mp h))
      obtain ⟨u6, s6, c6, f6⟩ := step_cmpi (ret := ret e) c5 j5.pc (by decide) i6576
      have k6 : ∀ j, j ≠ 10#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
        rw [f6.regs, j5.regs, k4 j hj]
      have m6 : u6.mem = u.mem := by rw [f6.mem, j5.mem, m4]
      have x24' : u5.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by
        rw [j5.regs, f4.regs]; exact x24
      have hs6 : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize := by rw [f6.regs, j5.regs, hs4]
      by_cases hk7 : (nd m a).kind = Ssz.Layout.kindVector
      · obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (ret := ret e) (d := 6720) c6 f6.pc (by decide) i6580
          (by decide) (by rw [f6.pstate, eq_iff', x24', hk7]; rfl)
        have k7 : ∀ j, j ≠ 10#5 → u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
          rw [j7.regs, k6 j hj]
        have core7 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))) c7
          ((good_pev1 A 6524).append (g2.append ((good_pev1 A 6564).append ((good_pev1 A 6568).append
            ((good_pev1 A 6572).append ((good_pev1 A 6576).append (good_pev1 A 6580)))))))
          (keep_regs k7) (fun p _ => by rw [j7.mem, m6])
        exact j20 u7 _ core7 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          j7.pc hpl hz hk7 (partRegs_keep k7 pr) (by rw [j7.regs, hs6]) (cur.mem_eq (by rw [j7.mem, m6]))
      · obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next (ret := ret e) c6 f6.pc (by decide) i6580
          (by rw [f6.pstate, eq_iff', x24']; simp only [decide_eq_false_iff_not]; intro h
              exact hk7 ((ofNat_eq_iff klt (by decide)).mp h))
        have k7 : ∀ j, j ≠ 10#5 → u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
          rw [j7.regs, k6 j hj]
        have core7 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))) c7
          ((good_pev1 A 6524).append (g2.append ((good_pev1 A 6564).append ((good_pev1 A 6568).append
            ((good_pev1 A 6572).append ((good_pev1 A 6576).append (good_pev1 A 6580)))))))
          (keep_regs k7) (fun p _ => by rw [j7.mem, m6])
        exact jl u7 _ core7 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          j7.pc hpl hz hk9 hk7 (partRegs_keep k7 pr) (by rw [j7.regs, hs6]) (cur.mem_eq (by rw [j7.mem, m6]))

end

end Ssz.ARM64.ssz_decode_value
