import SszProofs.RISCV64.ssz_decode_value.PathA2

/-! The dispatch (0x11c2 to labels 20, 30, 40 and the leaf at 0x11f0) and the inner verdict
of each case. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## The inner verdict per case -/

section
variable {C : Call}

theorem rA_place (hp : (sl C).form = formPlace) : rA C = (sl C).p := by unfold rA; rw [if_neg (not_not.mpr hp)]
theorem bA_place (hp : (sl C).form = formPlace) : bA C = (sl C).b := by unfold bA; rw [if_neg (not_not.mpr hp)]
theorem stA_place (hp : (sl C).form = formPlace) : stA C = st0 C := by unfold stA; rw [if_neg (not_not.mpr hp)]
theorem rA_non (hp : (sl C).form ≠ formPlace) : rA C = (sl C).p + 8 := by unfold rA; rw [if_pos hp]
theorem bA_non (hp : (sl C).form ≠ formPlace) : bA C = (sl C).p := by unfold bA; rw [if_pos hp]
theorem stA_non (hp : (sl C).form ≠ formPlace) :
    stA C = { st0 C with next := (sl C).p + (nd C).valueFixed } := by unfold stA; rw [if_pos hp]

theorem inner_30p (hp : (sl C).form = formPlace) (hs : (nd C).sszSize = 0) :
    inner C = decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
      (endAddr C.m C.a) (stA C) := by
  rw [rA_place hp, bA_place hp, stA_place hp, inner_eq]
  unfold sl at hp; unfold nd at hs
  simp only [stepInner]
  rw [if_neg (not_not.mpr hp), if_pos hs]
  rfl

theorem inner_30n (hp : (sl C).form ≠ formPlace) (hk : (nd C).kind ≠ kindContainer) :
    inner C = decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
      (endAddr C.m C.a) (stA C) := by
  rw [rA_non hp, bA_non hp, stA_non hp, inner_eq]
  unfold sl at hp; unfold nd at hk
  simp only [stepInner]
  rw [if_pos hp, if_neg hk]
  rfl

theorem inner_40p (hp : (sl C).form = formPlace) (hs : (nd C).sszSize ≠ 0) (hk : (nd C).kind = kindContainer) :
    inner C = decFields (D C.m C.a) C.m (childOf C) (nd C) (sl C).p (scope C.m C.a) (endAddr C.m C.a) (stA C) := by
  rw [stA_place hp, inner_eq]
  unfold sl at hp; unfold nd at hs hk
  simp only [stepInner]
  rw [if_neg (not_not.mpr hp), if_neg hs, if_pos hk]
  rfl

theorem inner_40n (hp : (sl C).form ≠ formPlace) (hk : (nd C).kind = kindContainer) :
    inner C = decFields (D C.m C.a) C.m (childOf C) (nd C) (sl C).p (scope C.m C.a) (endAddr C.m C.a) (stA C) := by
  rw [stA_non hp, inner_eq]
  unfold sl at hp; unfold nd at hk
  simp only [stepInner]
  rw [if_pos hp, if_pos hk]
  rfl

theorem inner_20 (h : Is20 C) : inner C = vec20 C := by
  obtain ⟨hp, hs, hk, hv⟩ := h
  rw [inner_eq]
  unfold sl at hp; unfold nd at hs hk hv
  simp only [stepInner]
  rw [if_neg (not_not.mpr hp), if_neg hs, if_neg hk, if_pos hv]
  rfl

theorem inner_leaf (h : IsLeaf C) :
    inner C = decLeaf C.m (nd C) (sl C).p (scope C.m C.a) (endAddr C.m C.a) (st0 C) := by
  obtain ⟨hp, hs, hk, hv⟩ := h
  rw [inner_eq]
  unfold sl at hp; unfold nd at hs hk hv
  simp only [stepInner]
  rw [if_neg (not_not.mpr hp), if_neg hs, if_neg hk, if_neg hv]
  rfl

end

/-! ## The dispatch runs -/

/-- After `ld t1, 0x18(s2)` at 0x11dc. -/
def V1 (C : Call) : Regs := Function.update (V0' C) 6 (some (ofN (nd C).sszSize))

/-- After `li t5, 9`. -/
def V2 (C : Call) : Regs := Function.update (V1 C) 30 (some 9)

/-- After `li t5, 7`. -/
def V3 (C : Call) : Regs := Function.update (V2 C) 30 (some 7)

/-- The view of the non-place head after the `cursor.next` store. -/
def VN (C : Call) : Regs := Function.update (V0' C) 6 (some (ofN ((sl C).p + (nd C).valueFixed)))

section
variable {C : Call} (g : Good C)
include g

theorem placeHead (hp : (sl C).form = formPlace) : RunC C 0x11c2 (V0' C) (M0 C) 0x11dc (V0' C) (M0 C) 1 :=
  (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x11dc) (vx := ofN (sl C).form) (vy := 0) at_42
    (by have := span_ge; omega) (by decide) (by rw [Function.update_of_ne (by decide)]; rfl) (by simp)
    (by rw [hp]; decide) (pcAdd (k := 0x1a) rfl)))).mono (fun _ _ h => h) (fun _ h => h) (upd_keep rfl)
    (fun _ h => h)

theorem sizeLd : RunC C 0x11dc (V0' C) (M0 C) 0x11e0 (V1 C) (M0 C) 1 :=
  RunC.f2 (ssz_encode_value.E.ld (val := ofN (nd C).sszSize) at_5c (by have := span_ge; omega) (by decide)
    (by decide) (rfl : V0' C 18 = some (ofN C.a.node)) (g.argAl (k := 24) (by decide) (by decide))
    (g.roR (g.argRO (k := 24) (by decide)))
    (fun mem h => by rw [g.sszEq]; exact g.ndRd h.1 (k := 24) (by decide)))
    (g.roQ (g.argRO (k := 24) (by decide)))

theorem sizeZ (hs : (nd C).sszSize = 0) : RunC C 0x11e0 (V1 C) (M0 C) 0x12a8 (V1 C) (M0 C) 1 :=
  (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x12a8) (vx := ofN (nd C).sszSize) (vy := 0) at_60
    (by have := span_ge; omega) (by decide) (by rw [Function.update_of_ne (by decide)]; rfl) (by simp)
    (by rw [hs]; decide) (pcAdd (k := 0xc8) rfl)))).mono (fun _ _ h => h) (fun _ h => h) (upd_keep rfl)
    (fun _ h => h)

theorem sizeNZ (hs : (nd C).sszSize ≠ 0) : RunC C 0x11e0 (V1 C) (M0 C) 0x11e4 (V1 C) (M0 C) 1 :=
  (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).sszSize) (vy := 0) at_60
    (by have := span_ge; omega) (by decide) (by rw [Function.update_of_ne (by decide)]; rfl) (by simp)
    (by
      rw [o0, tk_eq (by have := g.bounds.1; omega) (by decide)]
      simp only [decide_eq_false_iff_not]; exact hs)))).mono (fun _ _ h => h) (fun _ h => h) (upd_keep rfl)
    (fun _ h => h)

theorem li9 : RunC C 0x11e4 (V1 C) (M0 C) 0x11e6 (V2 C) (M0 C) 1 :=
  RunC.f1 (ssz_encode_value.E.li at_64 (by have := span_ge; omega) (by decide) (by decide))

theorem kind9 (hk : (nd C).kind = kindContainer) : RunC C 0x11e6 (V2 C) (M0 C) 0x1428 (V2 C) (M0 C) 1 :=
  RunC.f1 (ssz_encode_value.E.brT (T := 0x1428) (vx := ofN (nd C).kind) (vy := ofN 9) at_66
    (by have := span_ge; omega) (by decide) rfl rfl
    (by rw [tk_eq g.kindLt (by decide), hk]; rfl) (pcAdd (k := 0x242) rfl))

theorem kindN9 (hk : (nd C).kind ≠ kindContainer) : RunC C 0x11e6 (V2 C) (M0 C) 0x11ea (V2 C) (M0 C) 1 :=
  RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).kind) (vy := ofN 9) at_66
    (by have := span_ge; omega) (by decide) rfl rfl
    (by rw [tk_eq g.kindLt (by decide)]; simp only [decide_eq_false_iff_not]; exact hk))

theorem li7 : RunC C 0x11ea (V2 C) (M0 C) 0x11ec (V3 C) (M0 C) 1 :=
  RunC.f1 (ssz_encode_value.E.li at_6a (by have := span_ge; omega) (by decide) (by decide))

theorem kind7 (hk : (nd C).kind = kindVector) : RunC C 0x11ec (V3 C) (M0 C) 0x1260 (V3 C) (M0 C) 1 :=
  RunC.f1 (ssz_encode_value.E.brT (T := 0x1260) (vx := ofN (nd C).kind) (vy := ofN 7) at_6c
    (by have := span_ge; omega) (by decide) rfl rfl
    (by rw [tk_eq g.kindLt (by decide), hk]; rfl) (pcAdd (k := 0x74) rfl))

theorem kindN7 (hk : (nd C).kind ≠ kindVector) : RunC C 0x11ec (V3 C) (M0 C) 0x11f0 (V3 C) (M0 C) 1 :=
  RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).kind) (vy := ofN 7) at_6c
    (by have := span_ge; omega) (by decide) rfl rfl
    (by rw [tk_eq g.kindLt (by decide)]; simp only [decide_eq_false_iff_not]; exact hk))

/-- The head of a value not in place: `cursor.next := p + value_fixed` (0x11c2..0x11d0). -/
theorem nonHead (hp : (sl C).form ≠ formPlace) :
    RunC C 0x11c2 (V0' C) (M0 C) 0x11d0 (VN C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 4 := by
  have hsp := span_ge
  have S1 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (V0' C) 0 (some 0)) (M := M0 C)
    (vx := ofN (sl C).form) (vy := 0) at_42 (by omega) (by decide)
    (by rw [Function.update_of_ne (by decide)]; rfl) (by simp)
    (by
      simp only [Branch.taken, beq_eq_false_iff_ne, ne_eq]
      exact fun e => hp (ofN_inj g.form_lt (by decide) (e.trans o0)))))).mono (fun _ _ h => h) (fun _ h => h)
      (upd_keep (R := V0' C) rfl) (fun _ h => h)
  have S2 := RunC.snoc S1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (nd C).valueFixed) at_46 (by omega)
    (by decide) (by decide) (rfl : V0' C 18 = some (ofN C.a.node)) (g.argAl (k := 48) (by decide) (by decide))
    (g.roR (g.argRO (k := 48) (by decide)))
    (fun mem h => by rw [g.vfEq]; exact g.ndRd h.1 (k := 48) (by decide)))
    (g.roQ (g.argRO (k := 48) (by decide))))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (nd C).valueFixed) (vy := ofN (sl C).p)
    (val := ofN ((sl C).p + (nd C).valueFixed)) at_4a
    (by omega) (by decide) (by decide) (by simp) (by rw [Function.update_of_ne (by decide)]; rfl)
    (by rw [addN, Nat.add_comm])))
  have S4 := RunC.snoc S3 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (stA C) mem)
    (vb := cur C) (vr := ofN ((sl C).p + (nd C).valueFixed)) at_4c (by omega) (by decide)
    (by rw [Function.update_of_ne (by decide)]; rfl) (by simp)
    (g.curAl (k := 8) (by decide) (by decide)) (g.curWr (k := 8) (by decide))
    (fun mem h => by
      rw [stA_non hp]
      exact g.nextStore h.1 h.2 (nows _ rfl) _))
    (by have := g.qCur (k := 8) (by decide) true; simpa using this))
  refine S4.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  intro x v h
  unfold VN at h
  by_cases e : x = 6
  · subst e; rw [Function.update_self] at h ⊢; exact h
  · rw [Function.update_of_ne e] at h ⊢; rw [Function.update_of_ne e]; exact h

end

end Ssz.RISCV64.ssz_decode_value
