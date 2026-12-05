import SszProofs.RISCV64.ssz_encode_value.CallG

/-! A whole `SER_CHILD` (slot words, moves, `jal`, the callee) as one `RunG` block. After
it only zero, `sp` and the callee-saved registers keep their values (`keepV`). -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall fuelC)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

instance (x : Reg) : Decidable (KeepReg x) := by unfold KeepReg; infer_instance

/-- The view restricted to the registers a call keeps. -/
def keepV (R : V) : V := fun e m' x => if KeepReg x then R e m' x else none

theorem keepV_of {R : V} {e : Env} {m' : Bytes} {x : Reg} (h : KeepReg x) : keepV R e m' x = R e m' x := by
  unfold keepV; rw [if_pos h]

theorem keepV_sub {R : V} {e : Env} {m' : Bytes} : ∀ x v, keepV R e m' x = some v → R e m' x = some v ∧ KeepReg x := by
  intro x v h
  unfold keepV at h
  split at h
  · exact ⟨h, by assumption⟩
  · cases h

theorem serG {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
    {N : Nat} {rp rb rn : Reg} {rel : Addr} {t : SlotRef} (L : CallAt N rp rb rn (ofN t.form) rel)
    {R : V} {W : ByteArray} {H : Nat → Prop} {j : Nat}
    (hc : ParentCall C.m C.a j t W) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64)
    (h2 : ∀ e m', Good C e m' → R e m' 2 = some C.spc)
    (h9 : ∀ e m', Good C e m' → R e m' 9 = some (ofN C.a.ctx))
    (h19 : ∀ e m', Good C e m' → R e m' 19 = some (ofN C.a.cursor))
    (hp : ∀ e m', Good C e m' → R e m' rp = some (ofN t.p)) (hb : ∀ e m', Good C e m' → R e m' rb = some (ofN t.b))
    (hn : ∀ e m', Good C e m' → R e m' rn = some (ofN ((D C.m C.a).nodeAddr j))) (hn17 : rn ≠ 17) :
    RunG C N R (fun e m' => Inv C e m' W H) (N + 20) (afterV C (keepV R) j t) (afterM C W H j t)
      (8 + (1 + stepsFor (cbLen C j t) (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j))) := by
  have sm := L.small; have ev := L.even; have sp := L.span
  have S1 := slotG L (W := W) (H := H) (tp := t.p) (tb := t.b) h2 h9 h19 hp hb hn hn17
  refine S1.trans (callG IH hBl hBb L.l8 L.target (by omega) (by omega) hc ht ?_ ?_ ?_ ?_ ?_ ?_)
  · intro e m' g; simp (config := {decide := true}) [callView, upd, Function.update_apply]; exact h2 e m' g
  · intro e m' g; simp (config := {decide := true}) [callView, upd, Function.update_apply]
  · intro e m' g; simp (config := {decide := true}) [callView, upd, Function.update_apply]
  · intro e m' g; simp (config := {decide := true}) [callView, upd, Function.update_apply]
  · intro e m' g; simp (config := {decide := true}) [callView, upd, Function.update_apply]
  · intro e m' g x v hx
    obtain ⟨h1, hk⟩ := keepV_sub x v hx
    refine ⟨?_, hk⟩
    have n17 : x ≠ 17 := by rintro rfl; simp [KeepReg, Machine.calleeSaved] at hk
    have n11 : x ≠ 11 := by rintro rfl; simp [KeepReg, Machine.calleeSaved] at hk
    have n10 : x ≠ 10 := by rintro rfl; simp [KeepReg, Machine.calleeSaved] at hk
    have n12 : x ≠ 12 := by rintro rfl; simp [KeepReg, Machine.calleeSaved] at hk
    have n13 : x ≠ 13 := by rintro rfl; simp [KeepReg, Machine.calleeSaved] at hk
    simp only [callView, upd, Function.update_apply, if_neg n17, if_neg n11, if_neg n10, if_neg n12, if_neg n13]
    exact h1

/-- The view after a call that accepts: the registers a call keeps, and `a0 = 0`. -/
def okV (C : Call) (R : V) : V := upd (keepV R) 10 fun _ _ => 0

theorem okV_of {C : Call} {R : V} {e : Env} {m' : Bytes} {x : Reg} (h : x ≠ 10) (hk : KeepReg x) :
    okV C R e m' x = R e m' x := by
  unfold okV upd; rw [Function.update_of_ne h]; exact keepV_of hk

/-- A call that accepts (a child of a fixed-size type, or any child in write mode). -/
theorem serGok {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
    {N : Nat} {rp rb rn : Reg} {rel : Addr} {t : SlotRef} (L : CallAt N rp rb rn (ofN t.form) rel)
    {R : V} {W : ByteArray} {H : Nat → Prop} {j : Nat}
    (hc : ParentCall C.m C.a j t W) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64)
    (h2 : ∀ e m', Good C e m' → R e m' 2 = some C.spc)
    (h9 : ∀ e m', Good C e m' → R e m' 9 = some (ofN C.a.ctx))
    (h19 : ∀ e m', Good C e m' → R e m' 19 = some (ofN C.a.cursor))
    (hp : ∀ e m', Good C e m' → R e m' rp = some (ofN t.p)) (hb : ∀ e m', Good C e m' → R e m' rb = some (ofN t.b))
    (hn : ∀ e m', Good C e m' → R e m' rn = some (ofN ((D C.m C.a).nodeAddr j))) (hn17 : rn ≠ 17)
    (hok : okOf C j t = true) :
    RunG C N R (fun e m' => Inv C e m' W H) (N + 20) (okV C R)
      (fun e m' => Inv C e m' (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) j t W) H)
      (8 + (1 + stepsFor (cbLen C j t) (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j))) := by
  refine RunG.mono (serG IH hBl hBb L hc ht h2 h9 h19 hp hb hn hn17) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun e m' _ x v hx => ?_) (fun e m' _ mem I => I.1 hok)
  by_cases x10 : x = 10
  · subst x10
    simp only [okV, upd, Function.update_self, Option.some.injEq] at hx
    simp only [afterV, upd, Function.update_self, statusOf, hok]
    rw [← hx]; rfl
  · simp only [okV, afterV, upd, Function.update_of_ne x10] at hx ⊢
    exact hx

end Ssz.RISCV64.ssz_encode_value
