import SszProofs.RISCV64.ssz_encode_value.Elems70

/-! Label 70: the offset table's holes (0x12d2 to 0x12e2), the loop, and its exit to label 90. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- At label 60: s7 = the element node, s8 = the count, s9 = the first entry. -/
def view60 (C : Call) (ne c a : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(23, ofN ne), (24, ofN c), (25, ofN a)])

theorem W70_zero (C : Call) (e0 c a : Nat) : (W70 C e0 c a 0).size = 4 * c := by
  show (nestBefore _ _ _ _ _ 0 _).size = _
  simp [nestBefore, holeBytes, ByteArray.size]

/-- The steps of entries `k` and on. -/
def steps70 (C : Call) (e0 a k c : Nat) (w : Bool) : Nat :=
  ((List.range' k (c - k)).map fun j => step70 C e0 a j w).sum + 1

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {e0 c a : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .elems e0 c a)
  (hs : (nodeRec (D C.m C.a) e0).sszSize = 0) (hc64 : c < 2 ^ 62)
include IH hBl hBb href hb hs hc64

theorem loop70 : ∀ d k, c - k = d → k ≤ c →
    RunO C (Acc70 C e0 c a k) 0x12e2 (view70 C ((D C.m C.a).nodeAddr e0) c a k)
      (fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
      0x1340 (view70 C ((D C.m C.a).nodeAddr e0) c a c) (fun e m' => Inv C e m' (W70 C e0 c a c) (fun _ => False))
      (steps70 C e0 a k c (writes C.m C.a)) := by
  have sp := span_ge
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = c := by omega
    subst hk'
    refine ⟨fun _ => ?_, fun h => absurd (acc70_end C e0 k a) h⟩
    refine (RunG.mono (G.brT at_2d2 (by omega) (by decide) (T := 0x1340) (vx := fun _ _ => ofN k)
      (vy := fun _ _ => ofN k) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => geu_true (le_refl _) (by omega))
      (by decide)) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun e m' g mem I => I.holes fun i h => by unfold holes70 at h; omega)).le ?_
    unfold steps70; simp
  | succ d ih =>
    intro k hd hk
    have hkc : k < c := by omega
    have hpc : ParentCall C.m C.a e0 (nestSlot C.m a k)
        (patchOffset (W70 C e0 c a k) (ByteArray.empty.size + 4 * k) ((W70 C e0 c a k).size - ByteArray.empty.size)) :=
      .elemVar hb hs hkc
    have e1 := nest70C_iff href hpc
    have e2 := acc70_succ C e0 c a hkc
    refine (((iter70 IH hBl hBb href hb hs hc64 hkc).trans (fun _ => ih (k + 1) (by omega) (by omega))).iff
      (by rw [e2, e1])).le ?_
    unfold steps70
    rw [show c - k = (c - (k + 1)) + 1 by omega, List.range'_succ]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The holes of the offset table, then the loop. -/
theorem body70 :
    RunO C (Acc70 C e0 c a 0) 0x12d2 (view60 C ((D C.m C.a).nodeAddr e0) c a)
      (fun e m' => Inv C e m' .empty (fun _ => False))
      0x1340 (view70 C ((D C.m C.a).nodeAddr e0) c a c) (fun e m' => Inv C e m' (W70 C e0 c a c) (fun _ => False))
      (5 + steps70 C e0 a 0 c (writes C.m C.a)) := by
  have sp := span_ge
  have hz := W70_zero C e0 c a
  have h4c : 4 * c ≤ encodedLength C.m C.a := by
    by_cases hc0 : c = 0
    · omega
    · have hpc : ParentCall C.m C.a e0 (nestSlot C.m a 0)
          (nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a 0 .empty) := .elemVar hb hs (by omega)
      obtain ⟨cb, -, -, -, hroom, -⟩ := child_walk href hpc
      rw [nestPre_eq, patch_size' (W70 C e0 c a 0) (4 * 0) _ (by omega)] at hroom; omega
  have S1 := (((G.ld at_2c2 (by omega) (by decide) (by decide) (C := C) (R := view60 C ((D C.m C.a).nodeAddr e0) c a)
      (M := fun e m' => Inv C e m' .empty (fun _ => False)) (vb := ofN C.a.cursor)
      (val := fun _ _ => ofN (out C.m C.a)) (fun _ _ _ => rfl) (fun _ _ _ => cur_al href)
      (fun e m' g => by rw [add0]; exact g.canRCur)
      (fun e m' g mem I => by rw [add0, I.cur64 g]; simp) (fun e m' g => by rw [add0]; exact g.qCurR)).trans
    (G.slli at_2c6 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN c) (val := fun _ _ => ofN (4 * c))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => ofN_shl2 (by omega)))).trans
    (G.add at_2ca (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (4 * c)) (vy := fun _ _ => ofN (out C.m C.a))
      (val := fun _ _ => ofN (out C.m C.a + (W70 C e0 c a 0).size)) (fun _ _ _ => by simp [upd])
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
      (fun _ _ _ => by rw [hz, Nat.add_comm, BitVec.ofNat_add]))).trans
    (G.sd at_2cc (by omega) (by decide) (vb := ofN C.a.cursor) (N' := 0x12e0) (vr := fun _ _ => ofN (out C.m C.a + (W70 C e0 c a 0).size))
      (M' := fun e m' => Inv C e m' (W70 C e0 c a 0) (holes70 c 0))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp [upd]) (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canWCur)
      (fun e m' g mem I => by
        rw [add0]
        exact I.stCur g (by omega) fun i hi hh => absurd ⟨by omega, by omega⟩ hh)
      (fun e m' g => by rw [add0]; exact g.qCurW))
  refine (RunO.cons (RunG.mono (S1.trans (G.li at_2d0 (by omega) (by decide) (by decide) (N' := 0x12e2)))
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold view70 coreL; wk) (fun _ _ _ _ h => h))
    (loop70 IH hBl hBb href hb hs hc64 c 0 (by omega) (by omega))).le (by omega)

end

end Ssz.RISCV64.ssz_encode_value
