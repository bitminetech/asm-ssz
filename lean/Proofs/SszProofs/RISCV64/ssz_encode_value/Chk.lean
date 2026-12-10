import SszProofs.RISCV64.ssz_encode_value.Loops

/-! The offset check of `ssz_encode_value` (labels 46 and 71): `ld t3, 0(s3)`, `sub t3, t3, s9`
(or `s10`), `srli t2, t3, 32`, `bnez t2, 281f`. The offset is the size of the walk state, and
the block refuses with `RANGE` when it is 2^32 or more. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem ofN_sub_add (a b : Nat) : ofN (a + b) - ofN a = ofN b := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem ofN_shr32 {x : Nat} (h : x < 2 ^ 64) : ofN x >>> (32 : BitVec 6).toNat = ofN (x / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have h6 : (32 : BitVec 6).toNat = 32 := rfl
  rw [BitVec.toNat_ushiftRight, h6, toNat_of h, toNat_of (by omega), Nat.shiftRight_eq_div_pow]

section
variable {C : Call}

theorem chkOffset {N : Nat} {rS : Reg} {imm : Addr} (hr28 : rS ≠ 28) (hr7 : rS ≠ 7)
    (l0 : localAt N = some (.base (.scalar ⟨.load .double 28 19 0x0, 4⟩)))
    (l1 : localAt (N + 4) = some (.base (.sub 28 28 rS)))
    (l2 : localAt (N + 8) = some (.base (.scalar ⟨.srli 7 28 32, 4⟩)))
    (l3 : localAt (N + 12) = some (.base (.scalar ⟨.branch .ne 7 0 imm, 4⟩)))
    (ht : ofN (N + 12) + imm = ofN (0x1010 + 0x334)) (span : N + 16 ≤ imageSpan) (ev : N % 2 = 0)
    {R : V} (T : Tail C R) {W : ByteArray} {H : Nat → Prop}
    (hS : ∀ e m', Good C e m' → R e m' rS = some (ofN (out C.m C.a)))
    (hfit : out C.m C.a + W.size < 2 ^ 64) :
    RunO C (W.size < 2 ^ 32) N R (fun e m' => Inv C e m' W H) (N + 16)
      (upd (upd R 28 fun _ _ => ofN W.size) 7 fun _ _ => ofN (W.size / 2 ^ 32))
      (fun e m' => Inv C e m' W H) 7 := by
  have e4 : (N + 4) % 2 = 0 := by omega
  have e8 : (N + 8) % 2 = 0 := by omega
  have e12 : (N + 12) % 2 = 0 := by omega
  have S1 := G.ld l0 (by omega) ev (by decide) (C := C) (R := R) (M := fun e m' => Inv C e m' W H)
    (b := 19) (vb := ofN C.a.cursor) (imm := 0x0) (val := fun _ _ => ofN (out C.m C.a + W.size)) (N' := N + 4)
    (fun e m' g => (T e m' g).2.2.2.2) (fun e m' g => by rw [add0]; exact g.curAl)
    (fun e m' g => by rw [add0]; exact g.canRCur)
    (fun e m' g mem I => by rw [add0]; exact I.cur64 g) (fun e m' g => by rw [add0]; exact g.qCurR)
  have S2 := G.sub l1 (by omega) e4 (by decide) (C := C)
    (R := upd R 28 fun _ _ => ofN (out C.m C.a + W.size)) (M := fun e m' => Inv C e m' W H)
    (vx := fun _ _ => ofN (out C.m C.a + W.size)) (vy := fun _ _ => ofN (out C.m C.a))
    (val := fun _ _ => ofN W.size) (N' := N + 8) (fun _ _ _ => by simp [upd])
    (fun e m' g => by simp only [upd, Function.update_of_ne hr28]; exact hS e m' g)
    (fun _ _ _ => ofN_sub_add _ _)
  have S3 := G.srli l2 (by omega) e8 (by decide) (C := C)
    (R := upd (upd R 28 fun _ _ => ofN (out C.m C.a + W.size)) 28 fun _ _ => ofN W.size)
    (M := fun e m' => Inv C e m' W H) (dst := 7) (x := 28) (c := 32)
    (vx := fun _ _ => ofN W.size) (val := fun _ _ => ofN (W.size / 2 ^ 32)) (N' := N + 12) (fun _ _ _ => by simp [upd])
    (fun _ _ _ => ofN_shr32 (by omega))
  have T1 : Tail C (upd (upd (upd R 28 fun _ _ => ofN (out C.m C.a + W.size)) 28 fun _ _ => ofN W.size) 7
      fun _ _ => ofN (W.size / 2 ^ 32)) :=
    ((T.upd (by decide) (by decide) (by decide) (by decide) (by decide) _).upd (by decide) (by decide) (by decide)
      (by decide) (by decide) _).upd (by decide) (by decide) (by decide) (by decide) (by decide) _
  have S4 := brNe281 l3 (by omega) e12 ht T1 (M := fun e m' => Inv C e m' W H)
    (fun _ _ _ _ I => ⟨_, _, I⟩) (v := W.size / 2 ^ 32) (fun _ _ _ => by simp [upd]) (by omega)
    (ok := W.size < 2 ^ 32) (by rw [Nat.div_eq_zero_iff]; simp) (N' := N + 16) (by omega)
  refine (RunO.mono (RunO.cons ((S1.trans S2).trans S3) S4) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_
    (fun _ _ _ _ h => h)).le (by omega)
  intro e m' g x v hx
  by_cases x7 : x = 7
  · subst x7; simpa [upd] using hx
  by_cases x28 : x = 28
  · subst x28; simp [upd, Function.update_of_ne x7] at hx ⊢; exact hx
  · simp only [upd, Function.update_of_ne x7, Function.update_of_ne x28] at hx ⊢
    exact hx

end

end Ssz.RISCV64.ssz_encode_value
