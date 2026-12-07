import SszProofs.RISCV64.ssz_decode_value.PubGF3

/-! Group F for two calls, part 4: the blocks of labels 44 and 46 (after pass 1) with explicit access
lists: `Good.j44pre` (0x14b8 → 0x14c4), `j44noneOk`, `j44noneBad`, `j46Ok`, `j46Bad`. -/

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
open Ssz.RISCV64.MerkleRec (addZ)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err fields_eq)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C : Call} (g : Good C)
include g

/-- Label 44, no variable field, the scope is the bytes read: accept. -/
theorem j44noneOk {st1 : DState} (hp64 : st1.pos < 2 ^ 64) (hle : pos C.m C.a ≤ st1.pos)
    (h0 : fv C (nd C).length = 0) (hsc : scope C.m C.a = st1.pos - pos C.m C.a) :
    RunC C 0x14c4 (V44 C st1) (M41 C (nd C).length st1) 0x18a2 (viewOk C)
      (fun mem => Frm C mem ∧ Cur C st1 mem) 3 := by
  have hs := span_ge
  have hsc64 : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have hrd64 : st1.pos - pos C.m C.a < 2 ^ 64 := by omega
  have R5 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF (R := Function.update (V44 C st1) 0 (some 0))
    (M := M41 C (nd C).length st1) at_344 (by omega) (by decide) rfl rfl (by rw [h0]; decide)))
  have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.brF at_348 (by omega) (by decide) rfl rfl
    (by rw [tkF_ne hsc64 hrd64]; simp [hsc])))
  have R7 := RunC.snoc R6 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18a2) at_34c (by omega) (by decide)
    (by decide)))
  refine R7.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun mem H => ⟨H.1, H.2.1.1⟩)
  unfold viewOk keep
  wkrF

/-- Label 44, no variable field, the scope is not the bytes read: refuse. -/
theorem j44noneBad {st1 : DState} (hp64 : st1.pos < 2 ^ 64) (hle : pos C.m C.a ≤ st1.pos)
    (h0 : fv C (nd C).length = 0) (hsc : ¬scope C.m C.a = st1.pos - pos C.m C.a) :
    RunC C 0x14c4 (V44 C st1) (M41 C (nd C).length st1) 0x18fe (viewErr C Status.SCOPE) (Frm C) 4 := by
  have hs := span_ge
  have hsc64 : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have hrd64 : st1.pos - pos C.m C.a < 2 ^ 64 := by omega
  have R5 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF (R := Function.update (V44 C st1) 0 (some 0))
    (M := M41 C (nd C).length st1) at_344 (by omega) (by decide) rfl rfl (by rw [h0]; decide)))
  have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18c4) at_348 (by omega) (by decide) rfl rfl
    (by rw [tkF_ne hsc64 hrd64]; simp [hsc]) (by decide)))
  have R7 := R6.trans (refuseC (C := C) at_744 at_746 (by omega) (by decide) (by decide)
    (by unfold keep; wkrF) (fun mem H => H.1))
  exact R7

/-- Label 46, the first variable field `i0`, its offset is the bytes read: on to 0x14fc. -/
theorem j46Ok (h40 : Is40 C) {st1 : DState} (hle : pos C.m C.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64)
    {i0 : Nat} (hi0 : i0 < (fRecs C).length) (hv0 : fieldVariable (fR C i0 hi0) = true)
    (hfv : fv C (nd C).length = fAddr C i0)
    (hq : pos C.m C.a + (fR C i0 hi0).sszOffset + 4 ≤ endAddr C.m C.a)
    (hfo : u32At C.m (pos C.m C.a + (fR C i0 hi0).sszOffset) = st1.pos - pos C.m C.a) :
    RunC C 0x14c4 (V44 C st1) (M41 C (nd C).length st1) 0x14fc (V41 C i0) (M41 C (nd C).length st1) 20 := by
  have hs := span_ge
  have hkd := h40.kind
  have hi0n : i0 < (nd C).length := by rw [← fRecs_len]; exact hi0
  obtain ⟨-, -, wso, -⟩ := fRecs_words g hi0
  obtain ⟨roS, alS, vS⟩ := g.fieldW hkd hi0n (c := 16) (by decide) (by decide)
  have hga := fAddr_ge g.ent i0
  have hfa64 : fAddr C i0 < 2 ^ 64 := by
    have := fAddr_fit g.ent hkd (k := i0 + 1) (by omega); rw [fAddr_succ] at this; omega
  have hrd64 : st1.pos - pos C.m C.a < 2 ^ 64 := by omega
  have R5 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT (R := Function.update (V44 C st1) 0 (some 0))
    (M := M41 C (nd C).length st1) (T := 0x14ce) at_344 (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, hfv, tkF_ne hfa64 (by decide)]; simp; omega) (by decide)))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.ld (vb := ofN (fAddr C i0))
    (val := ofN (fR C i0 hi0).sszOffset) at_34e (by omega) (by decide) (by decide)
    (by rw [← hfv]; rfl) alS (g.roR roS)
    (fun mem H => (g.roKeep64 H.1 roS).trans (by rw [vS, wso]))) (g.roQ roS))
  have R7 := RunC.snoc R6 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + (fR C i0 hi0).sszOffset))
    at_352 (by omega) (by decide) (by decide) rfl rfl (addC _ _)))
  have R17 := R7.trans (PathE.load32 g (q := pos C.m C.a + (fR C i0 hi0).sszOffset) (M := M41 C (nd C).length st1)
    at_354 at_358 at_35c at_35e at_362 at_366 at_368 at_36c at_370 at_372 (by omega) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl (BitVec.add_zero _) (BitVec.ofNat_add _ _).symm
    (BitVec.ofNat_add _ _).symm (BitVec.ofNat_add _ _).symm (by omega) hq (fun mem H => H.1))
  have hu64 : u32At C.m (pos C.m C.a + (fR C i0 hi0).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a + (fR C i0 hi0).sszOffset); omega
  have R18 := RunC.snoc R17 (RunC.f1 (ssz_encode_value.E.brF at_376 (by omega) (by decide) rfl rfl
    (by unfold u32At at hfo hu64; rw [tkF_ne hu64 hrd64]; simp [hfo])))
  have R19 := RunC.snoc R18 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (fAddr C i0)) at_37a (by omega)
    (by decide) (by decide) (by rw [← hfv]; rfl)))
  refine (R19.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
  unfold V41 keep
  wkrF

/-- Label 46, the first variable field `i0`, its offset is not the bytes read: refuse. -/
theorem j46Bad (h40 : Is40 C) {st1 : DState} (hle : pos C.m C.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64)
    {i0 : Nat} (hi0 : i0 < (fRecs C).length) (hv0 : fieldVariable (fR C i0 hi0) = true)
    (hfv : fv C (nd C).length = fAddr C i0)
    (hq : pos C.m C.a + (fR C i0 hi0).sszOffset + 4 ≤ endAddr C.m C.a)
    (hfo : ¬u32At C.m (pos C.m C.a + (fR C i0 hi0).sszOffset) = st1.pos - pos C.m C.a) :
    RunC C 0x14c4 (V44 C st1) (M41 C (nd C).length st1) 0x18fe (viewErr C Status.FIRST_OFFSET) (Frm C) 20 := by
  have hs := span_ge
  have hkd := h40.kind
  have hi0n : i0 < (nd C).length := by rw [← fRecs_len]; exact hi0
  obtain ⟨-, -, wso, -⟩ := fRecs_words g hi0
  obtain ⟨roS, alS, vS⟩ := g.fieldW hkd hi0n (c := 16) (by decide) (by decide)
  have hga := fAddr_ge g.ent i0
  have hfa64 : fAddr C i0 < 2 ^ 64 := by
    have := fAddr_fit g.ent hkd (k := i0 + 1) (by omega); rw [fAddr_succ] at this; omega
  have hrd64 : st1.pos - pos C.m C.a < 2 ^ 64 := by omega
  have R5 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT (R := Function.update (V44 C st1) 0 (some 0))
    (M := M41 C (nd C).length st1) (T := 0x14ce) at_344 (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, hfv, tkF_ne hfa64 (by decide)]; simp; omega) (by decide)))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.ld (vb := ofN (fAddr C i0))
    (val := ofN (fR C i0 hi0).sszOffset) at_34e (by omega) (by decide) (by decide)
    (by rw [← hfv]; rfl) alS (g.roR roS)
    (fun mem H => (g.roKeep64 H.1 roS).trans (by rw [vS, wso]))) (g.roQ roS))
  have R7 := RunC.snoc R6 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + (fR C i0 hi0).sszOffset))
    at_352 (by omega) (by decide) (by decide) rfl rfl (addC _ _)))
  have R17 := R7.trans (PathE.load32 g (q := pos C.m C.a + (fR C i0 hi0).sszOffset) (M := M41 C (nd C).length st1)
    at_354 at_358 at_35c at_35e at_362 at_366 at_368 at_36c at_370 at_372 (by omega) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl (BitVec.add_zero _) (BitVec.ofNat_add _ _).symm
    (BitVec.ofNat_add _ _).symm (BitVec.ofNat_add _ _).symm (by omega) hq (fun mem H => H.1))
  have hu64 : u32At C.m (pos C.m C.a + (fR C i0 hi0).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a + (fR C i0 hi0).sszOffset); omega
  have R18 := RunC.snoc R17 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18ec) at_376 (by omega) (by decide) rfl rfl
    (by unfold u32At at hfo hu64; rw [tkF_ne hu64 hrd64]; simp [hfo]) (by decide)))
  have R19 := R18.trans (refuseC (C := C) at_76c at_76e (by omega) (by decide) (by decide)
    (by unfold keep; wkrF) (fun mem H => H.1))
  exact R19.le (by omega)

end

extract_runc Good.j44pre as j44pre_acc
extract_runc j44noneOk as j44noneOk_acc
extract_runc j44noneBad as j44noneBad_acc
extract_runc j46Ok as j46Ok_acc
extract_runc j46Bad as j46Bad_acc

#print j44pre_acc_A
#print j46Ok_acc_A

end Ssz.RISCV64.ssz_decode_value
