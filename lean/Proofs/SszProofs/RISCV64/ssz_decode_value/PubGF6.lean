import SszProofs.RISCV64.ssz_decode_value.PubGF5

/-! Group F for two calls, part 6: the blocks of labels 47 and 49 (span checks, the code after a
child call of label 49) with explicit access lists: `s47Nok`, `s47Nbad`, `s47Jok`, `s47Jbad`,
`e49`, `pre49`, `fErr49`, `f49Nok`, `f49Jok`. -/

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
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C : Call} (g : Good C)
include g

/-- Label 47, the last variable field, its span is ordered: on to label 49. -/
theorem s47Nok {st1 : DState} {i : Nat} (hi : i < (fRecs C).length)
    (hstart64 : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) < 2 ^ 64)
    (hok : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ scope C.m C.a) :
    RunC C 0x1572 (W47 C i 0 (ofN (scope C.m C.a)) (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
      (M41 C (nd C).length st1) 0x1584 (V49 C) (M41 C (nd C).length st1) 2 := by
  have hs := span_ge
  have hsc64 : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have B1 := RunC.f1 (C := C) (ssz_encode_value.E.brT
    (R := W47 C i 0 (ofN (scope C.m C.a)) (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
    (M := M41 C (nd C).length st1) (T := 0x157c) at_3f2 (by omega) (by decide) rfl rfl
    (by rw [tkF_geu hsc64 hstart64]; simp; omega) (by decide))
  have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1584) at_3fc (by omega)
    (by decide) rfl rfl (by decide) (by decide))))
  refine B2.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V49 keep
  wkrF

/-- Label 47, the last variable field, its span is not ordered: refuse. -/
theorem s47Nbad {st1 : DState} {i : Nat} (hi : i < (fRecs C).length)
    (hstart64 : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) < 2 ^ 64)
    (hok : ¬u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ scope C.m C.a) :
    RunC C 0x1572 (W47 C i 0 (ofN (scope C.m C.a)) (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
      (M41 C (nd C).length st1) 0x18fe (viewErr C Status.OFFSET_PAST_SCOPE) (Frm C) 4 := by
  have hs := span_ge
  have hsc64 : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have B1 := RunC.f1 (C := C) (ssz_encode_value.E.brF
    (R := W47 C i 0 (ofN (scope C.m C.a)) (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
    (M := M41 C (nd C).length st1) at_3f2 (by omega) (by decide) rfl rfl
    (by rw [tkF_geu hsc64 hstart64]; simp; omega))
  have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x18f8) at_3f6 (by omega)
    (by decide) rfl rfl (by decide) (by decide))))
  have B3 := B2.trans (refuseC (C := C) at_778 at_77a (by omega) (by decide) (by decide)
    (by unfold keep; wkrF) (fun mem H => H.1))
  exact B3

/-- Label 47, followed by the variable field `j`, the span is ordered: on to field `j`. -/
theorem s47Jok (h40 : Is40 C) {st1 : DState} {i j : Nat} (hi : i < (fRecs C).length) (hj : j < (fRecs C).length)
    (hstart64 : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) < 2 ^ 64)
    (hstop64 : u32At C.m (pos C.m C.a + (fR C j hj).sszOffset) < 2 ^ 64)
    (hok : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)) :
    RunC C 0x1572 (W47 C i (ofN (fAddr C j)) (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)))
      (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
      (M41 C (nd C).length st1) 0x14fc (V41 C j) (M41 C (nd C).length st1) 4 := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hjn : j < (nd C).length := by rw [← fRecs_len]; exact hj
  have hga := fAddr_ge g.ent j
  have hfa64 : fAddr C j < 2 ^ 64 := by
    have : fAddr C j < fAddr C (nd C).length := by rw [fAddr_k C j, fAddr_k C (nd C).length]; omega
    omega
  have B1 := RunC.f1 (C := C) (ssz_encode_value.E.brT
    (R := W47 C i (ofN (fAddr C j)) (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)))
      (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
    (M := M41 C (nd C).length st1) (T := 0x157c) at_3f2 (by omega) (by decide) rfl rfl
    (by rw [tkF_geu hstop64 hstart64]; simp; omega) (by decide))
  have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_3fc (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_eq hfa64 (by decide)]; simp; omega))))
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.mv at_400 (by omega) (by decide) (by decide) rfl))
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.jump (T := 0x14fc) at_402 (by omega) (by decide)
    (by decide)))
  refine B4.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V41 keep
  wkrF

/-- Label 47, followed by the variable field `j`, the span is not ordered: refuse. -/
theorem s47Jbad (h40 : Is40 C) {st1 : DState} {i j : Nat} (hi : i < (fRecs C).length) (hj : j < (fRecs C).length)
    (hstart64 : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) < 2 ^ 64)
    (hstop64 : u32At C.m (pos C.m C.a + (fR C j hj).sszOffset) < 2 ^ 64)
    (hok : ¬u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)) :
    RunC C 0x1572 (W47 C i (ofN (fAddr C j)) (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)))
      (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
      (M41 C (nd C).length st1) 0x18fe (viewErr C Status.OFFSET_UNORDERED) (Frm C) 4 := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hjn : j < (nd C).length := by rw [← fRecs_len]; exact hj
  have hga := fAddr_ge g.ent j
  have hfa64 : fAddr C j < 2 ^ 64 := by
    have : fAddr C j < fAddr C (nd C).length := by rw [fAddr_k C j, fAddr_k C (nd C).length]; omega
    omega
  have B1 := RunC.f1 (C := C) (ssz_encode_value.E.brF
    (R := W47 C i (ofN (fAddr C j)) (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)))
      (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)))
    (M := M41 C (nd C).length st1) at_3f2 (by omega) (by decide) rfl rfl
    (by rw [tkF_geu hstop64 hstart64]; simp; omega))
  have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_3f6 (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_eq hfa64 (by decide)]; simp; omega))))
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18fc) at_3fa (by omega) (by decide)
    (by decide)))
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.li at_77c (by omega) (by decide) (by decide)))
  refine B4.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun mem H => H.1)
  unfold viewErr keep
  wkrF

/-- Label 49 at 0x1584: `ld s10, 80(sp)`. -/
theorem e49 {st1 : DState} {i0 : Nat} (hfv : fv C (nd C).length = fAddr C i0) :
    RunC C 0x1584 (V49 C) (M41 C (nd C).length st1) 0x1586 (V41 C i0) (M41 C (nd C).length st1) 1 := by
  have hs := span_ge
  have E1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V49 C) (M := M41 C (nd C).length st1)
    (val := ofN (fAddr C i0)) at_404 (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 80) (by decide) (by decide)) (g.slotR (k := 80) (by decide))
    (fun mem H => (g.locR H.2.2 (j := 80) (v := ofN (fv C (nd C).length)) (by simp [loc41])).trans
      (congrArg (BitVec.ofNat 64) hfv))) (g.qRd (j := 80) (by decide))
  refine E1.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V41 keep
  wkrF

/-- Label 49, a child refuses: the status test (0x1630). -/
theorem fErr49 {s10 : Addr} {j : Nat} {P : Memory → Prop} {x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunC C 0x1630 (callView (WJ C s10 j) (codeOf (.error x))) (AfterMW C (.error x) P)
      0x18fe (viewErr C x) (Frm C) 1 := by
  have hs := span_ge
  have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT
    (R := Function.update (callView (WJ C s10 j) (codeOf (.error x))) 0 (some 0)) (vx := ofN x)
    (M := AfterMW C (.error x) P)
    (T := 0x18fe) at_4b0 (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hx64 (by decide)]; simp [hx0]) (by decide)))
  refine B1.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun mem H => H.1.1)
  unfold viewErr keep
  wkrF

/-- Label 49, the last child accepts: accept (0x1630 → 0x18a2). -/
theorem f49Nok {s10 : Addr} {j : Nat} {st2 : DState} :
    RunC C 0x1630 (callView (WJ C s10 j) (codeOf (.ok st2)))
      (AfterMW C (.ok st2) (LocW C ((64, 0) :: loc41 C (nd C).length))) 0x18a2 (viewOk C)
      (fun mem => Frm C mem ∧ Cur C st2 mem) 4 := by
  have hs := span_ge
  have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF
    (R := Function.update (callView (WJ C s10 j) (codeOf (.ok st2))) 0 (some 0)) (vx := 0)
    (M := AfterMW C (.ok st2) (LocW C ((64, 0) :: loc41 C (nd C).length)))
    at_4b0 (by omega) (by decide) rfl rfl (by decide)))
  have B2 := RunC.snoc B1 (RunC.f2 (ssz_encode_value.E.ld (val := 0) at_4b4 (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 64) (by decide) (by decide)) (g.slotR (k := 64) (by decide))
    (fun mem H => g.locR H.1.2.2 (j := 64) (v := 0) (by simp))) (g.qRd (j := 64) (by decide)))
  have B3 := RunC.snoc B2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_4b6 (by omega) (by decide) rfl rfl
    (by decide))))
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18a2) at_4ba (by omega) (by decide)
    (by decide)))
  refine B4.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun mem H => ⟨H.1.1, H.1.2.1 st2 rfl⟩)
  unfold viewOk keep
  wkrF

/-- Label 49, a child accepts, the variable field `j` follows: on to its body (0x1630 → 0x1586). -/
theorem f49Jok {s10 : Addr} {j i : Nat} {st2 : DState} (hj : j < (fRecs C).length)
    (hSI2 : WalkStoresIn C.m C.a st2) (hfa64 : fAddr C j < 2 ^ 64) (hga : C.a.desc + 48 + 32 * j ≤ fAddr C j) :
    RunC C 0x1630 (callView (WJ C s10 i) (codeOf (.ok st2)))
      (AfterMW C (.ok st2) (LocW C ((64, ofN (fAddr C j)) :: loc41 C (nd C).length))) 0x1586 (V41 C j)
      (M41 C (nd C).length st2) 3 := by
  have hs := span_ge
  have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF
    (R := Function.update (callView (WJ C s10 i) (codeOf (.ok st2))) 0 (some 0)) (vx := 0)
    (M := AfterMW C (.ok st2) (LocW C ((64, ofN (fAddr C j)) :: loc41 C (nd C).length)))
    at_4b0 (by omega) (by decide) rfl rfl (by decide)))
  have B2 := RunC.snoc B1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fAddr C j)) at_4b4 (by omega) (by decide)
    (by decide) rfl (g.slotAl (k := 64) (by decide) (by decide)) (g.slotR (k := 64) (by decide))
    (fun mem H => g.locR H.1.2.2 (j := 64) (v := ofN (fAddr C j)) (by simp))) (g.qRd (j := 64) (by decide)))
  have B3 := RunC.snoc B2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1586) at_4b6 (by omega) (by decide)
    rfl rfl (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hfa64 (by decide)]; simp; omega) (by decide))))
  refine B3.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
  · unfold V41 keep
    wkrF
  · intro mem H
    exact ⟨H.1.1, ⟨H.1.2.1 st2 rfl, sIn_of_walkF hSI2⟩, fun jv hj => H.1.2.2 jv (List.mem_cons_of_mem _ hj)⟩

end

extract_runc s47Nok as s47Nok_acc
extract_runc s47Nbad as s47Nbad_acc
extract_runc s47Jok as s47Jok_acc
extract_runc s47Jbad as s47Jbad_acc
extract_runc e49 as e49_acc
extract_runc Good.pre49 as pre49_acc
extract_runc fErr49 as fErr49_acc
extract_runc f49Nok as f49Nok_acc
extract_runc f49Jok as f49Jok_acc

#print s47Nok_acc_A
#print pre49_acc_A

end Ssz.RISCV64.ssz_decode_value
