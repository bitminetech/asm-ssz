import SszProofs.RISCV64.ssz_decode_value.PubGF4

/-! Group F for two calls, part 5: the blocks of `NEXT_END` (0x14fc and 0x1586) and of label 47
with explicit access lists. The loop of `NEXT_END` over fixed fields is cut into one turn
(`neIter`), the part before it (`Good.nePre`) and the two exits (`neTailNone`, `neTailNext`); the
loop itself is done by induction for two calls in the next part. -/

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

/-- One turn of the loop of `NEXT_END` over a fixed field `l`. -/
theorem neIter {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (h40 : Is40 C)
    {R : Regs} {M : Memory → Prop} (hM : NM C M) {l : Nat} (hlk : l < (fRecs C).length)
    (hfv : fieldVariable (fRecs C)[l] = false) :
    RunC C (N + 6) (nlv R (ofN (fAddr C l)) (ofN (fAddr C (nd C).length))) M
      (N + 6) (nlv R (ofN (fAddr C (l + 1))) (ofN (fAddr C (nd C).length))) M 6 := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hln : l < (nd C).length := by rw [← fRecs_len]; exact hlk
  have hfa : fAddr C l < fAddr C (nd C).length := by
    rw [fAddr_k C l, fAddr_k C (nd C).length]; omega
  obtain ⟨-, -, -, wfl⟩ := fRecs_words g hlk
  obtain ⟨roF, alF, vF⟩ := g.fieldW hkd hln (c := 24) (by decide) (by decide)
  have hfl : (fR C l hlk).flags % 2 = 0 := by
    unfold fieldVariable at hfv; simp at hfv; omega
  have vFl : ofN (u64At C.m (fAddr C l + 24)) &&& 0x1 = ofN 0 := by
    rw [andi1F _ (u64F _ _), ← wfl, hfl]
  have I1 := RunC.f1 (C := C) (ssz_encode_value.E.brF
    (R := nlv R (ofN (fAddr C l)) (ofN (fAddr C (nd C).length))) (M := M) L.i6 (by omega) (by omega) rfl rfl
    (by rw [tkF_geu (by omega) (by omega)]; simp [hfa]))
  have I2 := RunC.snoc I1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (u64At C.m (fAddr C l + 24))) L.i10
    (by omega) (by omega) (by decide) rfl alF (g.roR roF) (fun mem H => (g.roKeep64 (hM mem H).1 roF).trans vF))
    (g.roQ roF))
  have I3 := RunC.snoc I2 (RunC.f1 (ssz_encode_value.E.andi L.i14 (by omega) (by omega) (by decide) rfl vFl))
  have I4 := RunC.snoc I3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF L.i18 (by omega) (by omega) rfl rfl
    (by decide))))
  have I5 := RunC.snoc I4 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (fAddr C (l + 1))) L.i22 (by omega)
    (by omega) (by decide) rfl (by rw [fAddr_succ, BitVec.ofNat_add]; rfl)))
  have I6 := RunC.snoc I5 (RunC.f1 (ssz_encode_value.E.jump (T := N + 6) L.i26 (by omega) (by omega)
    (ofsF (N := N) (a := 26) (c := 6) (w := 0xffffffffffffffec) (imm := 0xffffffffffffffec) rfl (by omega))))
  exact I6.mono (fun _ _ h => h) (fun _ h => h)
    (nlv_le (R := R) (a := ofN (fAddr C (l + 1))) (t2 := ofN (fAddr C (nd C).length)) rfl rfl (fun x hx => by
      rw [upd_out (Or.inr (Or.inl rfl)) hx, upd_out (Or.inl rfl) hx, upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
        upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx, nlv_out hx]))
    (fun _ h => h)

/-- `NEXT_END`, no variable field after `i`: the exit of the loop (t0 = the end of the records). -/
theorem neTailNone {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (h40 : Is40 C)
    {R : Regs} {M : Memory → Prop} (r23 : R 23 = some (ofN (scope C.m C.a))) :
    RunC C (N + 6) (nlv R (ofN (fAddr C (nd C).length)) (ofN (fAddr C (nd C).length))) M (N + 76)
      (neOut R 0 (ofN (scope C.m C.a))) M 3 := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have X1 := RunC.f1 (C := C) (ssz_encode_value.E.brT
    (R := nlv R (ofN (fAddr C (nd C).length)) (ofN (fAddr C (nd C).length))) (M := M) (T := N + 72) L.i6
    (by omega) (by omega) rfl rfl (by rw [tkF_geu (by omega) (by omega)]; simp) (ofsF (N := N) (a := 6) (c := 72) (w := 0x42) (imm := 0x42) rfl (by omega)))
  have X2 := RunC.snoc X1 (RunC.f1 (ssz_encode_value.E.li L.i72 (by omega) (by omega) (by decide)))
  have X3 := RunC.snoc X2 (RunC.f1 (ssz_encode_value.E.mv L.i74 (by omega) (by omega) (by decide)
    (by rw [upd_out (Or.inr (Or.inl rfl)) (by unfold Tmp; decide), nlv_out (by unfold Tmp; decide)]; exact r23)))
  exact X3.mono (fun _ _ h => h) (fun _ h => h)
    (neOut_le (R := R) (a := 0) (b := ofN (scope C.m C.a)) rfl rfl (fun x hx => by
      rw [upd_out (Or.inr (Or.inr (Or.inl rfl))) hx, upd_out (Or.inr (Or.inl rfl)) hx, nlv_out hx]))
    (fun _ h => h)

/-- `NEXT_END`, the next variable field `j`: the exit of the loop (t0 = its record, t1 = its offset). -/
theorem neTailNext {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (h40 : Is40 C)
    {R : Regs} {M : Memory → Prop} (hM : NM C M) {j : Nat} (hj : j < (fRecs C).length)
    (r2 : R 2 = some (sp1 C)) (hv : fieldVariable (fR C j hj) = true)
    (hq : pos C.m C.a + (fR C j hj).sszOffset + 4 ≤ endAddr C.m C.a) :
    RunC C (N + 6) (nlv R (ofN (fAddr C j)) (ofN (fAddr C (nd C).length))) M (N + 36 + 40)
      (neOut R (ofN (fAddr C j)) (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)))) M 18 := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hjn : j < (nd C).length := by rw [← fRecs_len]; exact hj
  have hfa : fAddr C j < fAddr C (nd C).length := by
    rw [fAddr_k C j, fAddr_k C (nd C).length]; omega
  obtain ⟨-, -, wso, wfl⟩ := fRecs_words g hj
  obtain ⟨roF, alF, vF⟩ := g.fieldW hkd hjn (c := 24) (by decide) (by decide)
  obtain ⟨roS, alS, vS⟩ := g.fieldW hkd hjn (c := 16) (by decide) (by decide)
  have hfl : (fR C j hj).flags % 2 = 1 := by
    unfold fieldVariable at hv; simpa using hv
  have vFl : ofN (u64At C.m (fAddr C j + 24)) &&& 0x1 = ofN 1 := by
    rw [andi1F _ (u64F _ _), ← wfl, hfl]
  have X1 := RunC.f1 (C := C) (ssz_encode_value.E.brF
    (R := nlv R (ofN (fAddr C j)) (ofN (fAddr C (nd C).length))) (M := M) L.i6 (by omega) (by omega) rfl rfl
    (by rw [tkF_geu (by omega) (by omega)]; simp [hfa]))
  have X2 := RunC.snoc X1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (u64At C.m (fAddr C j + 24))) L.i10
    (by omega) (by omega) (by decide) rfl alF (g.roR roF) (fun mem H => (g.roKeep64 (hM mem H).1 roF).trans vF))
    (g.roQ roF))
  have X3 := RunC.snoc X2 (RunC.f1 (ssz_encode_value.E.andi L.i14 (by omega) (by omega) (by decide) rfl vFl))
  have X4 := RunC.snoc X3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := N + 28) L.i18 (by omega) (by omega)
    rfl rfl (by decide) (ofsF (N := N) (a := 18) (c := 28) (w := 0xa) (imm := 0xa) rfl (by omega)))))
  have X5 := RunC.snoc X4 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fR C j hj).sszOffset) L.i28
    (by omega) (by omega) (by decide) rfl alS (g.roR roS)
    (fun mem H => (g.roKeep64 (hM mem H).1 roS).trans (by rw [vS, wso]))) (g.roQ roS))
  have X6 := RunC.snoc X5 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (pos C.m C.a)) L.i32
    (by omega) (by omega) (by decide)
    (by
      rw [upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by unfold Tmp; decide),
        upd_out (Or.inl rfl) (by unfold Tmp; decide),
        upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by unfold Tmp; decide),
        upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by unfold Tmp; decide),
        nlv_out (by unfold Tmp; decide)]
      exact r2)
    (g.slotAl (k := 72) (by decide) (by decide)) (g.slotR (k := 72) (by decide))
    (fun mem H => (hM mem H).2.2)) (g.qRd (j := 72) (by decide)))
  have X7 := RunC.snoc X6 (RunC.f1 (ssz_encode_value.E.add
    (val := ofN (pos C.m C.a + (fR C j hj).sszOffset)) L.i34 (by omega) (by omega) (by decide) rfl rfl
    (BitVec.ofNat_add _ _).symm))
  have X8 := X7.trans (PathE.load32 g (q := pos C.m C.a + (fR C j hj).sszOffset) (M := M)
    L.i36 L.i40 L.i44 L.i46 L.i50 L.i54 L.i56 L.i60 L.i64 L.i66 (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) rfl (BitVec.add_zero _) (BitVec.ofNat_add _ _).symm
    (BitVec.ofNat_add _ _).symm (BitVec.ofNat_add _ _).symm (by omega) hq (fun mem H => (hM mem H).1))
  have X9 := RunC.snoc X8 (RunC.f1 (ssz_encode_value.E.jump (T := N + 36 + 40) L.i70 (by omega) (by omega)
    (ofsF (N := N + 36) (a := 34) (c := 40) (w := 6) (imm := 6) rfl (by omega))))
  have hR : ∀ x, ¬Tmp x →
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (nlv R (ofN (fAddr C j)) (ofN (fAddr C (nd C).length)))
        28 (some (ofN (u64At C.m (fAddr C j + 24))))) 28 (some (ofN 1))) 0 (some 0))
        28 (some (ofN (fR C j hj).sszOffset))) 29 (some (ofN (pos C.m C.a))))
        29 (some (ofN (pos C.m C.a + (fR C j hj).sszOffset))))
        16 (some (ofN (byteAt C.m (pos C.m C.a + (fR C j hj).sszOffset + 3)).toNat <<< 24)))
        6 (some (ofN (readLE C.m (pos C.m C.a + (fR C j hj).sszOffset) 4))) x = R x := by
    intro x hx
    rw [upd_out (Or.inr (Or.inr (Or.inl rfl))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
      upd_out (Or.inl rfl) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
      nlv_out hx]
  exact X9.mono (fun _ _ h => h) (fun _ h => h)
    (neOut_le (R := R) (a := ofN (fAddr C j)) (b := ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset))) rfl rfl hR)
    (fun _ h => h)

end

extract_runc Good.nePre as nePre_acc
extract_runc neIter as neIter_acc
extract_runc neTailNone as neTailNone_acc
extract_runc neTailNext as neTailNext_acc
extract_runc pre47 as pre47_acc

#print neIter_acc_A
#print neTailNext_acc_A

end Ssz.RISCV64.ssz_decode_value
