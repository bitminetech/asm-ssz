import SszProofs.RISCV64.ssz_decode_value.PathF6
import SszProofs.RISCV64.ssz_decode_value.PathF13

/-! Group F, label 49 (the bodies of the variable fields), the part before the call:
`NEXT_END` at 0x1586, then 0x15d2 → the `jal` at 0x162c (`sd t0, 64(sp)`, the span's start by
`LOAD32`, `s9 = end − start`, the child slot at `sp`).

- `fv_first`: the word at sp + 80 after pass 1 is the record of the first variable field.
- `kidVar`: the body of span `k` is a child call of the walk (`DecCall.varField`).
- `Good.pre49`: 0x15d2 → 0x162c, 31 instructions, into the call state.
-/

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
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C : Call} (g : Good C)
include g

/-- The word at sp + 80 after pass 1: the record of the first variable field. -/
theorem Good.fv_first {i0 : Nat} (hi : i0 < (fRecs C).length) (hv : fieldVariable (fR C i0 hi) = true)
    (hb : ∀ (i : Nat) (h : i < (fRecs C).length), i < i0 → fieldVariable (fRecs C)[i] = false) :
    fv C (nd C).length = fAddr C i0 := by
  rw [← fRecs_len]
  rcases fv_spec g.ent (fRecs C).length (le_refl _) with ⟨-, hall⟩ | ⟨i, hi', hvi, hbi, hfv⟩
  · have := hall i0 hi
    rw [hv] at this; cases this
  · rw [hfv]
    rcases Nat.lt_trichotomy i i0 with h | h | h
    · have := hb i hi' h
      rw [hvi] at this; cases this
    · rw [h]
    · have := hbi i0 h
      rw [hv] at this; cases this

/-- The body of span `k` is a child call of the walk. -/
theorem Good.kidVar (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C = f0 :: rest)
    (hfirst : u32At C.m (pos C.m C.a + f0.sszOffset) = st1.pos - pos C.m C.a)
    (hchk : checkSpans (spF C) = .ok ()) {k : Nat} (hk : k < (spF C).length) {st : DState}
    (hpre : decBodies (childOf C) (sl C).p ((spF C).take k) st1 = .ok st) :
    KidF C (spF C)[k].1.node ⟨(sl C).p + (spF C)[k].1.memOffset, (sl C).p, formPlace⟩
      ((spF C)[k].2.2 - (spF C)[k].2.1) st := by
  have hsp := stA_pos C
  have e : spF C = varSpans C.m (stA C).pos (scope C.m C.a) (f0 :: rest) := by
    unfold spF; rw [hfl, hsp]
  have hfirst' : u32At C.m ((stA C).pos + f0.sszOffset) = st1.pos - (stA C).pos := by
    revert hfirst
    generalize stA C = A at hsp ⊢
    rw [hsp]; exact id
  have hk' : k < (varSpans C.m (stA C).pos (scope C.m C.a) (f0 :: rest)).length := e ▸ hk
  have hchk' : checkSpans (varSpans C.m (stA C).pos (scope C.m C.a) (f0 :: rest)) = .ok () := e ▸ hchk
  have hpre' : decBodies (childOf C) (sl C).p ((varSpans C.m (stA C).pos (scope C.m C.a) (f0 :: rest)).take k) st1 =
      .ok st := e ▸ hpre
  rw [List.getElem_of_eq e hk]
  exact DecCall.varField (sl C).p (stA C) st1 (fieldsAt40 h40) hpass f0 rest hfl hfirst' hchk' k hk' st hpre'

/-- Label 49, 0x15d2 → the `jal` at 0x162c: the next record noted at sp + 64, the span `stop −
start` in s9, the child slot at `sp`. -/
theorem Good.pre49 (h40 : Is40 C) {st1 st : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {i : Nat} (hi : i < (fRecs C).length) (hv : fieldVariable (fR C i hi) = true)
    {a : Addr} {stop : Nat} (hstop64 : stop < 2 ^ 64)
    (hle : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ stop) :
    RunC C 0x15d2 (neOut (V41 C i) a (ofN stop)) (M41 C (nd C).length st) 0x162c
      (WJ C (ofN (fAddr C i)) (fR C i hi).node)
      (CallM C ⟨(sl C).p + (fR C i hi).memOffset, (sl C).p, formPlace⟩
        (stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)) st
        (LocW C ((64, a) :: loc41 C (nd C).length))) 31 := by
  have hs := span_ge
  have hkd := h40.kind
  have hin : i < (nd C).length := by rw [← fRecs_len]; exact hi
  obtain ⟨sEl, sEnd, -, he63⟩ := g.small hkd
  obtain ⟨wnd, wmo, wso, -⟩ := fRecs_words g hi
  obtain ⟨roS, alS, vS⟩ := g.fieldW hkd hin (c := 16) (by decide) (by decide)
  obtain ⟨roM, alM, vM⟩ := g.fieldW hkd hin (c := 8) (by decide) (by decide)
  obtain ⟨roN, alN, vN⟩ := g.fieldW hkd hin (c := 0) (by decide) (by decide)
  rw [Nat.add_zero] at vN
  obtain ⟨hjn, -, -⟩ := fFacts g.ent hkd hi
  have hNC : (D C.m C.a).nodesCount < 2 ^ 64 := by
    obtain ⟨-, hf, -, -, hnf, -, hff⟩ := g.desc; omega
  have hj64 := Nat.lt_trans hjn hNC
  obtain ⟨hq, hpe⟩ := g.offFit h40 hpass hi hv
  have hl64 : ∀ jv ∈ loc41 C (nd C).length, 64 + 8 ≤ jv.1 ∨ jv.1 + 8 ≤ 64 := by simp [loc41]
  have T1 := RunC.f2 (C := C) (ssz_encode_value.E.sd (R := neOut (V41 C i) a (ofN stop))
    (M := M41 C (nd C).length st)
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C ((64, a) :: loc41 C (nd C).length) mem)
    at_452 (by omega) (by decide) rfl rfl (g.slotAl (k := 64) (by decide) (by decide)) (g.slotW (k := 64) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 64) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 64) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [loc41]) (j := 64) (by decide) hl64 _⟩))
    (g.qSlot (k := 64) (by decide) .double (by decide) true)
  have T2 := RunC.snoc T1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fR C i hi).sszOffset) at_454
    (by omega) (by decide) (by decide) rfl alS (g.roR roS)
    (fun mem H => (g.roKeep64 H.1 roS).trans (by rw [vS, wso]))) (g.roQ roS))
  have T3 := RunC.snoc T2 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (pos C.m C.a)) at_458 (by omega)
    (by decide) (by decide) rfl (g.slotAl (k := 72) (by decide) (by decide)) (g.slotR (k := 72) (by decide))
    (fun mem H => (g.locR H.2.2 (j := 72) (v := ofN (stA C).pos) (by simp [loc41])).trans
      (congrArg (BitVec.ofNat 64) (stA_pos C)))) (g.qRd (j := 72) (by decide)))
  have T4 := RunC.snoc T3 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + (fR C i hi).sszOffset))
    at_45a (by omega) (by decide) (by decide) rfl rfl (addC _ _)))
  have L := T4.trans (PathE.load32 g (q := pos C.m C.a + (fR C i hi).sszOffset)
    (M := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C ((64, a) :: loc41 C (nd C).length) mem)
    at_45c at_460 at_464 at_466 at_46a at_46e at_470 at_474 at_478 at_47a (by omega) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl (BitVec.add_zero _) (BitVec.ofNat_add _ _).symm
    (BitVec.ofNat_add _ _).symm (BitVec.ofNat_add _ _).symm (by omega) (by omega) (fun mem H => H.1))
  have T5 := RunC.snoc (T4.trans L) (RunC.f1 (ssz_encode_value.E.sub
    (val := ofN (stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset))) at_47e
    (by omega) (by decide) (by decide) rfl rfl (sub_ofN hle hstop64)))
  have T6 := RunC.snoc T5 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fR C i hi).memOffset) at_482
    (by omega) (by decide) (by decide) rfl alM (g.roR roM)
    (fun mem H => (g.roKeep64 H.1 roM).trans (by rw [vM, wmo]))) (g.roQ roM))
  have T7 := RunC.snoc T6 (RunC.f1 (ssz_encode_value.E.add (val := ofN ((sl C).p + (fR C i hi).memOffset)) at_486
    (by omega) (by decide) (by decide) rfl rfl (addC _ _)))
  have T8 := RunC.snoc T7 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fR C i hi).node) at_488
    (by omega) (by decide) (by decide) rfl alN (g.roR roN)
    (fun mem H => (g.roKeep64 H.1 roN).trans (by rw [vN, wnd]))) (g.roQ roN))
  have T9 := RunC.snoc T8 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (C.a.desc + (D C.m C.a).nodesOffset)) at_48c
    (by omega) (by decide) (by decide) rfl (g.ctxAl (k := 0) (by decide) (by decide)) (g.roR (g.ctxRO (k := 0) (by decide)))
    (fun mem H => (g.roKeep64 H.1 (g.ctxRO (k := 0) (by decide))).trans (by
      rw [← BitVec.ofNat_add, g.word, Nat.add_zero]; exact congrArg (BitVec.ofNat 64) g.ctxNodesEq)))
    (g.roQ (g.ctxRO (k := 0) (by decide))))
  have T10 := RunC.snoc T9 (RunC.f1 (ssz_encode_value.E.li at_490 (by omega) (by decide) (by decide)))
  have T11 := RunC.snoc T10 (RunC.f1 (ssz_encode_value.E.mul (val := ofN ((fR C i hi).node * 72)) at_494
    (by omega) (by decide) (by decide) rfl rfl (by rw [toNat_ofN_small hj64]; rfl)))
  have T12 := RunC.snoc T11 (RunC.f1 (ssz_encode_value.E.add (val := ofN ((D C.m C.a).nodeAddr (fR C i hi).node))
    at_498 (by omega) (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, nodeAddr_eq]; exact congrArg (BitVec.ofNat 64) (by omega))))
  have hl1 : ∀ jv ∈ (64, a) :: loc41 C (nd C).length, jv.1 + 8 ≤ 192 := by simp [loc41]
  have T13 := RunC.snoc T12 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((0, ofN ((sl C).p + (fR C i hi).memOffset)) :: (64, a) :: loc41 C (nd C).length) mem)
    at_49a (by omega) (by decide) rfl rfl (g.slotAl (k := 0) (by decide) (by decide)) (g.slotW (k := 0) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 0) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 0) (by decide) _,
      LocW.ofStore g H.2.2 hl1 (j := 0) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 0) (by decide) .double (by decide) true))
  have T14 := RunC.snoc T13 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((8, ofN (sl C).p) :: (0, ofN ((sl C).p + (fR C i hi).memOffset)) :: (64, a) ::
        loc41 C (nd C).length) mem)
    at_49c (by omega) (by decide) rfl rfl (g.slotAl (k := 8) (by decide) (by decide)) (g.slotW (k := 8) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 8) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 8) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [loc41]) (j := 8) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 8) (by decide) .double (by decide) true))
  have T15 := RunC.snoc T14 (RunC.f1 (ssz_encode_value.E.li at_49e (by omega) (by decide) (by decide)))
  have T16 := RunC.snoc T15 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((16, 0x0) :: (8, ofN (sl C).p) :: (0, ofN ((sl C).p + (fR C i hi).memOffset)) :: (64, a) ::
        loc41 C (nd C).length) mem)
    at_4a0 (by omega) (by decide) rfl rfl (g.slotAl (k := 16) (by decide) (by decide)) (g.slotW (k := 16) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 16) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 16) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [loc41]) (j := 16) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 16) (by decide) .double (by decide) true))
  have T17 := RunC.snoc T16 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((24, ofN (stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset))) :: (16, 0x0) ::
        (8, ofN (sl C).p) :: (0, ofN ((sl C).p + (fR C i hi).memOffset)) :: (64, a) :: loc41 C (nd C).length) mem)
    at_4a2 (by omega) (by decide) rfl rfl (g.slotAl (k := 24) (by decide) (by decide)) (g.slotW (k := 24) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 24) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 24) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [loc41]) (j := 24) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 24) (by decide) .double (by decide) true))
  have T18 := RunC.snoc T17 (RunC.f1 (ssz_encode_value.E.mv at_4a4 (by omega) (by decide) (by decide) rfl))
  have T19 := RunC.snoc T18 (RunC.f1 (ssz_encode_value.E.mv at_4a6 (by omega) (by decide) (by decide) rfl))
  have T20 := RunC.snoc T19 (RunC.f1 (ssz_encode_value.E.mv at_4a8 (by omega) (by decide) (by decide) rfl))
  have T21 := RunC.snoc T20 (RunC.f1 (ssz_encode_value.E.mv at_4aa (by omega) (by decide) (by decide) rfl))
  refine T21.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
  · unfold WJ keep
    wkrF
  · intro mem H
    exact ⟨H.1, H.2.1.1,
      g.locR H.2.2 (j := 0) (v := ofN ((sl C).p + (fR C i hi).memOffset)) (.tail _ (.tail _ (.tail _ (.head _)))),
      g.locR H.2.2 (j := 8) (v := ofN (sl C).p) (.tail _ (.tail _ (.head _))),
      g.locR H.2.2 (j := 16) (v := 0x0) (.tail _ (.head _)),
      g.locR H.2.2 (j := 24) (v := ofN (stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset))) (.head _),
      fun jv hj => H.2.2 jv (.tail _ (.tail _ (.tail _ (.tail _ hj))))⟩

end

end Ssz.RISCV64.ssz_decode_value
