import SszProofs.RISCV64.ssz_decode_value.PubGF1

/-! Group F for two calls, part 2: the blocks of pass 1 with explicit access lists
(`extract_runc`). Each block is a `RunC` of the single call proof, cut so that its end view and
memory are fixed by the branch: the variable field (`vPre0`/`vPre1` to 0x1466, then `vTr` or
`vOk`), the fixed field (`pre41F`, `fErr`, `fOk`), the head (`head40C`), the exit (`exit41R`). -/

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
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C : Call} (g : Good C)
include g

/-- The variable field `k`, no variable field noted yet: 0x144c → 0x1466. -/
theorem vPre0 (h40 : Is40 C) {k : Nat} (hk : k < (fRecs C).length)
    (hv : fieldVariable (fRecs C)[k] = true) (hfv0 : fv C k = 0) {st : DState} :
    RunC C 0x144c (V41 C k) (M41 C k st) 0x1466 (V41 C k)
      (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem) 8 := by
  have hs := span_ge
  have hkd := h40.kind
  have hkn : k < (nd C).length := by rw [← fRecs_len]; exact hk
  obtain ⟨sEl, sEnd, -, he63⟩ := g.small hkd
  have hfa : fAddr C k < fAddr C (nd C).length := by
    rw [fAddr_k C k, fAddr_k C (nd C).length]; omega
  have hfa1 := fAddr_succ C k
  obtain ⟨-, -, -, wfl⟩ := fRecs_words g hk
  obtain ⟨roF, alF, vF⟩ := g.fieldW hkd hkn (c := 24) (by decide) (by decide)
  have hfl : (fRecs C)[k].flags % 2 = 1 := by
    unfold fieldVariable at hv; simpa using hv
  have vFl : ofN (u64At C.m (fAddr C k + 24)) &&& 0x1 = ofN 1 := by
    rw [andi1F _ (u64F _ _), ← wfl, hfl]
  have hfvlt := fv_lt g.ent hkd (k := k) (by omega)
  have e1 : fv C (k + 1) = fAddr C k := by rw [fv_succ hk, if_pos ⟨hfv0, hv⟩]
  let R0 := V41 C k
  have R1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := R0) (M := M41 C k st) at_2cc (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 88) (by decide) (by decide)) (g.slotR (k := 88) (by decide))
    (fun mem H => g.locR H.2.2 (j := 88) (v := ofN (fAddr C (nd C).length)) (by simp [loc41]))) (g.qRd (j := 88) (by decide))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.brF at_2ce (by omega) (by decide) rfl rfl
    (by rw [tkF_geu (by omega) (by omega)]; simp [hfa])))
  have R3 := RunC.snoc R2 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (u64At C.m (fAddr C k + 24))) at_2d2
    (by omega) (by decide) (by decide) rfl alF (g.roR roF) (fun mem H => (g.roKeep64 H.1 roF).trans vF)) (g.roQ roF))
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.andi at_2d6 (by omega) (by decide) (by decide) rfl vFl))
  have R5 := RunC.snoc R4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_2da (by omega) (by decide) rfl rfl
    (by decide))))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.ld at_2de (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 80) (by decide) (by decide)) (g.slotR (k := 80) (by decide))
    (fun mem H => g.locR H.2.2 (j := 80) (v := ofN (fv C k)) (by simp [loc41]))) (g.qRd (j := 80) (by decide)))
  have S1 := RunC.snoc R6 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_2e0 (by omega) (by decide) rfl rfl
    (by rw [hfv0]; decide))))
  have S2 := RunC.snoc S1 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem)
    at_2e4 (by omega) (by decide) rfl rfl (g.slotAl (k := 80) (by decide) (by decide)) (g.slotW (k := 80) (by decide))
    (fun mem H => by
      refine ⟨Frm.locStore g H.1 (j := 80) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 80) (by decide) _, ?_⟩
      have hl : LocW C [(72, ofN (stA C).pos), (88, ofN (fAddr C (nd C).length))] mem :=
        fun jv hj => H.2.2 jv (List.mem_cons_of_mem _ hj)
      have := LocW.ofStore g hl (by simp) (j := 80) (by decide) (by simp) (ofN (fAddr C k))
      unfold loc41; rw [e1]; exact this))
    (g.qSlot (k := 80) (by decide) .double (by decide) true))
  refine S2.mono (fun _ _ h => h) (fun _ h => h) (fun x v hx => ?_) (fun _ h => h)
  by_cases h26 : x = 26
  · subst h26
    have e : V41 C k 26 = some (ofN (fAddr C k)) := rfl
    rw [e] at hx; cases hx; rfl
  · have h6 : x ≠ 6 := by rintro rfl; cases hx
    have h7 : x ≠ 7 := by rintro rfl; cases hx
    have h0 : x ≠ 0 := by rintro rfl; cases hx
    simp only [Function.update_of_ne h6, Function.update_of_ne h7, Function.update_of_ne h0]
    exact hx

/-- The variable field `k`, a variable field noted already: 0x144c → 0x1466. -/
theorem vPre1 (h40 : Is40 C) {k : Nat} (hk : k < (fRecs C).length)
    (hv : fieldVariable (fRecs C)[k] = true) (hfv0 : fv C k ≠ 0) {st : DState} :
    RunC C 0x144c (V41 C k) (M41 C k st) 0x1466 (V41 C k)
      (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem) 7 := by
  have hs := span_ge
  have hkd := h40.kind
  have hkn : k < (nd C).length := by rw [← fRecs_len]; exact hk
  obtain ⟨sEl, sEnd, -, he63⟩ := g.small hkd
  have hfa : fAddr C k < fAddr C (nd C).length := by
    rw [fAddr_k C k, fAddr_k C (nd C).length]; omega
  obtain ⟨-, -, -, wfl⟩ := fRecs_words g hk
  obtain ⟨roF, alF, vF⟩ := g.fieldW hkd hkn (c := 24) (by decide) (by decide)
  have hfl : (fRecs C)[k].flags % 2 = 1 := by
    unfold fieldVariable at hv; simpa using hv
  have vFl : ofN (u64At C.m (fAddr C k + 24)) &&& 0x1 = ofN 1 := by
    rw [andi1F _ (u64F _ _), ← wfl, hfl]
  have hfvlt := fv_lt g.ent hkd (k := k) (by omega)
  have e1 : fv C (k + 1) = fv C k := by rw [fv_succ hk, if_neg (fun h => hfv0 h.1)]
  let R0 := V41 C k
  have R1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := R0) (M := M41 C k st) at_2cc (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 88) (by decide) (by decide)) (g.slotR (k := 88) (by decide))
    (fun mem H => g.locR H.2.2 (j := 88) (v := ofN (fAddr C (nd C).length)) (by simp [loc41]))) (g.qRd (j := 88) (by decide))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.brF at_2ce (by omega) (by decide) rfl rfl
    (by rw [tkF_geu (by omega) (by omega)]; simp [hfa])))
  have R3 := RunC.snoc R2 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (u64At C.m (fAddr C k + 24))) at_2d2
    (by omega) (by decide) (by decide) rfl alF (g.roR roF) (fun mem H => (g.roKeep64 H.1 roF).trans vF)) (g.roQ roF))
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.andi at_2d6 (by omega) (by decide) (by decide) rfl vFl))
  have R5 := RunC.snoc R4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_2da (by omega) (by decide) rfl rfl
    (by decide))))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.ld at_2de (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 80) (by decide) (by decide)) (g.slotR (k := 80) (by decide))
    (fun mem H => g.locR H.2.2 (j := 80) (v := ofN (fv C k)) (by simp [loc41]))) (g.qRd (j := 80) (by decide)))
  have S1 := RunC.snoc R6 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1466) at_2e0 (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hfvlt (by decide)]; simp [hfv0]) (by decide))))
  have S2 := S1.mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h)
    (fun mem H => ⟨H.1, H.2.1, by unfold loc41; rw [e1]; exact H.2.2⟩ :
      ∀ mem, M41 C k st mem → Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem)
  refine S2.mono (fun _ _ h => h) (fun _ h => h) (fun x v hx => ?_) (fun _ h => h)
  by_cases h26 : x = 26
  · subst h26
    have e : V41 C k 26 = some (ofN (fAddr C k)) := rfl
    rw [e] at hx; cases hx; rfl
  · have h6 : x ≠ 6 := by rintro rfl; cases hx
    have h7 : x ≠ 7 := by rintro rfl; cases hx
    have h0 : x ≠ 0 := by rintro rfl; cases hx
    simp only [Function.update_of_ne h6, Function.update_of_ne h7, Function.update_of_ne h0]
    exact hx

/-- The variable field `k`, the offset bytes lie beyond `ctx.end`: 0x1466 → 0x18fe. -/
theorem vTr (h40 : Is40 C) {k : Nat} {st : DState} (hpe : st.pos ≤ endAddr C.m C.a)
    (hT : endAddr C.m C.a < st.pos + 4) :
    RunC C 0x1466 (V41 C k) (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem)
      0x18fe (viewErr C Status.TRUNCATED) (Frm C) 8 := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, he63⟩ := g.small hkd
  have q0 := g.qCur (k := 0) (by decide) false
  simp only [Bool.false_eq_true, if_false] at q0
  have T1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V41 C k)
    (M := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem) at_2e6 (by omega) (by decide) (by decide) rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
    (fun mem H => by rw [addZ]; exact H.2.1.1.pos)) q0
  have T2 := RunC.snoc T1 (RunC.f1 (ssz_encode_value.E.addi at_2ea (by omega) (by decide) (by decide) rfl
    (BitVec.ofNat_add st.pos 4).symm))
  have T3 := RunC.snoc T2 (RunC.f2 (ssz_encode_value.E.ld at_2ee (by omega) (by decide) (by decide)
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl)
    (g.ctxAl (k := 24) (by decide) (by decide)) (g.roR (g.ctxRO (k := 24) (by decide)))
    (fun mem H => (g.roKeep64 H.1 (g.ctxRO (k := 24) (by decide))).trans g.endEq)) (g.roQ (g.ctxRO (k := 24) (by decide))))
  have T4 := RunC.snoc T3 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18c8) at_2f2 (by omega) (by decide) rfl rfl
    (by rw [tkF_ltu (by omega) (by omega)]; simp [hT]) (by decide)))
  have T5 := T4.trans (refuseC (C := C) at_748 at_74a (by omega) (by decide) (by decide)
    (fun x v hx => by
      have h1 := regsOf_app_left (l2 := [(20, ofN (sl C).p), (23, ofN (scope C.m C.a)), (26, ofN (fAddr C k))]) hx
      have hx26 : x ≠ 26 := by rintro rfl; cases hx
      have hx7 : x ≠ 7 := by rintro rfl; cases hx
      have hx28 : x ≠ 28 := by rintro rfl; cases hx
      have hx29 : x ≠ 29 := by rintro rfl; cases hx
      rw [Function.update_of_ne hx29, Function.update_of_ne hx28, Function.update_of_ne hx7]
      exact h1)
    (fun mem H => H.1))
  exact T5.le (by omega)

/-- The variable field `k`, the offset bytes lie within `ctx.end`: 0x1466 → 0x144c, after `k + 1`
fields. -/
theorem vOk (h40 : Is40 C) {k : Nat} (hk : k < (fRecs C).length) {st : DState}
    (hpe : st.pos ≤ endAddr C.m C.a) (hT : ¬endAddr C.m C.a < st.pos + 4) :
    RunC C 0x1466 (V41 C k) (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem)
      0x144c (V41 C (k + 1)) (M41 C (k + 1) { st with pos := st.pos + 4 }) 8 := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, he63⟩ := g.small hkd
  have hfa1 := fAddr_succ C k
  have q0 := g.qCur (k := 0) (by decide) false
  have q1 := g.qCur (k := 0) (by decide) true
  simp only [Bool.false_eq_true, if_false, if_true] at q0 q1
  have T1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V41 C k)
    (M := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem) at_2e6 (by omega) (by decide) (by decide) rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
    (fun mem H => by rw [addZ]; exact H.2.1.1.pos)) q0
  have T2 := RunC.snoc T1 (RunC.f1 (ssz_encode_value.E.addi at_2ea (by omega) (by decide) (by decide) rfl
    (BitVec.ofNat_add st.pos 4).symm))
  have T3 := RunC.snoc T2 (RunC.f2 (ssz_encode_value.E.ld at_2ee (by omega) (by decide) (by decide)
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl)
    (g.ctxAl (k := 24) (by decide) (by decide)) (g.roR (g.ctxRO (k := 24) (by decide)))
    (fun mem H => (g.roKeep64 H.1 (g.ctxRO (k := 24) (by decide))).trans g.endEq)) (g.roQ (g.ctxRO (k := 24) (by decide))))
  have T4 := RunC.snoc T3 (RunC.f1 (ssz_encode_value.E.brF at_2f2 (by omega) (by decide) rfl rfl
    (by rw [tkF_ltu (by omega) (by omega)]; simp [hT])))
  have T5 := RunC.snoc T4 (RunC.f2 (ssz_encode_value.E.sd
    (M' := M41 C (k + 1) { st with pos := st.pos + 4 })
    at_2f6 (by omega) (by decide)
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl) rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curWr (k := 0) (by decide))
    (fun mem H => by
      rw [addZ]
      exact ⟨Frm.posStore g H.1 _, CurF.posStore g H.2.1 _, LocW.curStore g H.2.2 (by simp [loc41]) _⟩)) q1)
  have T6 := RunC.snoc T5 (RunC.f1 (ssz_encode_value.E.jump (T := 0x14b2) at_2fa (by omega) (by decide) (by decide)))
  have T7 := RunC.snoc T6 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (fAddr C (k + 1))) at_332 (by omega)
    (by decide) (by decide)
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl)
    (by rw [hfa1, BitVec.ofNat_add]; rfl)))
  have T8 := RunC.snoc T7 (RunC.f1 (ssz_encode_value.E.jump (T := 0x144c) at_336 (by omega) (by decide) (by decide)))
  refine T8.mono (fun _ _ h => h) (fun _ h => h) (fun x v hx => ?_) (fun _ h => h)
  by_cases hx26 : x = 26
  · subst hx26
    rw [Function.update_self]
    exact hx
  · rw [Function.update_of_ne hx26]
    have hx7 : x ≠ 7 := by rintro rfl; cases hx
    have hx28 : x ≠ 28 := by rintro rfl; cases hx
    have hx29 : x ≠ 29 := by rintro rfl; cases hx
    rw [Function.update_of_ne hx29, Function.update_of_ne hx28, Function.update_of_ne hx7]
    have hn : x.toNat ≠ 26 := fun h => hx26 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have e : V41 C k x = V41 C (k + 1) x := by
      unfold V41
      rw [show ∀ (a b c : Nat × Addr), keep C ++ [a, b, c] = (keep C ++ [a, b]) ++ [c] from
        fun a b c => by simp]
      rw [show ∀ (a b c : Nat × Addr), keep C ++ [a, b, c] = (keep C ++ [a, b]) ++ [c] from
        fun a b c => by simp]
      exact regsOf_last hn
    rw [e]; exact hx

/-- The loop test at `k = length`: 0x144c → 0x14b8. -/
theorem exit41R {st : DState} :
    RunC C 0x144c (V41 C (nd C).length) (M41 C (nd C).length st) 0x14b8 (V41 C (nd C).length)
      (M41 C (nd C).length st) 2 := by
  have hs := span_ge
  have R1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V41 C (nd C).length) (M := M41 C (nd C).length st)
    at_2cc (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 88) (by decide) (by decide)) (g.slotR (k := 88) (by decide))
    (fun mem H => g.locR H.2.2 (j := 88) (v := ofN (fAddr C (nd C).length)) (by simp [loc41]))) (g.qRd (j := 88) (by decide))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.brT (T := 0x14b8) at_2ce (by omega) (by decide) rfl rfl
    (by simp [Branch.taken, BitVec.ult]) (by decide)))
  refine R2.mono (fun _ _ h => h) (fun _ h => h) (fun x v hx => ?_) (fun _ h => h)
  have h6 : x ≠ 6 := by rintro rfl; cases hx
  rw [Function.update_of_ne h6]; exact hx

/-- The view after a refusing child call of pass 1, at the status test. -/
theorem fErr {s10 : Addr} {j : Nat} {P : Memory → Prop} {x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunC C 0x14ae (callView (WJ C s10 j) (codeOf (.error x))) (AfterMW C (.error x) P)
      0x18fe (viewErr C x) (Frm C) 1 := by
  have hs := span_ge
  have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT
    (R := Function.update (callView (WJ C s10 j) (codeOf (.error x))) 0 (some 0)) (vx := ofN x)
    (M := AfterMW C (.error x) P)
    (T := 0x18fe) at_32e (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hx64 (by decide)]; simp [hx0]) (by decide)))
  refine B1.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun mem H => H.1.1)
  unfold viewErr keep
  wkrF

/-- The view after an accepting child call of pass 1: on to the next field. -/
theorem fOk {k : Nat} {j : Nat} {st2 : DState}
    (hSI2 : WalkStoresIn C.m C.a st2) (hloc : loc41 C (k + 1) = loc41 C k) :
    RunC C 0x14ae (callView (WJ C (ofN (fAddr C k)) j) (codeOf (.ok st2)))
      (AfterMW C (.ok st2) (LocW C (loc41 C k))) 0x144c (V41 C (k + 1)) (M41 C (k + 1) st2) 3 := by
  have hs := span_ge
  have hfa1 := fAddr_succ C k
  have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF
    (R := Function.update (callView (WJ C (ofN (fAddr C k)) j) (codeOf (.ok st2))) 0 (some 0)) (vx := 0)
    (M := AfterMW C (.ok st2) (LocW C (loc41 C k)))
    at_32e (by omega) (by decide) rfl rfl (by decide)))
  have B2 := RunC.snoc B1 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (fAddr C (k + 1))) at_332 (by omega)
    (by decide) (by decide) rfl (by rw [hfa1, BitVec.ofNat_add]; rfl)))
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.jump (T := 0x144c) at_336 (by omega) (by decide) (by decide)))
  refine B3.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
  · unfold V41 keep
    wkrF
  · intro mem H
    obtain ⟨⟨F, cu, P⟩, -⟩ := H
    exact ⟨F, ⟨cu st2 rfl, sIn_of_walkF hSI2⟩, by rw [hloc]; exact P⟩

end

extract_runc head40C as head40C_acc
extract_runc vPre0 as vPre0_acc
extract_runc vPre1 as vPre1_acc
extract_runc vTr as vTr_acc
extract_runc vOk as vOk_acc
extract_runc exit41R as exit41R_acc
extract_runc pre41F as pre41F_acc
extract_runc fErr as fErr_acc
extract_runc fOk as fOk_acc

#print head40C_acc_A
#print vPre0_acc_A
#print vTr_acc_A
#print vOk_acc_A
#print pre41F_acc_A
#check @fOk_acc

end Ssz.RISCV64.ssz_decode_value
