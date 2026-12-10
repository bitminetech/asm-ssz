import SszProofs.RISCV64.ssz_decode_value.PathF4

/-! Group F, pass 1, a variable field `k` (0x180c → 0x180c, or `TRUNCATED` at 0x1c88):
4 offset bytes within `ctx.end`, `cursor.pos` past them, the first variable field's record
noted at `sp + 80`.

- `fv_var`: the word at `sp + 80` after a variable field.
- `iter41V`: the loop state after `k + 1` fields gives the one after `k`, 16 more instructions.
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
open Ssz.RISCV64.MerkleRec (addZ)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {C : Call} (g : Good C)
include g

theorem Good.endEq : C.e.cpu.mem.read64 (ofN C.a.ctx + ofN 24) = ofN (endAddr C.m C.a) := by
  rw [← BitVec.ofNat_add, g.word]; rfl

theorem Good.locR {mem : Memory} {l : List (Nat × Addr)} (h : LocW C l mem) {j : Nat} {v : Addr} (hj : (j, v) ∈ l) :
    mem.read64 (sp1 C + ofN j) = v := h (j, v) hj

theorem Good.qRd {j : Nat} (hj : j + 8 ≤ 192) : Q C (.read (sp1 C + ofN j) .double) := by
  have := g.qSlot hj .double (by decide) false
  simpa using this

omit g in
theorem regsOf_last {l : List (Nat × Addr)} {a : Nat} {w w' : Addr} {x : Reg} (hx : x.toNat ≠ a) :
    MerkleRec.regsOf (l ++ [(a, w)]) x = MerkleRec.regsOf (l ++ [(a, w')]) x := by
  unfold MerkleRec.regsOf
  induction l with
  | nil => simp only [List.nil_append, lookup_cons', if_neg hx]
  | cons p l ih =>
    obtain ⟨b, u⟩ := p
    rw [List.cons_append, List.cons_append, lookup_cons', lookup_cons', ih]

/-- One variable field of pass 1. -/
theorem iter41V (h40 : Is40 C) (hPP : PassPos) {k b : Nat} (hk : k < (fRecs C).length)
    (hv : fieldVariable (fRecs C)[k] = true) (hJ : J41 C (k + 1) b) {st : DState}
    (hpre : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) ((fRecs C).take k) (stA C) = .ok st)
    (hSI : WalkStoresIn C.m C.a st) :
    OutcomeP C 0x180c (V41 C k) (M41 C k st) (verdF C) (16 + b) := by
  have hs := span_ge
  have hkd := h40.kind
  have hkn : k < (nd C).length := by rw [← fRecs_len]; exact hk
  obtain ⟨sEl, sEnd, -, he63⟩ := g.small hkd
  obtain ⟨hpos, hpe⟩ := hPP C g h40 k (by omega) st hpre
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
  -- the walk after this field
  have hsucc := fPass_succ (c := childOf C) (v := (sl C).p) (e := endAddr C.m C.a) hk hpre
  rw [if_pos hv] at hsucc
  -- the shared prefix 0x180c .. 0x181e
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

  -- 0x1826 .. 0x1876, from the view `RA` and the memory after the note
  have tail : ∀ {RA : Regs} {nA : Nat}, RunC C 0x180c (V41 C k) (M41 C k st) 0x1826 RA
      (fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem) nA →
      RA 19 = some (cur C) → RA 9 = some (ofN C.a.ctx) → RA 2 = some (sp1 C) →
      RA 26 = some (ofN (fAddr C k)) → (∀ x v, V41 C k x = some v → x ≠ 26 → RA x = some v) → nA ≤ 8 →
      OutcomeP C 0x180c (V41 C k) (M41 C k st) (verdF C) (16 + b) := by
    intro RA nA RR r19 r9 r2 r26 rK hnA
    have q0 := g.qCur (k := 0) (by decide) false
    have q1 := g.qCur (k := 0) (by decide) true
    simp only [Bool.false_eq_true, if_false, if_true] at q0 q1
    have T1 := RunC.snoc RR (RunC.f2 (ssz_encode_value.E.ld at_2e6 (by omega) (by decide) (by decide) r19
      (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
      (fun mem H => by rw [addZ]; exact H.2.1.1.pos)) q0)
    have T2 := RunC.snoc T1 (RunC.f1 (ssz_encode_value.E.addi at_2ea (by omega) (by decide) (by decide) rfl
      (BitVec.ofNat_add st.pos 4).symm))
    have T3 := RunC.snoc T2 (RunC.f2 (ssz_encode_value.E.ld at_2ee (by omega) (by decide) (by decide)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact r9)
      (g.ctxAl (k := 24) (by decide) (by decide)) (g.roR (g.ctxRO (k := 24) (by decide)))
      (fun mem H => (g.roKeep64 H.1 (g.ctxRO (k := 24) (by decide))).trans g.endEq)) (g.roQ (g.ctxRO (k := 24) (by decide))))
    by_cases hT : endAddr C.m C.a < st.pos + 4
    · -- TRUNCATED
      have T4 := RunC.snoc T3 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c88) at_2f2 (by omega) (by decide) rfl rfl
        (by rw [tkF_ltu (by omega) (by omega)]; simp [hT]) (by decide)))
      have T5 := T4.trans (refuseC (C := C) at_748 at_74a (by omega) (by decide) (by decide)
        (fun x v hx => by
          have h1 := regsOf_app_left (l2 := [(20, ofN (sl C).p), (23, ofN (scope C.m C.a)), (26, ofN (fAddr C k))]) hx
          have hx26 : x ≠ 26 := by rintro rfl; cases hx
          have hx7 : x ≠ 7 := by rintro rfl; cases hx
          have hx28 : x ≠ 28 := by rintro rfl; cases hx
          have hx29 : x ≠ 29 := by rintro rfl; cases hx
          rw [Function.update_of_ne hx29, Function.update_of_ne hx28, Function.update_of_ne hx7]
          exact rK x v h1 hx26)
        (fun mem H => H.1))
      have hv' : verdF C = .error Status.TRUNCATED := by
        unfold verdF
        rw [fields_err (childOf C) (nd C) (sl C).p (stA C) Status.TRUNCATED
          (fPass_err (k := k + 1) (by rw [hsucc, if_pos hT]))]
      refine OutcomeP.ofErr hv' (by decide) ((RunP.ofC T5).le (by omega))
    · have T4 := RunC.snoc T3 (RunC.f1 (ssz_encode_value.E.brF at_2f2 (by omega) (by decide) rfl rfl
        (by rw [tkF_ltu (by omega) (by omega)]; simp [hT])))
      have T5 := RunC.snoc T4 (RunC.f2 (ssz_encode_value.E.sd
        (M' := M41 C (k + 1) { st with pos := st.pos + 4 })
        at_2f6 (by omega) (by decide)
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact r19) rfl (g.curAl (k := 0) (by decide) (by decide)) (g.curWr (k := 0) (by decide))
        (fun mem H => by
          rw [addZ]
          exact ⟨Frm.posStore g H.1 _, CurF.posStore g H.2.1 _, LocW.curStore g H.2.2 (by simp [loc41]) _⟩)) q1)
      have T6 := RunC.snoc T5 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1872) at_2fa (by omega) (by decide) (by decide)))
      have T7 := RunC.snoc T6 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (fAddr C (k + 1))) at_332 (by omega)
        (by decide) (by decide)
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact r26)
        (by rw [hfa1, BitVec.ofNat_add]; rfl)))
      have T8 := RunC.snoc T7 (RunC.f1 (ssz_encode_value.E.jump (T := 0x180c) at_336 (by omega) (by decide) (by decide)))
      have hpre' : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) ((fRecs C).take (k + 1)) (stA C) =
          .ok { st with pos := st.pos + 4 } := by rw [hsucc, if_neg hT]
      have O := hJ _ hpre' hSI
      refine (OutcomeP.pre (RunP.ofC T8) (O.weak ?_ (fun _ h => h))).le (by omega)
      intro x v hx
      by_cases hx26 : x = 26
      · subst hx26
        rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne hx26]
        have hx7 : x ≠ 7 := by rintro rfl; cases hx
        have hx28 : x ≠ 28 := by rintro rfl; cases hx
        have hx29 : x ≠ 29 := by rintro rfl; cases hx
        rw [Function.update_of_ne hx29, Function.update_of_ne hx28, Function.update_of_ne hx7]
        refine rK x v ?_ hx26
        have hn : x.toNat ≠ 26 := fun h => hx26 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
        have e : V41 C k x = V41 C (k + 1) x := by
          unfold V41
          rw [show ∀ (a b c : Nat × Addr), keep C ++ [a, b, c] = (keep C ++ [a, b]) ++ [c] from
            fun a b c => by simp]
          rw [show ∀ (a b c : Nat × Addr), keep C ++ [a, b, c] = (keep C ++ [a, b]) ++ [c] from
            fun a b c => by simp]
          exact regsOf_last hn
        rw [e]; exact hx
  by_cases h0 : fv C k = 0
  · have e1 : fv C (k + 1) = fAddr C k := by rw [fv_succ hk, if_pos ⟨h0, hv⟩]
    have S1 := RunC.snoc R6 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_2e0 (by omega) (by decide) rfl rfl
      (by rw [h0]; decide))))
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
    exact tail S2 rfl rfl rfl rfl (fun x v hx h26 => by
      have h6 : x ≠ 6 := by rintro rfl; cases hx
      have h7 : x ≠ 7 := by rintro rfl; cases hx
      have h0 : x ≠ 0 := by rintro rfl; cases hx
      simp only [Function.update_of_ne h6, Function.update_of_ne h7, Function.update_of_ne h0]
      exact hx) (by omega)
  · have e1 : fv C (k + 1) = fv C k := by rw [fv_succ hk, if_neg (fun h => h0 h.1)]
    have S1 := RunC.snoc R6 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1826) at_2e0 (by omega) (by decide) rfl rfl
      (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hfvlt (by decide)]; simp [h0]) (by decide))))
    have S2 := S1.mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h)
      (fun mem H => ⟨H.1, H.2.1, by unfold loc41; rw [e1]; exact H.2.2⟩ :
        ∀ mem, M41 C k st mem → Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C (k + 1)) mem)
    exact tail S2 rfl rfl rfl rfl (fun x v hx h26 => by
      have h6 : x ≠ 6 := by rintro rfl; cases hx
      have h7 : x ≠ 7 := by rintro rfl; cases hx
      have h0 : x ≠ 0 := by rintro rfl; cases hx
      simp only [Function.update_of_ne h6, Function.update_of_ne h7, Function.update_of_ne h0]
      exact hx) (by omega)

end

end Ssz.RISCV64.ssz_decode_value
