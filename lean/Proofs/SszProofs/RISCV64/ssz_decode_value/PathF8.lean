import SszProofs.RISCV64.ssz_decode_value.PathF7
import SszProofs.RISCV64.ssz_decode_value.PathF10
import SszProofs.RISCV64.ssz_decode_value.PathE1

/-! Group F, labels 44 and 46 (0x1878 → 0x1c62 / `SCOPE` / `FIRST_OFFSET` / 0x18bc).

- `Rest47 C b`: from 0x18bc with s10 = the first variable field's record, the verdict of
  label 40 within `b` (labels 47 and 49, proved in PathF12 and PathF13).
- `sum_split`, `addC`, `filter_nil`, `filter_first`: sums of field widths, an `add` in either
  order, the variable fields of a container.
- `V44`, `stA_gen`, `Good.j44pre` (0x1878 → 0x1884), `Good.j44none` (label 44), `Good.j46` (label 46),
  `j44_of`: `Rest47 C b → J44 C (b + 30)`.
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
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err fields_eq)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Labels 47 and 49 from 0x18bc, the first variable field `i0` in s10, after an accepted
pass 1 `st1` whose first offset is the bytes read. -/
def Rest47 (C : Call) (b : Nat) : Prop :=
  ∀ (st1 : DState) (i0 : Nat),
    decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1 →
    WalkStoresIn C.m C.a st1 → ∀ (hi : i0 < (fRecs C).length), fieldVariable (fRecs C)[i0] = true →
    (∀ (i : Nat) (h : i < (fRecs C).length), i < i0 → fieldVariable (fRecs C)[i] = false) →
    u32At C.m (pos C.m C.a + (fRecs C)[i0].sszOffset) = st1.pos - pos C.m C.a →
    OutcomeP C 0x18bc (V41 C i0) (M41 C (nd C).length st1) (verdF C) b

theorem sum_split (fs : List TypeField) {i : Nat} (hi : i < fs.length) (w : TypeField → Nat) :
    (fs.map w).sum = ((fs.take i).map w).sum + w fs[i] + ((fs.drop (i + 1)).map w).sum := by
  conv => lhs; rw [← List.take_append_drop i fs, List.drop_eq_getElem_cons hi]
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

theorem addC (a b : Nat) : ofN a + ofN b = ofN (b + a) := by
  rw [← BitVec.ofNat_add, Nat.add_comm]

theorem filter_nil {fs : List TypeField} (h : ∀ i (hi : i < fs.length), fieldVariable fs[i] = false) :
    fs.filter fieldVariable = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simp [h i hi]

theorem filter_first {fs : List TypeField} {i0 : Nat} (hi : i0 < fs.length) (hv : fieldVariable fs[i0] = true)
    (hb : ∀ (i : Nat) (h : i < fs.length), i < i0 → fieldVariable fs[i] = false) :
    fs.filter fieldVariable = fs[i0] :: (fs.drop (i0 + 1)).filter fieldVariable := by
  conv => lhs; rw [← List.take_append_drop i0 fs, List.drop_eq_getElem_cons hi]
  rw [List.filter_append, List.filter_cons_of_pos hv]
  have : (fs.take i0).filter fieldVariable = [] := by
    apply filter_nil
    intro i h
    simp only [List.length_take] at h
    rw [List.getElem_take]; exact hb i (by omega) (by omega)
  rw [this, List.nil_append]

/-- The view at 0x1884 after pass 1: t2 = the encoding start, t3 = the bytes read, t4 = the
word at sp + 80. -/
def V44 (C : Call) (st1 : DState) : Regs := MerkleRec.regsOf (keep C ++
  [(20, ofN (sl C).p), (23, ofN (scope C.m C.a)), (7, ofN (pos C.m C.a)),
    (28, ofN (st1.pos - pos C.m C.a)), (29, ofN (fv C (nd C).length))])

/-- A fact about `(stA C).pos` from one about `pos C.m C.a` (no `rw` on `x.pos` subterms). -/
theorem stA_gen (C : Call) (P : Nat → Prop) (h : P (pos C.m C.a)) : P (stA C).pos := by
  rw [stA_pos]; exact h

section
variable {C : Call} (g : Good C)
include g

/-- 0x1878 → 0x1884: the bytes read and the word at sp + 80. -/
theorem Good.j44pre {st1 : DState} (hle : pos C.m C.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64) :
    RunC C 0x1878 (V41 C (nd C).length) (M41 C (nd C).length st1) 0x1884 (V44 C st1)
      (M41 C (nd C).length st1) 4 := by
  have hs := span_ge
  have q0 := g.qCur (k := 0) (by decide) false
  simp only [Bool.false_eq_true, if_false] at q0
  have R1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V41 C (nd C).length) (M := M41 C (nd C).length st1)
    (val := ofN st1.pos) at_338 (by omega) (by decide) (by decide) rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
    (fun mem H => by rw [addZ]; exact H.2.1.1.pos)) q0
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (pos C.m C.a)) at_33c (by omega)
    (by decide) (by decide) rfl (g.slotAl (k := 72) (by decide) (by decide)) (g.slotR (k := 72) (by decide))
    (fun mem H => (g.locR H.2.2 (j := 72) (v := ofN (stA C).pos) (by simp [loc41])).trans
      (congrArg (BitVec.ofNat 64) (stA_pos C)))) (g.qRd (j := 72) (by decide)))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.sub (val := ofN (st1.pos - pos C.m C.a)) at_33e
    (by omega) (by decide) (by decide) rfl rfl (sub_ofN hle hp64)))
  have R4 := RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fv C (nd C).length)) at_342 (by omega)
    (by decide) (by decide) rfl (g.slotAl (k := 80) (by decide) (by decide)) (g.slotR (k := 80) (by decide))
    (fun mem H => g.locR H.2.2 (j := 80) (v := ofN (fv C (nd C).length)) (by simp [loc41])))
    (g.qRd (j := 80) (by decide)))
  refine R4.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V44 keep
  wkrF

/-- Label 44, no variable field: the scope must be the bytes read. -/
theorem Good.j44none (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    (hle : pos C.m C.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64)
    (hall : ∀ (i : Nat) (h : i < (fRecs C).length), fieldVariable (fRecs C)[i] = false)
    (h0 : fv C (nd C).length = 0) :
    OutcomeP C 0x1884 (V44 C st1) (M41 C (nd C).length st1) (verdF C) 5 := by
  have hs := span_ge
  have hfil := filter_nil hall
  have hsc64 : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have hrd64 : st1.pos - pos C.m C.a < 2 ^ 64 := by omega
  have hv : verdF C = if scope C.m C.a ≠ st1.pos - (stA C).pos then .error Status.SCOPE else .ok st1 := by
    unfold verdF; rw [fields_eq, hpass]; dsimp only
    rw [show fieldRecs (D C.m C.a) (nd C) = fRecs C from rfl, hfil]
  have R5 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF (R := Function.update (V44 C st1) 0 (some 0))
    (M := M41 C (nd C).length st1) at_344 (by omega) (by decide) rfl rfl (by rw [h0]; decide)))
  by_cases hsc : scope C.m C.a = st1.pos - pos C.m C.a
  · have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.brF at_348 (by omega) (by decide) rfl rfl
      (by rw [tkF_ne hsc64 hrd64]; simp [hsc])))
    have R7 := RunC.snoc R6 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_34c (by omega) (by decide)
      (by decide)))
    have hv' : verdF C = .ok st1 := by
      rw [hv]; exact if_neg (stA_gen C (fun x => ¬(scope C.m C.a ≠ st1.pos - x)) (fun h => h hsc))
    refine OutcomeP.ofOk hv' (((RunP.ofC R7).mono (fun _ _ h => h) (fun _ h => h) ?_
      (fun mem H => ⟨H.1, H.2.1.1⟩)).le (by omega))
    unfold viewOk keep
    wkrF
  · have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c84) at_348 (by omega) (by decide) rfl rfl
      (by rw [tkF_ne hsc64 hrd64]; simp [hsc]) (by decide)))
    have R7 := R6.trans (refuseC (C := C) at_744 at_746 (by omega) (by decide) (by decide)
      (by unfold keep; wkrF) (fun mem H => H.1))
    have hv' : verdF C = .error Status.SCOPE := by
      rw [hv]; exact if_pos (stA_gen C (fun x => scope C.m C.a ≠ st1.pos - x) hsc)
    exact OutcomeP.ofErr hv' (by decide) ((RunP.ofC R7).le (by omega))

/-- Label 46, the first variable field `i0`: its offset must be the bytes read; then 0x18bc. -/
theorem Good.j46 (h40 : Is40 C) {b : Nat} (hR : Rest47 C b) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    (hSI : WalkStoresIn C.m C.a st1) (hle : pos C.m C.a ≤ st1.pos) (hp64 : st1.pos < 2 ^ 64)
    {i0 : Nat} (hi0 : i0 < (fRecs C).length) (hv0 : fieldVariable (fR C i0 hi0) = true)
    (hb0 : ∀ (i : Nat) (h : i < (fRecs C).length), i < i0 → fieldVariable (fR C i h) = false)
    (hfv : fv C (nd C).length = fAddr C i0)
    (hq : pos C.m C.a + (fR C i0 hi0).sszOffset + 4 ≤ endAddr C.m C.a) :
    OutcomeP C 0x1884 (V44 C st1) (M41 C (nd C).length st1) (verdF C) (b + 20) := by
  have hs := span_ge
  have hkd := h40.kind
  have hi0n : i0 < (nd C).length := by rw [← fRecs_len]; exact hi0
  obtain ⟨-, -, wso, -⟩ := fRecs_words g hi0
  obtain ⟨roS, alS, vS⟩ := g.fieldW hkd hi0n (c := 16) (by decide) (by decide)
  have hga := fAddr_ge g.ent i0
  have hfa64 : fAddr C i0 < 2 ^ 64 := by
    have := fAddr_fit g.ent hkd (k := i0 + 1) (by omega); rw [fAddr_succ] at this; omega
  have hrd64 : st1.pos - pos C.m C.a < 2 ^ 64 := by omega
  have hfil := filter_first hi0 hv0 hb0
  have R5 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT (R := Function.update (V44 C st1) 0 (some 0))
    (M := M41 C (nd C).length st1) (T := 0x188e) at_344 (by omega) (by decide) rfl rfl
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
  by_cases hfo : u32At C.m (pos C.m C.a + (fR C i0 hi0).sszOffset) = st1.pos - pos C.m C.a
  · have R18 := RunC.snoc R17 (RunC.f1 (ssz_encode_value.E.brF at_376 (by omega) (by decide) rfl rfl
      (by unfold u32At at hfo hu64; rw [tkF_ne hu64 hrd64]; simp [hfo])))
    have R19 := RunC.snoc R18 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (fAddr C i0)) at_37a (by omega)
      (by decide) (by decide) (by rw [← hfv]; rfl)))
    have O := hR st1 i0 hpass hSI hi0 hv0 hb0 hfo
    refine (OutcomeP.pre (RunP.ofC R19) (O.weak ?_ (fun _ h => h))).le (by omega)
    unfold V41 keep
    wkrF
  · have R18 := RunC.snoc R17 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cac) at_376 (by omega) (by decide) rfl rfl
      (by unfold u32At at hfo hu64; rw [tkF_ne hu64 hrd64]; simp [hfo]) (by decide)))
    have R19 := R18.trans (refuseC (C := C) at_76c at_76e (by omega) (by decide) (by decide)
      (by unfold keep; wkrF) (fun mem H => H.1))
    have hv : verdF C = .error Status.FIRST_OFFSET := by
      unfold verdF; rw [fields_eq, hpass]; dsimp only
      rw [show fieldRecs (D C.m C.a) (nd C) = fRecs C from rfl, hfil]; dsimp only
      exact if_pos (stA_gen C (fun x => u32At C.m (x + (fR C i0 hi0).sszOffset) ≠ st1.pos - x) hfo)
    exact OutcomeP.ofErr hv (by decide) ((RunP.ofC R19).le (by omega))

/-- Labels 44 and 46 from 0x1878. -/
theorem j44_of (hPP : PassPos) (h40 : Is40 C) {b : Nat} (hR : Rest47 C b) : J44 C (b + 30) := by
  intro st1 hpass hSI
  have hkd := h40.kind
  obtain ⟨-, -, -, he63⟩ := g.small hkd
  obtain ⟨hpos, hpe⟩ := hPP C g h40 (fRecs C).length (le_refl _) st1
    (by rw [List.take_of_length_le (le_refl _)]; exact hpass)
  rw [List.take_of_length_le (le_refl _)] at hpos
  have hsp := stA_pos C
  have hle : pos C.m C.a ≤ st1.pos := by omega
  have hp64 : st1.pos < 2 ^ 64 := by omega
  have P := g.j44pre hle hp64
  rcases fv_spec g.ent (fRecs C).length (le_refl _) with ⟨h0, hall⟩ | ⟨i0, hi0, hv0, hb0, hfv⟩
  · have h0' : fv C (nd C).length = 0 := by rw [← fRecs_len]; exact h0
    exact (OutcomeP.pre (RunP.ofC P) (g.j44none h40 hpass hle hp64 hall h0')).le (by omega)
  · have hfv' : fv C (nd C).length = fAddr C i0 := by rw [← fRecs_len]; exact hfv
    have hq : pos C.m C.a + (fR C i0 hi0).sszOffset + 4 ≤ endAddr C.m C.a := by
      obtain ⟨-, hvz, hoff⟩ := fFacts g.ent hkd hi0
      have hv1 := hv0
      rw [hvz] at hv1
      have hfw : fw (D C.m C.a) (fR C i0 hi0) = 4 := by
        unfold fw Ssz.Proofs.Reference.EncodeComposes.headOf; rw [if_pos (by simpa using hv1)]
      have hs := sum_split (fRecs C) hi0 (fw (D C.m C.a))
      rw [hfw] at hs
      have hoff2 : (fR C i0 hi0).sszOffset = (((fRecs C).take i0).map (fw (D C.m C.a))).sum := hoff
      have hle2 := hpe
      omega
    exact (OutcomeP.pre (RunP.ofC P) (g.j46 h40 hR hpass hSI hle hp64 hi0 hv0 (fun i _ h2 => hb0 i h2) hfv'
      hq)).le (by omega)

end

end Ssz.RISCV64.ssz_decode_value
