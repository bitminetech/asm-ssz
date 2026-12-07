import SszProofs.RISCV64.ssz_decode_value.PathF8
import SszProofs.RISCV64.ssz_decode_value.PathF11

/-! Group F, label 47 (0x14fc → 0x1584, or `OFFSET_PAST_SCOPE` / `OFFSET_UNORDERED`): the span
checks of the variable fields, one `NEXT_END` per field.

- `fields_spans`, `verdF_rest`: once the first offset is checked the verdict of label 40 is
  `rest47` (the span checks, then the bodies).
- `next_or`: after record `i` either every field is fixed or there is a next variable one.
- `chk_all`: accepted span checks have every span end at or after its start.
- `Good.offFit`: a variable field's offset lies in the bytes pass 1 read.
- `V49`, `W47`, `J47 C st1 k i b`, `U47`: the views and the loop state of label 47.
- `pre47` (0x1548 → 0x1572), `step47`, `loop47`, `rest47_of` (`Rest47` from label 49).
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
open Ssz.Proofs.Reference.CallSite.DecodeRel (fields_eq)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The walk side -/

theorem fields_spans {D : Descriptor} {m : Bytes} {c : DecChild} {n : TypeNode} {v scope e : Nat}
    {st0 st1 : DState} (h : decFixedPass D c v e (fieldRecs D n) st0 = .ok st1) {f0 : TypeField}
    {rest : List TypeField} (hfl : (fieldRecs D n).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (st0.pos + f0.sszOffset) = st1.pos - st0.pos) :
    decFields D m c n v scope e st0 =
      match checkSpans (varSpans m st0.pos scope ((fieldRecs D n).filter fieldVariable)) with
      | .error x => .error x
      | .ok () => decBodies c v (varSpans m st0.pos scope ((fieldRecs D n).filter fieldVariable)) st1 := by
  rw [fields_eq, h]
  dsimp only
  rw [hfl]
  dsimp only
  rw [if_neg (fun h' => h' hfirst)]
  rfl

/-- After record `i` every field is fixed, or there is a first variable one `j`. -/
theorem next_or (fs : List TypeField) (i : Nat) :
    (∀ (m : Nat) (hm : m < fs.length), i < m → fieldVariable fs[m] = false) ∨
    ∃ (j : Nat) (hj : j < fs.length), i < j ∧ fieldVariable fs[j] = true ∧
      ∀ (m : Nat) (hm : m < fs.length), i < m → m < j → fieldVariable fs[m] = false := by
  have H : ∀ d, (∀ (m : Nat) (hm : m < fs.length), i < m → m ≤ i + d → fieldVariable fs[m] = false) ∨
      ∃ (j : Nat) (hj : j < fs.length), i < j ∧ fieldVariable fs[j] = true ∧
        ∀ (m : Nat) (hm : m < fs.length), i < m → m < j → fieldVariable fs[m] = false := by
    intro d
    induction d with
    | zero => exact Or.inl fun m _ h1 h2 => absurd h2 (by omega)
    | succ d ih =>
      rcases ih with h | h
      · by_cases hx : ∃ hm : i + d + 1 < fs.length, fieldVariable fs[i + d + 1] = true
        · obtain ⟨hm, hv⟩ := hx
          exact Or.inr ⟨i + d + 1, hm, by omega, hv, fun m hm' h1 h2 => h m hm' h1 (by omega)⟩
        · refine Or.inl fun m hm h1 h2 => ?_
          rcases Nat.lt_or_ge m (i + d + 1) with h3 | h3
          · exact h m hm h1 (by omega)
          · have e : m = i + d + 1 := by omega
            subst e
            cases hfv : fieldVariable fs[i + d + 1]
            · rfl
            · exact absurd ⟨hm, hfv⟩ hx
      · exact Or.inr h
  rcases H fs.length with h | h
  · exact Or.inl fun m hm h1 => h m hm h1 (by omega)
  · exact Or.inr h

/-- Accepted span checks: every span ends at or after its start. -/
theorem chk_all : ∀ (l : List (TypeField × Nat × Nat)), checkSpans l = .ok () →
    ∀ (k : Nat) (hk : k < l.length), ¬l[k].2.2 < l[k].2.1
  | [], _, k, hk => absurd hk (by simp)
  | (f, a, b) :: rest, h, k, hk => by
    simp only [checkSpans] at h
    split at h
    · cases h
    · rename_i hab
      cases k with
      | zero => exact hab
      | succ k => exact chk_all rest h k (by simpa using hk)

/-- The view at 0x1584 (label 49). -/
def V49 (C : Call) : Regs := MerkleRec.regsOf (keep C ++ [(20, ofN (sl C).p), (23, ofN (scope C.m C.a))])

/-- The view at 0x1572: s10 = record `i`, t0 = `a`, t1 = `t1`, t6 = the start of the span. -/
def W47 (C : Call) (i : Nat) (a t1 : Addr) (start : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(20, ofN (sl C).p), (23, ofN (scope C.m C.a)), (26, ofN (fAddr C i)), (5, a), (6, t1), (31, ofN start)])

/-- Label 47 at 0x14fc with s10 = record `i`, the variable field number `k`, the checks of the
first `k` spans passed. -/
def J47 (C : Call) (st1 : DState) (k i b : Nat) : Prop :=
  checkSpans (spF C) = checkSpans ((spF C).drop k) →
    OutcomeP C 0x14fc (V41 C i) (M41 C (nd C).length st1) (rest47 C st1) b

/-- The budget of one span check. -/
def U47 (C : Call) : Nat := 6 * (nd C).length + 60

section
variable {C : Call} (g : Good C)
include g

/-- A variable field's offset lies in the bytes pass 1 read. -/
theorem Good.offFit (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {i : Nat} (hi : i < (fRecs C).length) (hv : fieldVariable (fR C i hi) = true) :
    pos C.m C.a + (fR C i hi).sszOffset + 4 ≤ st1.pos ∧ st1.pos ≤ endAddr C.m C.a := by
  have hkd := h40.kind
  obtain ⟨hpos, hpe⟩ := passPos C g h40 (fRecs C).length (le_refl _) st1
    (by rw [List.take_of_length_le (le_refl _)]; exact hpass)
  rw [List.take_of_length_le (le_refl _)] at hpos
  have hsp := stA_pos C
  obtain ⟨-, hvz, hoff⟩ := fFacts g.ent hkd hi
  have hz : (nodeRec (D C.m C.a) (fR C i hi).node).sszSize = 0 := by rw [hvz] at hv; simpa using hv
  have hfw : fw (D C.m C.a) (fR C i hi) = 4 := by
    unfold fw Ssz.Proofs.Reference.EncodeComposes.headOf; rw [if_pos hz]
  have hs := sum_split (fRecs C) hi (fw (D C.m C.a))
  rw [hfw] at hs
  have hoff2 : (fR C i hi).sszOffset = (((fRecs C).take i).map (fw (D C.m C.a))).sum := hoff
  exact ⟨by omega, hpe⟩

theorem Good.verdF_rest (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {i0 : Nat} (hi : i0 < (fRecs C).length) (hv : fieldVariable (fR C i0 hi) = true)
    (hb : ∀ (i : Nat) (h : i < (fRecs C).length), i < i0 → fieldVariable (fRecs C)[i] = false)
    (hfo : u32At C.m (pos C.m C.a + (fR C i0 hi).sszOffset) = st1.pos - pos C.m C.a) :
    verdF C = rest47 C st1 := by
  have hfil := filter_first hi hv hb
  have hsp := stA_pos C
  have hfo' : u32At C.m ((stA C).pos + (fR C i0 hi).sszOffset) = st1.pos - (stA C).pos := by
    revert hfo
    generalize stA C = A at hsp ⊢
    rw [hsp]; exact id
  have e := fields_spans (m := C.m) (c := childOf C) (v := (sl C).p) (scope := scope C.m C.a)
    (e := endAddr C.m C.a) hpass hfil hfo'
  unfold verdF rest47 spF
  rw [e]
  generalize stA C = A at hsp ⊢
  rw [hsp]
  rfl

/-- The memory facts of `NEXT_END` in the state after pass 1. -/
theorem Good.nm41 (st1 : DState) : NM C (M41 C (nd C).length st1) := fun mem H =>
  ⟨H.1, g.locR H.2.2 (j := 88) (v := ofN (fAddr C (nd C).length)) (by simp [loc41]),
    (g.locR H.2.2 (j := 72) (v := ofN (stA C).pos) (by simp [loc41])).trans
      (congrArg (BitVec.ofNat 64) (stA_pos C))⟩

/-- 0x1548 → 0x1572: the start of span `i` (its offset in the encoding) in t6. -/
theorem pre47 (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {i : Nat} (hi : i < (fRecs C).length) (hv : fieldVariable (fR C i hi) = true) (a t1 : Addr) :
    RunC C 0x1548 (neOut (V41 C i) a t1) (M41 C (nd C).length st1) 0x1572
      (W47 C i a t1 (u32At C.m (pos C.m C.a + (fR C i hi).sszOffset))) (M41 C (nd C).length st1) 13 := by
  have hs := span_ge
  have hkd := h40.kind
  have hin : i < (nd C).length := by rw [← fRecs_len]; exact hi
  obtain ⟨-, -, wso, -⟩ := fRecs_words g hi
  obtain ⟨roS, alS, vS⟩ := g.fieldW hkd hin (c := 16) (by decide) (by decide)
  obtain ⟨hq, hpe⟩ := g.offFit h40 hpass hi hv
  have T1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := neOut (V41 C i) a t1) (M := M41 C (nd C).length st1)
    (val := ofN (fR C i hi).sszOffset) at_3c8 (by omega) (by decide) (by decide) rfl alS (g.roR roS)
    (fun mem H => (g.roKeep64 H.1 roS).trans (by rw [vS, wso]))) (g.roQ roS)
  have T2 := RunC.snoc T1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (pos C.m C.a)) at_3cc (by omega)
    (by decide) (by decide) rfl (g.slotAl (k := 72) (by decide) (by decide)) (g.slotR (k := 72) (by decide))
    (fun mem H => (g.nm41 st1 mem H).2.2)) (g.qRd (j := 72) (by decide)))
  have T3 := RunC.snoc T2 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + (fR C i hi).sszOffset))
    at_3ce (by omega) (by decide) (by decide) rfl rfl (addC _ _)))
  have L := T3.trans (PathE.load32 g (q := pos C.m C.a + (fR C i hi).sszOffset) (M := M41 C (nd C).length st1)
    at_3d0 at_3d4 at_3d8 at_3da at_3de at_3e2 at_3e4 at_3e8 at_3ec at_3ee (by omega) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl (BitVec.add_zero _) (BitVec.ofNat_add _ _).symm
    (BitVec.ofNat_add _ _).symm (BitVec.ofNat_add _ _).symm (by omega) (by omega) (fun mem H => H.1))
  refine L.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold W47 keep
  wkrF

end

end Ssz.RISCV64.ssz_decode_value
