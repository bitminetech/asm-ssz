import SszProofs.RISCV64.ssz_decode_value.PathF12

/-! Group F, label 47 as a loop: one span check (`step47N` for the last variable field,
`step47J` for one with a next variable field `j`), the loop by induction (`loop47`) and
`Rest47` from label 49 (`rest47_of`).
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
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem spF_eq (C : Call) : spF C = varSpans C.m (pos C.m C.a) (scope C.m C.a) (VL C) := by
  unfold spF; rfl

theorem sP_eq (C : Call) (k : Nat) (hkV : k < (VL C).length) (hkS : k < (spF C).length) :
    (spF C)[k]'hkS = ((VL C)[k], u32At C.m (pos C.m C.a + ((VL C)[k]).sszOffset),
      stopOf C.m (pos C.m C.a) (scope C.m C.a) (VL C) k) := by
  have h := vs_get C.m (pos C.m C.a) (scope C.m C.a) (VL C) k hkV
  have e := spF_eq C
  generalize spF C = s at hkS e ⊢
  subst e
  exact h

/-- Span `k` (record `i`) when no variable field follows: its end is the scope. -/
theorem spF_last {C : Call} {i : Nat} (hi : i < (fRecs C).length) {k : Nat} (hP : PosF C i k)
    (hf : ∀ (m : Nat) (hm : m < (fRecs C).length), i < m → fieldVariable (fR C m hm) = false)
    (hkS : k < (spF C).length) :
    (spF C)[k]'hkS = ((fR C i hi), u32At C.m (pos C.m C.a + (fR C i hi).sszOffset), scope C.m C.a) := by
  have hkV := posF_lt hP
  have hgk := posF_get hP hkV hi
  have hlast := posF_last hP hf
  rw [sP_eq C k hkV hkS, hgk, stopOf_last (by omega)]

/-- Span `k` (record `i`) followed by the variable field `j`: its end is `j`'s offset. -/
theorem spF_next {C : Call} {k i j : Nat} (hP : PosF C i k) (hi : i < (fRecs C).length) (hPj : PosF C j (k + 1))
    (hj : j < (fRecs C).length) (hkS : k < (spF C).length) :
    (spF C)[k]'hkS = ((fR C i hi), u32At C.m (pos C.m C.a + (fR C i hi).sszOffset),
      u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)) := by
  have hkV := posF_lt hP
  have hkV1 := posF_lt hPj
  have hgk := posF_get hP hkV hi
  have hgj := posF_get hPj hkV1 hj
  rw [sP_eq C k hkV hkS, hgk, stopOf_lt hkV1, hgj]

theorem spF_len (C : Call) : (spF C).length = (VL C).length := by
  rw [spF_eq]; exact vs_len _ _ _ _

section
variable {C : Call} (g : Good C)
include g

/-- One span check, the last variable field. -/
theorem Good.step47N (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {k i b : Nat} (hP : PosF C i k)
    (hf : ∀ (m : Nat) (hm : m < (fRecs C).length), i < m → fieldVariable (fRecs C)[m] = false)
    (h49 : checkSpans (spF C) = .ok () →
      OutcomeP C 0x1944 (V49 C) (M41 C (nd C).length st1) (decBodies (childOf C) (sl C).p (spF C) st1) b) :
    J47 C st1 k i (U47 C + b) := by
  intro hck
  have hs := span_ge
  have hkV := posF_lt hP
  obtain ⟨hi, hvi, -⟩ := id hP
  have hlast := posF_last hP hf
  have hlen := spF_len C
  have hkS : k < (spF C).length := by rw [hlen]; exact hkV
  have hstop := spF_last hi hP hf hkS
  have hstart64 : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a + (fR C i hi).sszOffset); omega
  have hsc64 : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have NE := neNone g ne870 (R := V41 C i) (by omega) (by decide) h40 (g.nm41 st1) hi rfl rfl rfl hf
  have R0 := NE.trans (pre47 g h40 hpass hi hvi 0 (ofN (scope C.m C.a)))
  by_cases hok : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ scope C.m C.a
  · have hck2 : checkSpans (spF C) = .ok () := by
      rw [hck, chk_ok (spF C) hkS (by rw [hstop]; simp only; omega), List.drop_eq_nil_of_le (by omega)]
      try rfl
    have B1 := RunC.snoc R0 (RunC.f1 (ssz_encode_value.E.brT (T := 0x193c) at_3f2 (by omega) (by decide) rfl rfl
      (by rw [tkF_geu hsc64 hstart64]; simp; omega) (by decide)))
    have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1944) at_3fc (by omega)
      (by decide) rfl rfl (by decide) (by decide))))
    have hv : rest47 C st1 = decBodies (childOf C) (sl C).p (spF C) st1 := by
      unfold rest47; rw [hck2]
    rw [hv]
    refine (OutcomeP.pre (RunP.ofC B2) ((h49 hck2).weak ?_ (fun _ h => h))).le (by unfold U47; omega)
    unfold V49 keep
    wkrF
  · have hv : rest47 C st1 = .error Status.OFFSET_PAST_SCOPE := by
      unfold rest47
      rw [hck, chk_bad (spF C) hkS (by rw [hstop]; simp only; omega), if_pos (by omega)]
    have B1 := RunC.snoc R0 (RunC.f1 (ssz_encode_value.E.brF at_3f2 (by omega) (by decide) rfl rfl
      (by rw [tkF_geu hsc64 hstart64]; simp; omega)))
    have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cb8) at_3f6 (by omega)
      (by decide) rfl rfl (by decide) (by decide))))
    have B3 := B2.trans (refuseC (C := C) at_778 at_77a (by omega) (by decide) (by decide)
      (by unfold keep; wkrF) (fun mem H => H.1))
    exact OutcomeP.ofErr hv (by decide) ((RunP.ofC B3).le (by unfold U47; omega))

/-- One span check, followed by the variable field `j`. -/
theorem Good.step47J (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {k i j b : Nat} (hP : PosF C i k) (hj : j < (fRecs C).length) (hij : i < j)
    (hvj : fieldVariable (fR C j hj) = true)
    (hfj : ∀ (m : Nat) (hm : m < (fRecs C).length), i < m → m < j → fieldVariable (fRecs C)[m] = false)
    (hnext : J47 C st1 (k + 1) j b) : J47 C st1 k i (U47 C + b) := by
  intro hck
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hkV := posF_lt hP
  obtain ⟨hi, hvi, -⟩ := id hP
  have hPj := posF_next hP hj hij hvj hfj
  have hkV1 := posF_lt hPj
  have hlen := spF_len C
  have hkS : k < (spF C).length := by rw [hlen]; exact hkV
  have hstop := spF_next hP hi hPj hj hkS
  have hqj := g.offFit h40 hpass hj hvj
  have hjn : j < (nd C).length := by rw [← fRecs_len]; exact hj
  have hga := fAddr_ge g.ent j
  have hfa64 : fAddr C j < 2 ^ 64 := by
    have : fAddr C j < fAddr C (nd C).length := by rw [fAddr_k C j, fAddr_k C (nd C).length]; omega
    omega
  have hstart64 : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a + (fR C i hi).sszOffset); omega
  have hstop64 : u32At C.m (pos C.m C.a + (fR C j hj).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a + (fR C j hj).sszOffset); omega
  have NE := neNext g ne870 (R := V41 C i) (by omega) (by decide) h40 (g.nm41 st1) hj hij rfl rfl hvj hfj (by omega)
  have R0 := NE.trans (pre47 g h40 hpass hi hvi (ofN (fAddr C j))
    (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset))))
  by_cases hok : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)
  · have hck' : checkSpans (spF C) = checkSpans ((spF C).drop (k + 1)) := by
      rw [hck, chk_ok (spF C) hkS (by rw [hstop]; simp only; omega)]
    have B1 := RunC.snoc R0 (RunC.f1 (ssz_encode_value.E.brT (T := 0x193c) at_3f2 (by omega) (by decide) rfl rfl
      (by rw [tkF_geu hstop64 hstart64]; simp; omega) (by decide)))
    have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_3fc (by omega) (by decide) rfl rfl
      (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_eq hfa64 (by decide)]; simp; omega))))
    have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.mv at_400 (by omega) (by decide) (by decide) rfl))
    have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18bc) at_402 (by omega) (by decide)
      (by decide)))
    refine (OutcomeP.pre (RunP.ofC B4) ((hnext hck').weak ?_ (fun _ h => h))).le (by unfold U47; omega)
    unfold V41 keep
    wkrF
  · have hv : rest47 C st1 = .error Status.OFFSET_UNORDERED := by
      unfold rest47
      rw [hck, chk_bad (spF C) hkS (by rw [hstop]; simp only; omega), if_neg (by omega)]
    have B1 := RunC.snoc R0 (RunC.f1 (ssz_encode_value.E.brF at_3f2 (by omega) (by decide) rfl rfl
      (by rw [tkF_geu hstop64 hstart64]; simp; omega)))
    have B2 := RunC.snoc B1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_3f6 (by omega) (by decide) rfl rfl
      (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_eq hfa64 (by decide)]; simp; omega))))
    have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1cbc) at_3fa (by omega) (by decide)
      (by decide)))
    have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.li at_77c (by omega) (by decide) (by decide)))
    refine OutcomeP.ofErr hv (by decide) (((RunP.ofC B4).mono (fun _ _ h => h) (fun _ h => h) ?_
      (fun mem H => H.1)).le (by unfold U47; omega))
    unfold viewErr keep
    wkrF

/-- Label 47 by induction on the spans left. -/
theorem loop47 (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {b : Nat} (h49 : checkSpans (spF C) = .ok () →
      OutcomeP C 0x1944 (V49 C) (M41 C (nd C).length st1) (decBodies (childOf C) (sl C).p (spF C) st1) b) :
    ∀ d k i, k + d = (VL C).length → PosF C i k → J47 C st1 k i (d * U47 C + b) := by
  intro d
  induction d with
  | zero =>
    intro k i hk hP
    have := posF_lt hP
    omega
  | succ d ih =>
    intro k i hk hP
    have e : (d + 1) * U47 C + b = U47 C + (d * U47 C + b) := by rw [Nat.succ_mul]; omega
    rw [e]
    obtain ⟨hi, -, -⟩ := id hP
    rcases next_or (fRecs C) i with hf | ⟨j, hj, hij, hvj, hfj⟩
    · exact g.step47N h40 hpass hP hf (fun hc => (h49 hc).le (by omega))
    · exact g.step47J h40 hpass hP hj hij hvj hfj (ih (k + 1) j (by omega) (posF_next hP hj hij hvj hfj))

/-- **`Rest47`** from label 49. -/
theorem rest47_of (h40 : Is40 C) {b : Nat}
    (h49 : ∀ st1, decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1 →
      WalkStoresIn C.m C.a st1 → ∀ (i0 : Nat) (hi : i0 < (fRecs C).length), fieldVariable (fR C i0 hi) = true →
      (∀ (i : Nat) (h : i < (fRecs C).length), i < i0 → fieldVariable (fRecs C)[i] = false) →
      u32At C.m (pos C.m C.a + (fR C i0 hi).sszOffset) = st1.pos - pos C.m C.a → checkSpans (spF C) = .ok () →
      OutcomeP C 0x1944 (V49 C) (M41 C (nd C).length st1) (decBodies (childOf C) (sl C).p (spF C) st1) b) :
    Rest47 C ((nd C).length * U47 C + b) := by
  intro st1 i0 hpass hSI hi hv hb hfo
  have hP := posF_first hi hv hb
  have hlen : (VL C).length ≤ (nd C).length := by rw [← fRecs_len]; exact List.length_filter_le _ _
  have J := loop47 g h40 hpass (h49 st1 hpass hSI i0 hi hv hb hfo) (VL C).length 0 i0 (by omega) hP
  rw [g.verdF_rest h40 hpass hi hv hb hfo]
  exact (J (by rw [List.drop_zero])).le (by have := Nat.mul_le_mul_right (U47 C) hlen; omega)

end

end Ssz.RISCV64.ssz_decode_value
