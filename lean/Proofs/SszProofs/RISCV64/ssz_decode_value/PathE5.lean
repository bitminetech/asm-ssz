import SszProofs.RISCV64.ssz_decode_value.PathE4

/-! Group E, label 62: a `List` of variable-size elements, 0x1a12 → 0x1b50 or a refusal
(55, 210, 202, 212, 213, 214, 205, 202). -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable nestedStep nestedStart)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C : Call} (g : Good C)
include g

theorem list62 (h30 : Is30 C) (hl : (nd C).kind = kindList) (hes : (en C).sszSize = 0) (H55 : E55 C)
    (HT : ETab C) : OutcomeP C 0x1a12 (V50 C) (ME C) (vE C) (kL C - 50) := by
  have sp := span_ge
  have hkL := (Good.kLgeE g)
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have scl := (Good.scopeLtE g) h30
  obtain ⟨hpe, he63, hlt⟩ := (Good.encFitE g)
  have hv : (nd C).kind ≠ kindVector := by rw [hl]; decide
  have kl : (nd C).kind < 2 ^ 64 := MerkleRec.u64_lt _ _
  have S1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (V50 C) 0 (some 0)) (M := ME C)
    (T := 0x1aa0) (vy := ofN 0) at_4d2 (by omega) (by decide) rfl rfl
    (by rw [tk_eq] <;> first | omega | simpa using hes) (by decide)))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 7) at_560 (by omega) (by decide) (by decide)))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1aee) at_562 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide), hl]; decide) (by decide)))
  by_cases h0 : scope C.m C.a = 0
  · have S4 := RunC.snoc S3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1a86) (vy := ofN 0) at_5ae (by omega)
      (by decide) rfl rfl (by rw [tk_eq] <;> first | omega | simpa using h0) (by decide))))
    refine OutcomeP.ofC <| out_ok (vE_55' hes hv h0) ((S4.trans (RunC.mono H55 ?_ (fun _ h => h) (fun _ _ h => h) (fun _ h => h))).le
      (by omega))
    unfold VE keep; wkr
  have hns : ¬((nd C).kind ≠ kindVector ∧ scope C.m C.a = 0) := fun h => h0 h.2
  have VV := vE_var hes hns
  have S4 := RunC.snoc S3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_5ae (by omega)
    (by decide) rfl rfl (by rw [tk_eq] <;> first | omega | simpa using h0))))
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 4) at_5b2 (by omega) (by decide) (by decide)))
  by_cases h210 : scope C.m C.a < 4
  · have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1ca8) at_5b4 (by omega) (by decide) rfl rfl
      (by rw [tk_ltu] <;> first | omega | simpa using h210) (by decide)))
    have ev : vE C = .error Status.SCOPE_TOO_SMALL := by
      rw [VV]; unfold varTable; rw [if_neg hv, if_pos h210] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S6.trans (r210 (by unfold KP keep; wkr) hM)).le (by omega))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brF at_5b4 (by omega) (by decide) rfl rfl
    (by rw [tk_ltu] <;> first | omega | simpa using h210)))
  have S7 := RunC.snoc S6 (ldCur g (k := 0) (val := ofN (pos C.m C.a)) at_5b8 (by omega) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (fun mem h => curPos g h))
  have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (pos C.m C.a + 4)) at_5bc (by omega)
    (by decide) (by decide) rfl (by rw [BitVec.ofNat_add]; rfl)))
  have S9 := RunC.snoc S8 (ldCtx g (k := 24) at_5c0 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ee : u64At C.m (C.a.ctx + 24) = endAddr C.m C.a := ctxEnd_eq C
  by_cases h202 : endAddr C.m C.a < pos C.m C.a + 4
  · have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c88) at_5c4 (by omega) (by decide) rfl rfl
      (by rw [ee, tk_ltu] <;> first | omega | simpa using h202) (by decide)))
    have ev : vE C = .error Status.TRUNCATED := by
      rw [VV]; unfold varTable; rw [if_neg hv, if_neg h210, if_pos h202] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S10.trans (r202 (by unfold KP keep; wkr) hM)).le (by omega))
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.brF at_5c4 (by omega) (by decide) rfl rfl
    (by rw [ee, tk_ltu] <;> first | omega | simpa using h202)))
  have S11 := S10.trans (load32 g (q := pos C.m C.a) at_5c8 at_5cc at_5d0 at_5d2 at_5d6 at_5da at_5dc at_5e0 at_5e4
    at_5e6 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by rw [MerkleRec.addZ]) (by rw [BitVec.ofNat_add] <;> rfl) (by rw [BitVec.ofNat_add] <;> rfl) (by rw [BitVec.ofNat_add] <;> rfl)
    (le_refl _) (by omega) hM)
  generalize ho : readLE C.m (pos C.m C.a) 4 = o at S11
  have ou : u32At C.m (pos C.m C.a) = o := ho
  have ol : o < 2 ^ 32 := by rw [← ou]; exact Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a)
  have T0 : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) =
      if o < 4 then .error Status.OFFSET_BELOW_TABLE
      else if o % 4 ≠ 0 then .error Status.OFFSET_UNALIGNED
      else if scope C.m C.a < o then .error Status.OFFSET_PAST_SCOPE
      else if (nd C).length < o / 4 then .error Status.LIMIT
      else if endAddr C.m C.a < pos C.m C.a + o then .error Status.TRUNCATED
      else .ok (o / 4) := by
    unfold varTable; rw [if_neg hv, if_neg h210, if_neg h202, ou]
  have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 4) at_5ea (by omega) (by decide) (by decide)))
  by_cases h212 : o < 4
  · have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cb0) at_5ec (by omega) (by decide) rfl rfl
      (by rw [tk_ltu] <;> first | omega | simpa using h212) (by decide)))
    have ev : vE C = .error Status.OFFSET_BELOW_TABLE := by rw [VV, T0, if_pos h212] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S13.trans (r212 (by unfold KP keep; wkr) hM)).le (by omega))
  have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.brF at_5ec (by omega) (by decide) rfl rfl
    (by rw [tk_ltu] <;> first | omega | simpa using h212)))
  have S14 := RunC.snoc S13 (RunC.f1 (ssz_encode_value.E.andi (val := ofN (o % 4)) at_5f0 (by omega) (by decide)
    (by decide) rfl (and3 (by omega))))
  by_cases h213 : o % 4 ≠ 0
  · have S15 := RunC.snoc S14 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cb4) (vy := ofN 0) at_5f4 (by omega)
      (by decide) rfl rfl (by rw [tk_ne] <;> first | omega | simpa using h213) (by decide))))
    have ev : vE C = .error Status.OFFSET_UNALIGNED := by rw [VV, T0, if_neg h212, if_pos h213] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S15.trans (r213 (by unfold KP keep; wkr) hM)).le (by omega))
  have S15 := RunC.snoc S14 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_5f4 (by omega)
    (by decide) rfl rfl (by rw [tk_ne] <;> first | omega | simpa using h213))))
  by_cases h214 : scope C.m C.a < o
  · have S16 := RunC.snoc S15 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cb8) at_5f8 (by omega) (by decide) rfl rfl
      (by rw [tk_ltu] <;> first | omega | simpa using h214) (by decide)))
    have ev : vE C = .error Status.OFFSET_PAST_SCOPE := by rw [VV, T0, if_neg h212, if_neg h213, if_pos h214] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S16.trans (r214 (by unfold KP keep; wkr) hM)).le (by omega))
  have S16 := RunC.snoc S15 (RunC.f1 (ssz_encode_value.E.brF at_5f8 (by omega) (by decide) rfl rfl
    (by rw [tk_ltu] <;> first | omega | simpa using h214)))
  have S17 := RunC.snoc S16 (RunC.f1 (ssz_encode_value.E.srli (val := ofN (o / 4)) at_5fc (by omega) (by decide)
    (by decide) rfl (shr2 (by omega))))
  have S18 := RunC.snoc S17 (ldArg g (k := 8) at_600 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ln : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8) = (nd C).length := (nodeWords C _).1
  have ll : (nd C).length < 2 ^ 64 := by rw [← ln]; exact MerkleRec.u64_lt _ _
  by_cases h205 : (nd C).length < o / 4
  · have S19 := RunC.snoc S18 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c94) at_604 (by omega) (by decide) rfl rfl
      (by rw [ln, tk_ltu] <;> first | omega | simpa using h205) (by decide)))
    have ev : vE C = .error Status.LIMIT := by rw [VV, T0, if_neg h212, if_neg h213, if_neg h214, if_pos h205] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S19.trans (r205 (by unfold KP keep; wkr) hM)).le (by omega))
  have S19 := RunC.snoc S18 (RunC.f1 (ssz_encode_value.E.brF at_604 (by omega) (by decide) rfl rfl
    (by rw [ln, tk_ltu] <;> first | omega | simpa using h205)))
  have S20 := RunC.snoc S19 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + o)) at_608
    (by omega) (by decide) (by decide) rfl rfl (by rw [BitVec.ofNat_add])))
  by_cases h202' : endAddr C.m C.a < pos C.m C.a + o
  · have S21 := RunC.snoc S20 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c88) at_60c (by omega) (by decide) rfl rfl
      (by rw [ee, tk_ltu] <;> first | omega | simpa using h202') (by decide)))
    have ev : vE C = .error Status.TRUNCATED := by
      rw [VV, T0, if_neg h212, if_neg h213, if_neg h214, if_neg h205, if_pos h202'] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S21.trans (r202 (by unfold KP keep; wkr) hM)).le (by omega))
  have S21 := RunC.snoc S20 (RunC.f1 (ssz_encode_value.E.brF at_60c (by omega) (by decide) rfl rfl
    (by rw [ee, tk_ltu] <;> first | omega | simpa using h202')))
  have vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok (o / 4) := by
    rw [T0, if_neg h212, if_neg h213, if_neg h214, if_neg h205, if_neg h202']
  have H := HT (o / 4) hes hns vt (by omega)
  rw [VV, vt]
  refine ((OutcomeP.preE S21 (H.monoE ?_ (fun _ h => h))).leE (by omega))
  unfold VT keep; wkr

end

end Ssz.RISCV64.ssz_decode_value.PathE
