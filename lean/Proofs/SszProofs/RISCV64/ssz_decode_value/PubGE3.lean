import SszProofs.RISCV64.ssz_decode_value.PubGE2

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

/-- Where the checks at label 50 send execution. -/
inductive Dispatch50
  | empty
  | fixed
  | table (count : Nat)
  | refuse (code : Nat)

def Dispatch50.pc : Dispatch50 → Nat
  | .empty => 0x16c6
  | .fixed => 0x166e
  | .table _ => 0x1790
  | .refuse _ => 0x18fe

def Dispatch50.regs (C : Call) : Dispatch50 → Regs
  | .empty => VE C
  | .fixed => VF C
  | .table count => VT C count
  | .refuse code => viewErr C code

def Dispatch50.mem (C : Call) : Dispatch50 → Memory → Prop
  | .refuse _ => Frm C
  | _ => ME C

def fixedDispatch (C : Call) : Dispatch50 :=
  if scope C.m C.a = 0 then .empty
  else if scope C.m C.a % (en C).sszSize ≠ 0 then .refuse Status.SCOPE_UNDIVIDED
  else if (nd C).length < cnt C then .refuse Status.LIMIT
  else .fixed

def variableDispatch (C : Call) : Dispatch50 :=
  if (nd C).kind ≠ kindVector ∧ scope C.m C.a = 0 then .empty
  else match varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) with
    | .ok count => .table count
    | .error code => .refuse code

theorem withDispatch {C : Call} {N k : Nat} {R : Regs} {M : Memory → Prop}
    {d d' : Dispatch50} (eq : d = d')
    (run : RunC C N R M d'.pc (d'.regs C) (d'.mem C) k) :
    RunCU C N R M d.pc (d.regs C) (d.mem C) k := by
  obtain ⟨A, n, cs, hb, hc, hq, r⟩ := run
  exact ⟨A, n, cs, hb, hc, hq, by rw [eq]; exact r⟩

section
variable {C : Call} (g : Good C)
include g

theorem fixDispatch_u (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList)
    (hes : (en C).sszSize ≠ 0) :
    RunCU C 0x1652 (V50 C) (ME C) (fixedDispatch C).pc ((fixedDispatch C).regs C) ((fixedDispatch C).mem C) 12 := by
  have sp := span_ge
  have hkL := (Good.kLgeE g)
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have esl := (Good.eszLtE g) hs
  have scl := (Good.scopeLtE g) h30
  have S1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (V50 C) 0 (some 0)) (M := ME C)
    (vy := ofN 0) at_4d2 (by omega) (by decide) rfl rfl (by rw [tk_eq (by omega) (by decide)]; simpa using hes)))
  by_cases h0 : scope C.m C.a = 0
  · have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x16c6) (vy := ofN 0) at_4d6 (by omega)
      (by decide) rfl rfl (by rw [tk_eq (by omega) (by decide)]; simpa using h0) (by decide))))
    exact withDispatch (d' := .empty) (by rw [fixedDispatch, if_pos h0]) ((S2.mono (fun _ _ h => h) (fun _ h => h) (by unfold Dispatch50.regs VE keep; wkr) (fun _ h => h)).le (by omega))
  · have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_4d6 (by omega)
      (by decide) rfl rfl (by rw [tk_eq (by omega) (by decide)]; simpa using h0))))
    have S3 := RunC.snoc S2 (RunC.f1 (divu (val := ofN (cnt C)) at_4da (by omega) (by decide) (by decide) rfl rfl
      (by rw [divu_ofN (by omega) (by omega) hes]; rfl)))
    have S4 := RunC.snoc S3 (RunC.f1 (remu (val := ofN (scope C.m C.a % (en C).sszSize)) at_4de (by omega)
      (by decide) (by decide) rfl rfl (remu_ofN (by omega) (by omega) hes)))
    have rl : scope C.m C.a % (en C).sszSize < 2 ^ 64 := by
      have := Nat.mod_lt (scope C.m C.a) (Nat.pos_of_ne_zero hes); omega
    have cl : cnt C < 2 ^ 64 := by unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
    by_cases hm : scope C.m C.a % (en C).sszSize ≠ 0
    · have S5 := RunC.snoc S4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x18e4) (vy := ofN 0) at_4e2 (by omega)
        (by decide) rfl rfl (by rw [tk_ne rl (by decide)]; simpa using hm) (by decide))))
      exact withDispatch (d' := .refuse Status.SCOPE_UNDIVIDED) (by rw [fixedDispatch, if_neg h0, if_pos hm]) ((S5.trans (r209 (by unfold KP keep; wkr) hM)).le (by omega))
    · have S5 := RunC.snoc S4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_4e2 (by omega)
        (by decide) rfl rfl (by rw [tk_ne rl (by decide)]; simpa using hm))))
      have S6 := RunC.snoc S5 (ldArgX g (k := 8) at_4e6 (by omega) (by decide) (by decide) rfl rfl (by decide)
        (by decide) hM)
      have ln : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8) = (nd C).length := (nodeWords C _).1
      have ll : (nd C).length < 2 ^ 64 := by rw [← ln]; exact MerkleRec.u64_lt _ _
      by_cases hl : (nd C).length < cnt C
      · have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18d4) at_4ea (by omega) (by decide) rfl rfl
          (by rw [ln, tk_ltu ll cl]; simpa using hl) (by decide)))
        exact withDispatch (d' := .refuse Status.LIMIT) (by rw [fixedDispatch, if_neg h0, if_neg hm, if_pos hl]) ((S7.trans (r205 (by unfold KP keep; wkr) hM)).le (by omega))
      · have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.brF at_4ea (by omega) (by decide) rfl rfl
          (by rw [ln, tk_ltu ll cl]; simpa using hl)))
        exact withDispatch (d' := .fixed) (by rw [fixedDispatch, if_neg h0, if_neg hm, if_neg hl]) ((S7.mono (fun _ _ h => h) (fun _ h => h) (by unfold Dispatch50.regs VF keep; wkr) (fun _ h => h)).le (by omega))
theorem vec60Dispatch_u (h30 : Is30 C) (hv : (nd C).kind = kindVector) (hes : (en C).sszSize = 0) :
    RunCU C 0x1652 (V50 C) (ME C) (variableDispatch C).pc ((variableDispatch C).regs C) ((variableDispatch C).mem C) 30 := by
  have sp := span_ge
  have hkL := (Good.kLgeE g)
  have hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList := Or.inl hv
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have scl := (Good.scopeLtE g) h30
  obtain ⟨lp, ll⟩ := (Good.vecLenE g) hv
  obtain ⟨hpe, he63, hlt⟩ := (Good.encFitE g)
  have hns : ¬((nd C).kind ≠ kindVector ∧ scope C.m C.a = 0) := fun h => h.1 hv
  have kl : (nd C).kind < 2 ^ 64 := MerkleRec.u64_lt _ _
  have S1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (V50 C) 0 (some 0)) (M := ME C)
    (T := 0x16e0) (vy := ofN 0) at_4d2 (by omega) (by decide) rfl rfl
    (by rw [tk_eq] <;> first | omega | simpa using hes) (by decide)))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 7) at_560 (by omega) (by decide) (by decide)))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.brF at_562 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide), hv]; decide)))
  have S4 := RunC.snoc S3 (ldArgX g (k := 8) at_566 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ln : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8) = (nd C).length := (nodeWords C _).1
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.srli (val := ofN (scope C.m C.a / 4)) at_56a (by omega)
    (by decide) (by decide) rfl (shr2 scl)))
  by_cases h210 : scope C.m C.a / 4 < (nd C).length
  · have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18e8) (vx := ofN (scope C.m C.a / 4))
      (vy := ofN (u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8))) at_56e (by omega) (by decide) rfl rfl
      (by rw [ln, tk_ltu (by omega) ll]; simpa using h210) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.SCOPE_TOO_SMALL := by
      unfold varTable
      rw [if_pos hv, if_pos (show scope C.m C.a < 4 * (nd C).length by omega)] <;> rfl
    have result : variableDispatch C = .refuse Status.SCOPE_TOO_SMALL := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S6.trans (r210 (by unfold KP keep; wkr) hM)).le (by omega))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (scope C.m C.a / 4))
    (vy := ofN (u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8))) at_56e (by omega) (by decide) rfl rfl
    (by rw [ln, tk_ltu (by omega) ll]; simpa using h210)))
  have h4 : 4 * (nd C).length < 2 ^ 64 := by omega
  have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.slli (val := ofN (4 * (nd C).length)) at_572 (by omega)
    (by decide) (by decide) rfl (by rw [ln]; exact shl2 h4)))
  have S8 := RunC.snoc S7 (ldCurX g (k := 0) (val := ofN (pos C.m C.a)) at_576 (by omega) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (fun mem h => curPos g h))
  have S9 := RunC.snoc S8 (ldCtxX g (k := 24) at_57a (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ee : u64At C.m (C.a.ctx + 24) = endAddr C.m C.a := ctxEnd_eq C
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.sub (vx := ofN (u64At C.m (C.a.ctx + 24)))
    (vy := ofN (pos C.m C.a)) (val := ofN (endAddr C.m C.a - pos C.m C.a)) at_57e (by omega) (by decide)
    (by decide) rfl rfl (by rw [ee]; exact sub_ofN hpe (by omega))))
  by_cases h202 : endAddr C.m C.a - pos C.m C.a < 4 * (nd C).length
  · have S11 := RunC.snoc S10 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18c8)
      (vx := ofN (endAddr C.m C.a - pos C.m C.a)) (vy := ofN (4 * (nd C).length)) at_582 (by omega) (by decide)
      rfl rfl (by rw [tk_ltu (by omega) h4]; simpa using h202) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.TRUNCATED := by
      unfold varTable
      rw [if_pos hv, if_neg (show ¬scope C.m C.a < 4 * (nd C).length by omega),
        if_pos (show endAddr C.m C.a < pos C.m C.a + 4 * (nd C).length by omega)] <;> rfl
    have result : variableDispatch C = .refuse Status.TRUNCATED := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S11.trans (r202 (by unfold KP keep; wkr) hM)).le (by omega))
  have S11' := RunC.snoc S10 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (endAddr C.m C.a - pos C.m C.a))
    (vy := ofN (4 * (nd C).length)) at_582 (by omega) (by decide) rfl rfl
    (by rw [tk_ltu (by omega) h4]; simpa using h202)))
  have S11 := S11'.trans (load32 g (q := pos C.m C.a) at_586 at_58a at_58e at_590 at_594 at_598 at_59a at_59e at_5a2
    at_5a4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by rw [MerkleRec.addZ]) (by rw [BitVec.ofNat_add] <;> rfl) (by rw [BitVec.ofNat_add] <;> rfl) (by rw [BitVec.ofNat_add] <;> rfl)
    (le_refl _) (by omega) hM)
  have ul : readLE C.m (pos C.m C.a) 4 < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a); unfold u32At at this; omega
  by_cases h211 : readLE C.m (pos C.m C.a) 4 ≠ 4 * (nd C).length
  · have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18ec) at_5a8 (by omega) (by decide) rfl rfl
      (by rw [tk_ne ul] <;> first | omega | simpa using h211) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.FIRST_OFFSET := by
      unfold varTable; rw [if_pos hv, if_neg (show ¬scope C.m C.a < 4 * (nd C).length by omega), if_neg (show ¬endAddr C.m C.a < pos C.m C.a + 4 * (nd C).length by omega), if_pos (show u32At C.m (pos C.m C.a) ≠ 4 * (nd C).length from h211)] <;> rfl
    have result : variableDispatch C = .refuse Status.FIRST_OFFSET := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S12.trans (r211 (by unfold KP keep; wkr) hM)).le (by omega))
  have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brF at_5a8 (by omega) (by decide) rfl rfl
    (by rw [tk_ne ul] <;> first | omega | simpa using h211)))
  have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1790) at_5ac (by omega) (by decide) (by decide)))
  have vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok (nd C).length := by
    unfold varTable; rw [if_pos hv, if_neg (show ¬scope C.m C.a < 4 * (nd C).length by omega), if_neg (show ¬endAddr C.m C.a < pos C.m C.a + 4 * (nd C).length by omega), if_neg (show ¬u32At C.m (pos C.m C.a) ≠ 4 * (nd C).length from h211)]
  have result : variableDispatch C = .table (nd C).length := by
    unfold variableDispatch
    rw [if_neg hns, vt]
  exact withDispatch result ((S13.mono (fun _ _ h => h) (fun _ h => h) (by unfold Dispatch50.regs VT keep; wkr) (fun _ h => h)).le (by omega))
theorem list62Dispatch_u (h30 : Is30 C) (hl : (nd C).kind = kindList) (hes : (en C).sszSize = 0) :
    RunCU C 0x1652 (V50 C) (ME C) (variableDispatch C).pc ((variableDispatch C).regs C) ((variableDispatch C).mem C) 40 := by
  have sp := span_ge
  have hkL := (Good.kLgeE g)
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have scl := (Good.scopeLtE g) h30
  obtain ⟨hpe, he63, hlt⟩ := (Good.encFitE g)
  have hv : (nd C).kind ≠ kindVector := by rw [hl]; decide
  have kl : (nd C).kind < 2 ^ 64 := MerkleRec.u64_lt _ _
  have S1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (V50 C) 0 (some 0)) (M := ME C)
    (T := 0x16e0) (vy := ofN 0) at_4d2 (by omega) (by decide) rfl rfl
    (by rw [tk_eq] <;> first | omega | simpa using hes) (by decide)))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 7) at_560 (by omega) (by decide) (by decide)))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.brT (T := 0x172e) at_562 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide), hl]; decide) (by decide)))
  by_cases h0 : scope C.m C.a = 0
  · have S4 := RunC.snoc S3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x16c6) (vy := ofN 0) at_5ae (by omega)
      (by decide) rfl rfl (by rw [tk_eq] <;> first | omega | simpa using h0) (by decide))))
    exact withDispatch (d' := .empty) (by rw [variableDispatch, if_pos ⟨hv, h0⟩]) ((S4.mono (fun _ _ h => h) (fun _ h => h) (by unfold Dispatch50.regs VE keep; wkr) (fun _ h => h)).le (by omega))
  have hns : ¬((nd C).kind ≠ kindVector ∧ scope C.m C.a = 0) := fun h => h0 h.2
  have S4 := RunC.snoc S3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_5ae (by omega)
    (by decide) rfl rfl (by rw [tk_eq] <;> first | omega | simpa using h0))))
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 4) at_5b2 (by omega) (by decide) (by decide)))
  by_cases h210 : scope C.m C.a < 4
  · have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18e8) at_5b4 (by omega) (by decide) rfl rfl
      (by rw [tk_ltu] <;> first | omega | simpa using h210) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.SCOPE_TOO_SMALL := by
      unfold varTable; rw [if_neg hv, if_pos h210] <;> rfl
    have result : variableDispatch C = .refuse Status.SCOPE_TOO_SMALL := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S6.trans (r210 (by unfold KP keep; wkr) hM)).le (by omega))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brF at_5b4 (by omega) (by decide) rfl rfl
    (by rw [tk_ltu] <;> first | omega | simpa using h210)))
  have S7 := RunC.snoc S6 (ldCurX g (k := 0) (val := ofN (pos C.m C.a)) at_5b8 (by omega) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (fun mem h => curPos g h))
  have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (pos C.m C.a + 4)) at_5bc (by omega)
    (by decide) (by decide) rfl (by rw [BitVec.ofNat_add]; rfl)))
  have S9 := RunC.snoc S8 (ldCtxX g (k := 24) at_5c0 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ee : u64At C.m (C.a.ctx + 24) = endAddr C.m C.a := ctxEnd_eq C
  by_cases h202 : endAddr C.m C.a < pos C.m C.a + 4
  · have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18c8) at_5c4 (by omega) (by decide) rfl rfl
      (by rw [ee, tk_ltu] <;> first | omega | simpa using h202) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.TRUNCATED := by
      unfold varTable; rw [if_neg hv, if_neg h210, if_pos h202] <;> rfl
    have result : variableDispatch C = .refuse Status.TRUNCATED := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S10.trans (r202 (by unfold KP keep; wkr) hM)).le (by omega))
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.brF at_5c4 (by omega) (by decide) rfl rfl
    (by rw [ee, tk_ltu] <;> first | omega | simpa using h202)))
  have S11 := S10.trans (load32 g (q := pos C.m C.a) at_5c8 at_5cc at_5d0 at_5d2 at_5d6 at_5da at_5dc at_5e0 at_5e4
    at_5e6 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by rw [MerkleRec.addZ]) (by rw [BitVec.ofNat_add] <;> rfl) (by rw [BitVec.ofNat_add] <;> rfl) (by rw [BitVec.ofNat_add] <;> rfl)
    (le_refl _) (by omega) hM)
  let o := readLE C.m (pos C.m C.a) 4
  have ou : u32At C.m (pos C.m C.a) = o := rfl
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
  · have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18f0) at_5ec (by omega) (by decide) rfl rfl
      (by rw [tk_ltu] <;> first | omega | simpa using h212) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.OFFSET_BELOW_TABLE := by rw [T0, if_pos h212] <;> rfl
    have result : variableDispatch C = .refuse Status.OFFSET_BELOW_TABLE := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S13.trans (r212 (by unfold KP keep; wkr) hM)).le (by omega))
  have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.brF at_5ec (by omega) (by decide) rfl rfl
    (by rw [tk_ltu] <;> first | omega | simpa using h212)))
  have S14 := RunC.snoc S13 (RunC.f1 (ssz_encode_value.E.andi (val := ofN (o % 4)) at_5f0 (by omega) (by decide)
    (by decide) rfl (and3 (by omega))))
  by_cases h213 : o % 4 ≠ 0
  · have S15 := RunC.snoc S14 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x18f4) (vy := ofN 0) at_5f4 (by omega)
      (by decide) rfl rfl (by rw [tk_ne] <;> first | omega | simpa using h213) (by decide))))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.OFFSET_UNALIGNED := by rw [T0, if_neg h212, if_pos h213] <;> rfl
    have result : variableDispatch C = .refuse Status.OFFSET_UNALIGNED := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S15.trans (r213 (by unfold KP keep; wkr) hM)).le (by omega))
  have S15 := RunC.snoc S14 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_5f4 (by omega)
    (by decide) rfl rfl (by rw [tk_ne] <;> first | omega | simpa using h213))))
  by_cases h214 : scope C.m C.a < o
  · have S16 := RunC.snoc S15 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18f8) at_5f8 (by omega) (by decide) rfl rfl
      (by rw [tk_ltu] <;> first | omega | simpa using h214) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.OFFSET_PAST_SCOPE := by rw [T0, if_neg h212, if_neg h213, if_pos h214] <;> rfl
    have result : variableDispatch C = .refuse Status.OFFSET_PAST_SCOPE := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S16.trans (r214 (by unfold KP keep; wkr) hM)).le (by omega))
  have S16 := RunC.snoc S15 (RunC.f1 (ssz_encode_value.E.brF at_5f8 (by omega) (by decide) rfl rfl
    (by rw [tk_ltu] <;> first | omega | simpa using h214)))
  have S17 := RunC.snoc S16 (RunC.f1 (ssz_encode_value.E.srli (val := ofN (o / 4)) at_5fc (by omega) (by decide)
    (by decide) rfl (shr2 (by omega))))
  have S18 := RunC.snoc S17 (ldArgX g (k := 8) at_600 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ln : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8) = (nd C).length := (nodeWords C _).1
  have ll : (nd C).length < 2 ^ 64 := by rw [← ln]; exact MerkleRec.u64_lt _ _
  by_cases h205 : (nd C).length < o / 4
  · have S19 := RunC.snoc S18 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18d4) at_604 (by omega) (by decide) rfl rfl
      (by rw [ln, tk_ltu] <;> first | omega | simpa using h205) (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.LIMIT := by rw [T0, if_neg h212, if_neg h213, if_neg h214, if_pos h205] <;> rfl
    have result : variableDispatch C = .refuse Status.LIMIT := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S19.trans (r205 (by unfold KP keep; wkr) hM)).le (by omega))
  have S19 := RunC.snoc S18 (RunC.f1 (ssz_encode_value.E.brF at_604 (by omega) (by decide) rfl rfl
    (by rw [ln, tk_ltu] <;> first | omega | simpa using h205)))
  have S20 := RunC.snoc S19 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + o)) at_608
    (by omega) (by decide) (by decide) rfl rfl (by rw [BitVec.ofNat_add])))
  by_cases h202' : endAddr C.m C.a < pos C.m C.a + o
  · have S21 := RunC.snoc S20 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18c8) at_60c (by omega) (by decide) rfl rfl
      (by rw [ee, tk_ltu] <;> first | omega | simpa using h202') (by decide)))
    have hvTable : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .error Status.TRUNCATED := by
      rw [T0, if_neg h212, if_neg h213, if_neg h214, if_neg h205, if_pos h202'] <;> rfl
    have result : variableDispatch C = .refuse Status.TRUNCATED := by
      unfold variableDispatch
      rw [if_neg hns, hvTable]
    exact withDispatch result ((S21.trans (r202 (by unfold KP keep; wkr) hM)).le (by omega))
  have S21 := RunC.snoc S20 (RunC.f1 (ssz_encode_value.E.brF at_60c (by omega) (by decide) rfl rfl
    (by rw [ee, tk_ltu] <;> first | omega | simpa using h202')))
  have vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok (o / 4) := by
    rw [T0, if_neg h212, if_neg h213, if_neg h214, if_neg h205, if_neg h202']
  have result : variableDispatch C = .table (o / 4) := by
    unfold variableDispatch
    rw [if_neg hns, vt]
  exact withDispatch result ((S21.mono (fun _ _ h => h) (fun _ h => h) (by unfold Dispatch50.regs VT keep; wkr) (fun _ h => h)).le (by omega))

end

extract_lists fixDispatch_u as fixDispatch_acc
extract_lists vec60Dispatch_u as vec60Dispatch_acc
extract_lists list62Dispatch_u as list62Dispatch_acc

end Ssz.RISCV64.ssz_decode_value.PathE
