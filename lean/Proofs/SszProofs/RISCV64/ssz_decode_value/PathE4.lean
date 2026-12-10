import SszProofs.RISCV64.ssz_decode_value.PathE3

/-! Group E, label 60 (variable-size elements, 0x1a12 → 0x1b50): the offset table of a
`Vector` (210, 202, 211) and of a `List` (55, 210, 202, 212, 213, 214, 205, 202). The rest
is the continuation `ETab` (from 0x1a2e / label 64: the checks of label 65, label 67, loop 68
with its calls). -/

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

theorem shl2 {x : Nat} (h : 4 * x < 2 ^ 64) : ofN x <<< 2 = ofN (4 * x) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x < 2 ^ 64 := by omega
  have h2 : x * 2 ^ 2 = 4 * x := by omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, h2]

theorem shr2 {x : Nat} (hx : x < 2 ^ 64) : ofN x >>> 2 = ofN (x / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show x / 4 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

theorem and3 {x : Nat} (hx : x < 2 ^ 64) : (ofN x &&& 3) = ofN (x % 4) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3 : BitVec 64).toNat = 2 ^ 2 - 1 := rfl
  rw [BitVec.toNat_and, toNat_ofN_small hx, h3, toNat_ofN_small (by omega), Nat.and_two_pow_sub_one_eq_mod]

/-- The walk verdict after the table of label 60/62 (`count` entries). -/
def tabV (C : Call) (count : Nat) : Except Nat DState :=
  match checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count with
  | .error c => .error c
  | .ok () => (List.range count).foldlM (nestedStep C.m (childOf C) (nd C).element (pos C.m C.a) (scope C.m C.a) count)
      (nestedStart (rA C) (bA C) (stA C) count)

/-- The view at 0x1b50 (label 64): s9 the count, t2 the table (`pos`). -/
def VT (C : Call) (count : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN count), (7, ofN (pos C.m C.a))])

/-- **0x1b50** (label 64): the checks of label 65, label 67 and loop 68. -/
def ETab (C : Call) : Prop :=
  ∀ count, (en C).sszSize = 0 → ¬((nd C).kind ≠ kindVector ∧ scope C.m C.a = 0) →
    varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok count → count < 2 ^ 62 →
    OutcomeP C 0x1b50 (VT C count) (ME C) (tabV C count) (kL C - 100)

theorem vE_var {C : Call} (h : (en C).sszSize = 0) (hns : ¬((nd C).kind ≠ kindVector ∧ scope C.m C.a = 0)) :
    vE C = match varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) with
      | .error c => .error c
      | .ok count => tabV C count := by
  unfold vE decElems
  simp only
  rw [if_neg (fun h' => h' h), if_neg hns, Ssz.Proofs.Reference.CallSite.DecodeRel.varEntries_eq, stA_pos]
  generalize varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = x
  cases x with
  | error c => rfl
  | ok count => unfold tabV; rfl

theorem vE_55' {C : Call} (h : (en C).sszSize = 0) (hk : (nd C).kind ≠ kindVector) (h0 : scope C.m C.a = 0) :
    vE C = .ok (st55 C) := by
  unfold vE decElems st55
  simp only
  rw [if_neg (fun h' => h' h), if_pos ⟨hk, h0⟩]

section
variable {C : Call} (g : Good C)
include g

theorem curPos {mem : Memory} (h : ME C mem) : mem.read64 (cur C + ofN 0) = ofN (pos C.m C.a) := by
  rw [show cur C + ofN 0 = cur C from BitVec.add_zero _, h.2.pos, stA_pos]

/-- Label 60, a `Vector` of variable-size elements: 0x1a12 → 0x1b50 or a refusal. -/
theorem vec60 (h30 : Is30 C) (hv : (nd C).kind = kindVector) (hes : (en C).sszSize = 0) (HT : ETab C) :
    OutcomeP C 0x1a12 (V50 C) (ME C) (vE C) (kL C - 50) := by
  have sp := span_ge
  have hkL := (Good.kLgeE g)
  have hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList := Or.inl hv
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have scl := (Good.scopeLtE g) h30
  obtain ⟨lp, ll⟩ := (Good.vecLenE g) hv
  obtain ⟨hpe, he63, hlt⟩ := (Good.encFitE g)
  have hns : ¬((nd C).kind ≠ kindVector ∧ scope C.m C.a = 0) := fun h => h.1 hv
  have VV := vE_var hes hns
  have kl : (nd C).kind < 2 ^ 64 := MerkleRec.u64_lt _ _
  have S1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (V50 C) 0 (some 0)) (M := ME C)
    (T := 0x1aa0) (vy := ofN 0) at_4d2 (by omega) (by decide) rfl rfl
    (by rw [tk_eq] <;> first | omega | simpa using hes) (by decide)))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 7) at_560 (by omega) (by decide) (by decide)))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.brF at_562 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide), hv]; decide)))
  have S4 := RunC.snoc S3 (ldArg g (k := 8) at_566 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ln : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8) = (nd C).length := (nodeWords C _).1
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.srli (val := ofN (scope C.m C.a / 4)) at_56a (by omega)
    (by decide) (by decide) rfl (shr2 scl)))
  by_cases h210 : scope C.m C.a / 4 < (nd C).length
  · have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1ca8) (vx := ofN (scope C.m C.a / 4))
      (vy := ofN (u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8))) at_56e (by omega) (by decide) rfl rfl
      (by rw [ln, tk_ltu (by omega) ll]; simpa using h210) (by decide)))
    have ev : vE C = .error Status.SCOPE_TOO_SMALL := by
      rw [VV]; unfold varTable
      rw [if_pos hv, if_pos (show scope C.m C.a < 4 * (nd C).length by omega)] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S6.trans (r210 (by unfold KP keep; wkr) hM)).le (by omega))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (scope C.m C.a / 4))
    (vy := ofN (u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 8))) at_56e (by omega) (by decide) rfl rfl
    (by rw [ln, tk_ltu (by omega) ll]; simpa using h210)))
  have h4 : 4 * (nd C).length < 2 ^ 64 := by omega
  have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.slli (val := ofN (4 * (nd C).length)) at_572 (by omega)
    (by decide) (by decide) rfl (by rw [ln]; exact shl2 h4)))
  have S8 := RunC.snoc S7 (ldCur g (k := 0) (val := ofN (pos C.m C.a)) at_576 (by omega) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (fun mem h => curPos g h))
  have S9 := RunC.snoc S8 (ldCtx g (k := 24) at_57a (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have ee : u64At C.m (C.a.ctx + 24) = endAddr C.m C.a := ctxEnd_eq C
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.sub (vx := ofN (u64At C.m (C.a.ctx + 24)))
    (vy := ofN (pos C.m C.a)) (val := ofN (endAddr C.m C.a - pos C.m C.a)) at_57e (by omega) (by decide)
    (by decide) rfl rfl (by rw [ee]; exact sub_ofN hpe (by omega))))
  by_cases h202 : endAddr C.m C.a - pos C.m C.a < 4 * (nd C).length
  · have S11 := RunC.snoc S10 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c88)
      (vx := ofN (endAddr C.m C.a - pos C.m C.a)) (vy := ofN (4 * (nd C).length)) at_582 (by omega) (by decide)
      rfl rfl (by rw [tk_ltu (by omega) h4]; simpa using h202) (by decide)))
    have ev : vE C = .error Status.TRUNCATED := by
      rw [VV]; unfold varTable
      rw [if_pos hv, if_neg (show ¬scope C.m C.a < 4 * (nd C).length by omega),
        if_pos (show endAddr C.m C.a < pos C.m C.a + 4 * (nd C).length by omega)] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S11.trans (r202 (by unfold KP keep; wkr) hM)).le (by omega))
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
  · have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cac) at_5a8 (by omega) (by decide) rfl rfl
      (by rw [tk_ne ul] <;> first | omega | simpa using h211) (by decide)))
    have ev : vE C = .error Status.FIRST_OFFSET := by
      rw [VV]; unfold varTable; rw [if_pos hv, if_neg (show ¬scope C.m C.a < 4 * (nd C).length by omega), if_neg (show ¬endAddr C.m C.a < pos C.m C.a + 4 * (nd C).length by omega), if_pos (show u32At C.m (pos C.m C.a) ≠ 4 * (nd C).length from h211)] <;> rfl
    exact OutcomeP.ofC <| out_err ev (by decide) ((S12.trans (r211 (by unfold KP keep; wkr) hM)).le (by omega))
  have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brF at_5a8 (by omega) (by decide) rfl rfl
    (by rw [tk_ne ul] <;> first | omega | simpa using h211)))
  have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1b50) at_5ac (by omega) (by decide) (by decide)))
  have vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok (nd C).length := by
    unfold varTable; rw [if_pos hv, if_neg (show ¬scope C.m C.a < 4 * (nd C).length by omega), if_neg (show ¬endAddr C.m C.a < pos C.m C.a + 4 * (nd C).length by omega), if_neg (show ¬u32At C.m (pos C.m C.a) ≠ 4 * (nd C).length from h211)]
  have H := HT (nd C).length hes hns vt (by omega)
  rw [VV, vt]
  refine ((OutcomeP.preE S13 (H.monoE ?_ (fun _ h => h))).leE (by omega))
  unfold VT keep; wkr

end

end Ssz.RISCV64.ssz_decode_value.PathE
