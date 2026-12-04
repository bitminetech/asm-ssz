import SszProofs.RISCV64.ssz_decode_value.PathE10

/-! Group E, fixed-size elements after the checks (0x166e → 0x169a): `WRITE_PARTREF (next,
count)`, `cursor.next := next + ROUND8 (mem_size × count)`. The rest is the continuation
`E52` (loop 52 with its calls). -/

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
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem and_m8 (x : Nat) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 8) = x / 8 * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : (2 ^ 64 - 8 : Nat) = 2 ^ 3 * (2 ^ 61 - 1) := by decide
  have e2 : x / 8 * 8 = 2 ^ 3 * (x / 2 ^ 3) := by rw [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
  rw [Nat.testBit_and, e1, e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega, show i - 3 + 3 = i by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h3, show ¬ (i - 3 < 61) by omega, show i - 3 + 3 = i by omega, this]
  · simp [h3]

/-- `ROUND8` of `x` (`x + 7` below 2^64). -/
theorem round8 {x : Nat} (hx : x + 7 < 2 ^ 64) : (ofN x + 0x7 &&& 0xfffffffffffffff8) = ofN (roundUp8 x) := by
  apply BitVec.eq_of_toNat_eq
  have e : ofN x + 0x7 = ofN (x + 7) := (BitVec.ofNat_add _ _).symm
  rw [e, BitVec.toNat_and, toNat_ofN_small hx, show (0xfffffffffffffff8 : Addr).toNat = 2 ^ 64 - 8 from rfl,
    and_m8 _ hx]
  unfold roundUp8
  rw [toNat_ofN_small (by omega)]

/-- The state at loop 52. -/
def st52 (C : Call) : DState :=
  { (stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C)) with
    next := (stA C).next + roundUp8 ((en C).memSize * cnt C) }

/-- The view at loop 52 (0x169a): s9 the count, s10 the first entry. -/
def V52 (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN (cnt C)), (26, ofN (stA C).next)])

/-- **Loop 52** (0x169a): the fixed-size entries, one call each. -/
def E52 (C : Call) : Prop :=
  (en C).sszSize ≠ 0 → scope C.m C.a ≠ 0 → scope C.m C.a % (en C).sszSize = 0 → cnt C ≤ (nd C).length →
    OutcomeP C 0x169a (V52 C) (fun mem => Frm C mem ∧ Cur C (st52 C) mem) (fixV C) (kL C - 200)

section
variable {C : Call} (g : Good C)
include g

/-- `sd v, 8(s3)`: `cursor.next` moves; the walk's stores lie apart from the cursor. -/
theorem nextSt {mem : Memory} {st : DState} (F : Frm C mem) (cu : Cur C st mem)
    (hws : writes C.m C.a = true → ∀ x b, lastStore st.writes x = some b → ¬Within C.a.cursor 16 (ofN x)) (n' : Nat) :
    Frm C (mem.write64 (cur C + 0x8) (ofN n')) ∧ Cur C { st with next := n' } (mem.write64 (cur C + 0x8) (ofN n')) := by
  have hf := g.curFit
  have hq : ∀ i < 8, Within C.a.cursor 16 (cur C + 0x8 + ofN i) := fun i hi => g.curByte (k := 8) (by decide) hi
  have hq' : ∀ i < 8, (fun p : Addr => C.a.cursor + 8 ≤ p.toNat ∧ p.toNat < C.a.cursor + 16) (cur C + 0x8 + ofN i) :=
    fun i hi => by
      show C.a.cursor + 8 ≤ (ofN C.a.cursor + ofN 8 + ofN i).toNat ∧ (ofN C.a.cursor + ofN 8 + ofN i).toNat < _
      rw [addr3 (by omega)]; omega
  refine ⟨F.curStore g (k := 8) (by decide) _, ⟨?_, ?_, fun hw => ?_, cu.fit⟩⟩
  · have hpos : (mem.write64 (cur C + 0x8) (ofN n')).read64 (cur C) = mem.read64 (cur C) := by
      apply Ssz.RISCV64.Bytes.read64_eq
      intro i hi
      apply read8_away (X := fun p : Addr => C.a.cursor + 8 ≤ p.toNat) mem
      · intro j hj
        show C.a.cursor + 8 ≤ (ofN C.a.cursor + ofN 8 + ofN j).toNat
        rw [addr3 (by omega)]; omega
      · show ¬(C.a.cursor + 8 ≤ (ofN C.a.cursor + ofN i).toNat)
        rw [← BitVec.ofNat_add, toNat_ofN_small (by omega)]; omega
    rw [hpos]; exact cu.pos
  · exact Ssz.RISCV64.Bytes.read64_write64 _ _ _
  · intro x b hx
    have hc := hws hw x b hx
    apply UInt8.toBitVec_inj.mp
    show (mem.write64 (cur C + 0x8) (ofN n')).read8 (ofN x) = b.toBitVec
    rw [read8_away mem hq hc]
    exact congrArg UInt8.toBitVec (cu.holds hw x b hx)

omit g in
theorem stA_writes (C : Call) : (stA C).writes = [] := by
  unfold stA; split <;> rfl

/-- The `PartRef` store lies apart from the cursor. -/
theorem prApart (hP : PartW C) (n : Nat) :
    writes C.m C.a = true → ∀ x b, lastStore ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) n)).writes x =
      some b → ¬Within C.a.cursor 16 (ofN x) := by
  intro hw x b hx
  obtain ⟨_, hr, hreg, _⟩ := hP hw
  have e : ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) n)).writes =
      [(rA C, partRefBytes ((stA C).next - bA C) n)] := by
    simp only [DState.store, stA_writes, List.nil_append]; rfl
  rw [e, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    Ssz.Proofs.Reference.DecodeComposes.partRefBytes_size] at hx
  by_cases hin : rA C ≤ x ∧ x < rA C + 16
  · have := Good.regionCursor (p := ofN x) g hw
    apply this
    have := hreg (x - rA C) (by omega)
    rwa [Nat.add_sub_cancel' hin.1] at this
  · rw [if_neg hin] at hx; cases hx

/-- 0x166e → 0x169a. -/
theorem fixPre (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hP : PartW C)
    (hes : (en C).sszSize ≠ 0) (hlim : cnt C ≤ (nd C).length) :
    RunC C 0x166e (VF C) (ME C) 0x169a (V52 C) (fun mem => Frm C mem ∧ Cur C (st52 C) mem) 12 := by
  have sp := span_ge
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have scl := Good.scopeLtE g h30
  have hel := Good.elemLtE g hs
  have mw := Ssz.Proofs.Reference.DecodeBounds2.mul_nowrap (D C.m C.a) (Good.allValidE g) (nd C).element (en C)
    (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hel) hes (scope C.m C.a) scl
  have cl : cnt C < 2 ^ 64 := by unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
  have ms : u64At C.m ((D C.m C.a).nodeAddr (nd C).element + 32) = (en C).memSize := (nodeWords C _).2.2.2
  have msl : (en C).memSize < 2 ^ 64 := by rw [← ms]; exact MerkleRec.u64_lt _ _
  obtain ⟨mw1, mw2⟩ := mw
  have mw1' : (en C).memSize * cnt C + 7 < 2 ^ 64 := mw1
  -- the tail from 0x1686, after the `PartRef`
  have T : ∀ R : Regs, (∀ x v, V52 C x = some v → R x = some v) → R 24 = some (ofN (eAddr C)) →
      R 25 = some (ofN (cnt C)) → R 26 = some (ofN (stA C).next) → R 19 = some (cur C) →
      RunC C 0x1686 R (fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C))) mem)
        0x169a (V52 C) (fun mem => Frm C mem ∧ Cur C (st52 C) mem) 6 := by
    intro R hR r24 r25 r26 r19
    have S1 := ldNode g (R := R) (M := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next
      (bA C) (cnt C))) mem) (j := (nd C).element) (k := 32) at_506 (by omega) (by decide) (by decide) hel r24 rfl
      (by decide) (by decide) (fun _ h => h.1)
    have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.mul (val := ofN ((en C).memSize * cnt C)) at_50a (by omega)
      (by decide) (by decide) rfl (by rw [Function.update_of_ne (by decide)]; exact r25)
      (by rw [ms, toNat_ofN_small msl, toNat_ofN_small cl])))
    have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.addi (val := ofN ((en C).memSize * cnt C) + 0x7) at_50e
      (by omega) (by decide) (by decide) rfl rfl))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.andi (val := ofN (roundUp8 ((en C).memSize * cnt C))) at_510
      (by omega) (by decide) (by decide) rfl (round8 mw1')))
    have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.add
      (val := ofN ((stA C).next + roundUp8 ((en C).memSize * cnt C))) at_514 (by omega) (by decide) (by decide) rfl
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r26)
      (by rw [← BitVec.ofNat_add, Nat.add_comm])))
    have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (st52 C) mem) at_516
      (by omega) (by decide) (by simp only [Function.update_of_ne (show (19 : Reg) ≠ 7 by decide)]; exact r19) rfl (g.curAl (k := 8) (by decide) (by decide)) (g.curWr (k := 8) (by decide))
      (fun mem h => nextSt g h.1 h.2 (prApart g hP (cnt C)) _))
      (by have := g.qCur (k := 8) (by decide) true; simpa using this))
    refine S6.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
    intro x v hx
    by_cases e : x = 7
    · subst e; have h7 : V52 C 7 = none := rfl; rw [h7] at hx; cases hx
    · simp only [Function.update_of_ne e]
      exact hR x v hx
  have S1 := ldCur g (R := VF C) (M := ME C) (k := 8) (val := ofN (stA C).next) at_4ee (by omega) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (fun mem h => h.2.next)
  have S2 := RunC.snoc S1 (ldCtx g (k := 16) at_4f2 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have cw : u64At C.m (C.a.ctx + 16) = ctxWrite C.m C.a.ctx := ctxWrite_eq C
  have cwl : ctxWrite C.m C.a.ctx < 2 ^ 64 := by rw [← cw]; exact MerkleRec.u64_lt _ _
  rcases g.ctxW01 with h0 | h1
  · have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, h0] at e; exact absurd e (by decide)
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1686) (vy := ofN 0) at_4f6 (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cwl (by decide)] <;> first | omega | simpa using h0) (by decide))))
    have S3' := S3.mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h)
      (M0 := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C))) mem)
      (fun mem ⟨F, cu⟩ => ⟨F, Cur.measure cu hw _⟩)
    exact (S3'.trans (T _ (by unfold V52 keep; wkr) rfl rfl rfl rfl)).le (by omega)
  · have hw : writes C.m C.a = true := g.writes_iff.mpr h1
    obtain ⟨r8, hr, hreg, hbc, hc⟩ := hP hw
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_4f6 (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cwl (by decide)] <;> first | omega | simp [h1]))))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.sub at_4fa (by omega) (by decide) (by decide) rfl rfl rfl))
    obtain ⟨a0, w0, q0⟩ := prAcc g hw r8 hr hreg (j := 0) (by decide) (by decide)
    obtain ⟨a8, w8, q8⟩ := prAcc g hw r8 hr hreg (j := 8) (by decide) (by decide)
    have S5 := RunC.snoc S4 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => ∃ mem0, ME C mem0 ∧ mem = mem0.write64 (ofN (rA C) + 0x0) (ofN (stA C).next - ofN (bA C)))
      at_4fe (by omega) (by decide) rfl rfl a0 w0 (fun mem h => ⟨mem, h, rfl⟩)) q0)
    have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) (cnt C))) mem)
      at_502 (by omega) (by decide) rfl rfl a8 w8 (fun mem h => by
        obtain ⟨mem0, ⟨F, cu⟩, rfl⟩ := h
        exact prStore g F cu hw hr hreg hbc hc cl)) q8)
    exact (S6.trans (T _ (by unfold V52 keep; wkr) rfl rfl rfl rfl)).le (by omega)

/-- **`EFix` from `E52`.** -/
theorem eFix (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hP : PartW C)
    (H52 : E52 C) : EFix C := by
  intro hes h0 hm hl
  have hkL := Good.kLgeE g
  have hk70 := Good.kL70E g
  exact (OutcomeP.preE (fixPre g h30 hs hP hes hl) (H52 hes h0 hm hl)).leE (by omega)

end

end Ssz.RISCV64.ssz_decode_value.PathE
