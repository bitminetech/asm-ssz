import SszProofs.RISCV64.ssz_decode_value.PubGE0

/-! Group E for two calls, part 1: the single-call pieces that are already straight runs
(`pre50`, the refusal blocks, `ok52`, `err52`, `head68`, `ok68`, `err68`) with explicit access lists. -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.CallSite.DecodeRel (nestedStop)
open Ssz.RISCV64.ssz_decode_value

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C : Call}

section
variable (g : Good C)
include g

theorem pre50X (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) :
    RunC C 0x1668 (V30 C) (ME C) 0x1a12 (V50 C) (ME C) 12 := by
  have sp := span_ge
  have k9 : (nd C).kind ≠ 9 := by rcases hs with h | h <;> rw [h] <;> decide
  have k4 : (nd C).kind ≠ 4 := by rcases hs with h | h <;> rw [h] <;> decide
  have k6 : (nd C).kind ≠ 6 := by rcases hs with h | h <;> rw [h] <;> decide
  have kl : (nd C).kind < 2 ^ 64 := MerkleRec.u64_lt _ _
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := V30 C) (M := ME C) (imm := ofN 9) at_128 (by omega)
    (by decide) (by decide))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.brT (T := 0x16a4) at_12a (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide)]; simpa using k9) (by decide)))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 4) at_164 (by omega) (by decide) (by decide)))
  have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1714) at_166 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide)]; simpa using k4) (by decide)))
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 6) at_1d4 (by omega) (by decide) (by decide)))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.brT (T := 0x19fc) at_1d6 (by omega) (by decide) rfl rfl
    (by rw [tk_ne kl (by decide)]; simpa using k6) (by decide)))
  have S7 := RunC.snoc S6 (ldArgX g (k := 16) at_4bc (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have S8 := RunC.snoc S7 (ldCtxX g (k := 0) at_4c0 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have S9 := RunC.snoc S8 (RunC.f1 (ssz_encode_value.E.li (imm := ofN 0x48) at_4c4 (by omega) (by decide)
    (by decide)))
  obtain ⟨f1, f2, f3⟩ := (Good.eAddrFitE g) hs
  have el : u64At C.m ((D C.m C.a).nodeAddr (nodeIndex C.m C.a) + 16) = (nd C).element := (nodeWords C _).2.1
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.mul (val := ofN ((nd C).element * 72)) at_4c8 (by omega)
    (by decide) (by decide) rfl rfl (by rw [el]; apply congrArg; rw [toNat_ofN_small (by omega)]; rfl)))
  have cn : u64At C.m (C.a.ctx + 0) = C.a.desc + (D C.m C.a).nodesOffset := ctxNodes_eq g
  have S11 := RunC.snoc S10 (RunC.f1 (ssz_encode_value.E.add (val := ofN (eAddr C)) at_4cc (by omega)
    (by decide) (by decide) rfl rfl (by rw [cn, ← BitVec.ofNat_add, f3])))
  have S12 := RunC.snoc S11 (ldNodeX g (j := (nd C).element) (k := 24) at_4ce (by omega) (by decide) (by decide)
    ((Good.elemLtE g) hs) rfl rfl (by decide) (by decide) hM)
  refine S12.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V50 keep
  wkr

end

theorem pre50_u (g : Good C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) :
    RunCU C 0x1668 (V30 C) (ME C) 0x1a12 (V50 C) (ME C) 12 := pre50X g hs

theorem r202_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1c88 R M 0x1cbe (viewErr C Status.TRUNCATED) (Frm C) 2 := r202 hR hM
theorem r205_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1c94 R M 0x1cbe (viewErr C Status.LIMIT) (Frm C) 2 := r205 hR hM
theorem r209_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1ca4 R M 0x1cbe (viewErr C Status.SCOPE_UNDIVIDED) (Frm C) 2 := r209 hR hM
theorem r210_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1ca8 R M 0x1cbe (viewErr C Status.SCOPE_TOO_SMALL) (Frm C) 2 := r210 hR hM
theorem r211_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1cac R M 0x1cbe (viewErr C Status.FIRST_OFFSET) (Frm C) 2 := r211 hR hM
theorem r212_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1cb0 R M 0x1cbe (viewErr C Status.OFFSET_BELOW_TABLE) (Frm C) 2 := r212 hR hM
theorem r213_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1cb4 R M 0x1cbe (viewErr C Status.OFFSET_UNALIGNED) (Frm C) 2 := r213 hR hM
theorem r214_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1cb8 R M 0x1cbe (viewErr C Status.OFFSET_PAST_SCOPE) (Frm C) 2 := r214 hR hM
theorem r215_u {R : Regs} {M : Memory → Prop} (hR : KP C R) (hM : ∀ mem, M mem → Frm C mem) :
    RunCU C 0x1cbc R M 0x1cbe (viewErr C Status.OFFSET_UNORDERED) (Frm C) 1 := r215 hR hM

theorem err52_u (g : Good C) {k x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunCU C 0x1a78 (A52 C k x) (AfterM C (.error x) (fun _ => True)) 0x1cbe (viewErr C x) (Frm C) 1 :=
  err52 g hx0 hx64

section
variable (g : Good C)
include g

theorem ok52X (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) {k : Nat} (hk : k < cnt C)
    {st2 : DState} :
    RunC C 0x1a78 (A52 C k 0) (AfterM C (.ok st2) (fun _ => True)) 0x1a5a (W52 C (k + 1))
      (AfterM C (.ok st2) (fun _ => True)) 5 := by
  have sp := span_ge
  have hel := Good.elemLtE g hs
  have cl : cnt C < 2 ^ 64 := by
    have := Good.scopeLtE g h30
    unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
  have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (A52 C k 0) 0 (some 0))
    (M := AfterM C (.ok st2) (fun _ => True)) (vx := ofN 0) (vy := ofN 0) at_538 (by omega) (by decide)
    rfl rfl (by decide)))
  have B2 := RunC.snoc B1 (ldNodeX g (j := (nd C).element) (k := 32) at_53c (by omega) (by decide) (by decide) hel
    rfl rfl (by decide) (by decide) (fun _ h => h.1))
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.add (val := ofN ((stA C).next + (k + 1) * (en C).memSize))
    at_540 (by omega) (by decide) (by decide) rfl rfl
    (by
      show ofN ((stA C).next + k * (en C).memSize) + ofN (en C).memSize = _
      rw [← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc])))
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (cnt C - (k + 1))) at_542 (by omega)
    (by decide) (by decide) rfl
    (by rw [decE (by omega) (by omega), Nat.sub_sub])))
  have B5 := RunC.snoc B4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1a5a) at_544 (by omega) (by decide)
    (by decide)))
  exact B5.mono (fun _ _ h => h) (fun _ h => h) (by unfold W52 keep; wkrF) (fun _ h => h)

end

theorem ok52_u (g : Good C) (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) {k : Nat}
    (hk : k < cnt C) {st2 : DState} :
    RunCU C 0x1a78 (A52 C k 0) (AfterM C (.ok st2) (fun _ => True)) 0x1a5a (W52 C (k + 1))
      (AfterM C (.ok st2) (fun _ => True)) 5 := ok52X g h30 hs hk

section
variable (g : Good C)
include g

theorem head68X {count k : Nat} (cl : count < 2 ^ 62) (hk : k < count)
    (tf : pos C.m C.a + 4 * count ≤ endAddr C.m C.a) {st : DState} :
    RunC C 0x1be4 (W68 C count k) (M68 C st) 0x1c3e (X68 C count k) (M68 C st) 30 := by
  have sp := span_ge
  have hM : ∀ mem, M68 C st mem → Frm C mem := fun _ h => h.1
  obtain ⟨hpe, he63, hlt⟩ := Good.encFitE g
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := W68 C count k) (M := M68 C st) at_6a4 (by omega)
    (by decide) rfl rfl (by rw [tk_geu (by omega) (by omega)]; simp only [decide_eq_false_iff_not]; omega))
  have S2 := RunC.snoc S1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (pos C.m C.a)) at_6a8 (by omega)
    (by decide) (by decide) rfl (g.slotAl (k := 72) (by decide) (by decide)) (g.slotR (k := 72) (by decide))
    (fun mem H => H.2.2 (72, _) (.head _)))
    (g.qSlot (k := 72) (by decide) .double (by decide) false))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.slli (val := ofN (4 * k)) at_6aa (by omega)
    (by decide) (by decide) rfl (shl2 (by omega))))
  have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + 4 * k)) at_6ae (by omega)
    (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))
  have S5 := S4.trans (load32 g (q := pos C.m C.a + 4 * k) at_6b0 at_6b4 at_6b8 at_6ba at_6be at_6c2 at_6c4
    at_6c8 at_6cc at_6ce (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by rw [MerkleRec.addZ]) (offE (b := 1) rfl) (offE (b := 2) rfl) (offE (b := 3) rfl)
    (by omega) (by omega) hM)
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (k + 1)) at_6d2 (by omega)
    (by decide) (by decide) rfl (offE (b := 1) rfl)))
  have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.mv at_6d6 (by omega) (by decide) (by decide) rfl))
  have scl : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  by_cases hl : k + 1 < count
  · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brF at_6d8 (by omega) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; simp only [decide_eq_false_iff_not]; omega)))
    have S9 := S8.trans (load32 g (q := pos C.m C.a + 4 * (k + 1)) at_6dc at_6e0 at_6e4 at_6e6 at_6ea at_6ee at_6f0
      at_6f4 at_6f8 at_6fa (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (offE (b := 4) (by omega)) (offE (b := 5) (by omega)) (offE (b := 6) (by omega)) (offE (b := 7) (by omega))
      (by omega) (by omega) hM)
    have e : stop68 C count k = u32At C.m (pos C.m C.a + 4 * (k + 1)) := by
      unfold stop68 nestedStop; rw [if_pos hl]
    refine (S9.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
    unfold X68 keep start68
    rw [e]
    wkrF
  · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c3e) at_6d8 (by omega) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; simp only [decide_eq_true_eq]; omega) (by decide)))
    have e : stop68 C count k = scope C.m C.a := by
      unfold stop68 nestedStop; rw [if_neg hl]
    refine (S8.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
    unfold X68 keep start68
    rw [e]
    wkrF

end

theorem head68_u (g : Good C) {count k : Nat} (cl : count < 2 ^ 62) (hk : k < count)
    (tf : pos C.m C.a + 4 * count ≤ endAddr C.m C.a) {st : DState} :
    RunCU C 0x1be4 (W68 C count k) (M68 C st) 0x1c3e (X68 C count k) (M68 C st) 30 := head68X g cl hk tf

theorem err68_u (g : Good C) {count k x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunCU C 0x1c5c (A68 C count k x) (AfterM C (.error x) (LocW C (L68 C))) 0x1cbe (viewErr C x) (Frm C) 1 :=
  err68 g hx0 hx64

theorem ok68_u (g : Good C) {count k : Nat} {st2 : DState} :
    RunCU C 0x1c5c (A68 C count k 0) (AfterM C (.ok st2) (LocW C (L68 C))) 0x1be4 (W68 C count (k + 1))
      (AfterM C (.ok st2) (LocW C (L68 C))) 3 := ok68 g

end

extract_lists pre50_u as pre50_acc
extract_lists r202_u as r202_acc
extract_lists r205_u as r205_acc
extract_lists r209_u as r209_acc
extract_lists r210_u as r210_acc
extract_lists r211_u as r211_acc
extract_lists r212_u as r212_acc
extract_lists r213_u as r213_acc
extract_lists r214_u as r214_acc
extract_lists r215_u as r215_acc
extract_lists err52_u as err52_acc
extract_lists ok52_u as ok52_acc
extract_lists head68_u as head68_acc
extract_lists err68_u as err68_acc
extract_lists ok68_u as ok68_acc

end Ssz.RISCV64.ssz_decode_value.PathE
