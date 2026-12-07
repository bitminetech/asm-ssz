import SszProofs.RISCV64.ssz_decode_value.PubGEb1

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

inductive Step65Exit
  | done
  | next
  | refuse (code : Nat)

def Step65Exit.pc : Step65Exit → Nat
  | .done => 0x17fe
  | .next => 0x1792
  | .refuse _ => 0x18fe

def Step65Exit.regs (C : Call) (count k : Nat) : Step65Exit → Regs
  | .done => VT C count
  | .next => VK C count (k + 1)
  | .refuse code => viewErr C code

def Step65Exit.mem (C : Call) : Step65Exit → Memory → Prop
  | .refuse _ => Frm C
  | _ => ME C

def step65Exit (C : Call) (count k : Nat) : Step65Exit :=
  match F65 C.m (pos C.m C.a) (scope C.m C.a) count () k with
  | .error code => .refuse code
  | .ok () => if count ≤ k + 1 then .done else .next

theorem step65_retarget {C : Call} {count k n : Nat} {d d' : Step65Exit} (eq : d = d')
    (run : RunC C 0x1792 (VK C count k) (ME C) d'.pc (d'.regs C count k) (d'.mem C) n) :
    RunCU C 0x1792 (VK C count k) (ME C) d.pc (d.regs C count k) (d.mem C) n := by
  obtain ⟨A, n, cs, hb, hc, hq, r⟩ := run
  exact ⟨A, n, cs, hb, hc, hq, by rw [eq]; exact r⟩

theorem step65_u {C : Call} (g : Good C) {count k : Nat} (cl : count < 2 ^ 62) (kc : k < count)
    (tf : pos C.m C.a + 4 * count ≤ endAddr C.m C.a) :
    RunCU C 0x1792 (VK C count k) (ME C) (step65Exit C count k).pc
      ((step65Exit C count k).regs C count k) ((step65Exit C count k).mem C) 40 := by
  have sp := span_ge
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  obtain ⟨hpe, he63, hlt⟩ := Good.encFitE g
  have scl : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := VK C count k) (M := ME C) at_612 (by omega)
    (by decide) rfl rfl (by rw [tk_geu] <;> first | omega | (simp; omega)))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.slli (val := ofN (4 * k)) at_616 (by omega)
    (by decide) (by decide) rfl (shl2 (by omega))))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + 4 * k)) at_61a (by omega)
    (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))
  have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.mv at_61c (by omega) (by decide) (by decide) rfl))
  have S5 := S4.trans (load32 g (q := pos C.m C.a + 4 * k) at_61e at_622 at_626 at_628 at_62c at_630 at_632
    at_636 at_63a at_63c (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by rw [MerkleRec.addZ]) (by rw [BitVec.ofNat_add (pos C.m C.a + 4 * k)] <;> rfl)
    (by rw [BitVec.ofNat_add (pos C.m C.a + 4 * k)] <;> rfl) (by rw [BitVec.ofNat_add (pos C.m C.a + 4 * k)] <;> rfl)
    (by omega) (by omega) hM)
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (k + 1)) at_640 (by omega)
    (by decide) (by decide) rfl (by rw [BitVec.ofNat_add]; rfl)))
  have ul : ∀ x, readLE C.m x 4 < 2 ^ 64 := fun x => by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m x; unfold u32At at this; omega
  by_cases hl : count ≤ k + 1
  · -- the last entry: label 66
    have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.brT (T := 0x17fa) at_644 (by omega) (by decide) rfl rfl
      (by rw [tk_geu] <;> first | omega | simpa using hl) (by decide)))
    have fk : F65 C.m (pos C.m C.a) (scope C.m C.a) count () k =
        if scope C.m C.a < u32At C.m (pos C.m C.a + 4 * k) then .error Status.OFFSET_PAST_SCOPE else .ok () := by
      unfold F65; rw [if_neg (by omega)]
    by_cases h214 : scope C.m C.a < u32At C.m (pos C.m C.a + 4 * k)
    · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18f8) at_67a (by omega) (by decide) rfl rfl
        (by rw [tk_ltu scl (ul _)] <;> first | omega | simpa [u32At] using h214) (by decide)))
      have hd : step65Exit C count k = .refuse Status.OFFSET_PAST_SCOPE := by
        unfold step65Exit
        rw [fk, if_pos h214]
      exact step65_retarget hd ((S8.trans (r214 (by unfold KP keep; wkr) hM)).le (by omega))
    · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brF at_67a (by omega) (by decide) rfl rfl
        (by rw [tk_ltu scl (ul _)] <;> first | omega | simpa [u32At] using h214)))
      have hd : step65Exit C count k = .done := by
        unfold step65Exit
        rw [fk, if_neg h214]
        exact if_pos hl
      exact step65_retarget hd
        ((S8.mono (fun _ _ h => h) (fun _ h => h) (by unfold Step65Exit.regs VT keep; wkr) (fun _ h => h)).le (by omega))
  · have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.brF at_644 (by omega) (by decide) rfl rfl
      (by rw [tk_geu] <;> first | omega | simpa using hl)))
    have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.slli (val := ofN (4 * (k + 1))) at_648 (by omega)
      (by decide) (by decide) rfl (shl2 (by omega))))
    have S9 := RunC.snoc S8 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + 4 * (k + 1))) at_64c
      (by omega) (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))
    have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.mv at_64e (by omega) (by decide) (by decide) rfl))
    have S11 := S10.trans (load32 g (q := pos C.m C.a + 4 * (k + 1)) at_650 at_654 at_658 at_65a at_65e at_662
      at_664 at_668 at_66c at_66e (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by rw [MerkleRec.addZ]) (by rw [BitVec.ofNat_add (pos C.m C.a + 4 * (k + 1))] <;> rfl)
      (by rw [BitVec.ofNat_add (pos C.m C.a + 4 * (k + 1))] <;> rfl)
      (by rw [BitVec.ofNat_add (pos C.m C.a + 4 * (k + 1))] <;> rfl)
      (by omega) (by omega) hM)
    have fk : F65 C.m (pos C.m C.a) (scope C.m C.a) count () k =
        if u32At C.m (pos C.m C.a + 4 * (k + 1)) < u32At C.m (pos C.m C.a + 4 * k)
        then .error Status.OFFSET_UNORDERED else .ok () := by
      unfold F65; rw [if_pos (by omega)]
    by_cases h215 : u32At C.m (pos C.m C.a + 4 * (k + 1)) < u32At C.m (pos C.m C.a + 4 * k)
    · have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brT (T := 0x18fc) at_672 (by omega) (by decide) rfl
        rfl (by rw [tk_ltu] <;> first | exact ul _ | simpa [u32At] using h215) (by decide)))
      have hd : step65Exit C count k = .refuse Status.OFFSET_UNORDERED := by
        unfold step65Exit
        rw [fk, if_pos h215]
      exact step65_retarget hd ((S12.trans (r215 (by unfold KP keep; wkr) hM)).le (by omega))
    · have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brF at_672 (by omega) (by decide) rfl rfl
        (by rw [tk_ltu] <;> first | exact ul _ | simpa [u32At] using h215)))
      have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.mv at_676 (by omega) (by decide) (by decide) rfl))
      have S14 := RunC.snoc S13 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1792) at_678 (by omega) (by decide)
        (by decide)))
      have hd : step65Exit C count k = .next := by
        unfold step65Exit
        rw [fk, if_neg h215]
        exact if_neg hl
      exact step65_retarget hd
        ((S14.mono (fun _ _ h => h) (fun _ h => h) (by unfold Step65Exit.regs VK keep; wkr) (fun _ h => h)).le (by omega))

extract_lists step65_u as step65_acc

theorem enter65_u {C : Call} (g : Good C) (count : Nat) :
    RunCU C 0x1790 (VT C count) (ME C) 0x1792 (VK C count 0) (ME C) 1 := by
  have sp := span_ge
  have S := RunC.f1 (C := C) (ssz_encode_value.E.li (R := VT C count) (M := ME C) (imm := ofN 0) at_610
    (by omega) (by decide) (by decide))
  exact S.mono (fun _ _ h => h) (fun _ h => h) (by unfold VK keep; wkr) (fun _ h => h)

extract_lists enter65_u as enter65_acc

theorem exit65_u {C : Call} (g : Good C) (count : Nat) (cl : count < 2 ^ 62) :
    RunCU C 0x1792 (VK C count count) (ME C) 0x17fe (VT C count) (ME C) 1 := by
  have sp := span_ge
  have S := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := VK C count count) (M := ME C) (T := 0x17fe) at_612
    (by omega) (by decide) rfl rfl (by rw [tk_geu] <;> first | omega | simp) (by decide))
  exact S.mono (fun _ _ h => h) (fun _ h => h) (by unfold VT keep; wkr) (fun _ h => h)

extract_lists exit65_u as exit65_acc

end Ssz.RISCV64.ssz_decode_value.PathE
