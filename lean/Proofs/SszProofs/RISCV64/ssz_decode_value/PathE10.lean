import SszProofs.RISCV64.ssz_decode_value.PathE9

/-! Group E, labels 64 to 66 (0x1b50 → 0x1bbe): the offset checks of the table (`checkOffsets`:
`OFFSET_UNORDERED` 215, `OFFSET_PAST_SCOPE` 214), a loop over the entries. The rest is the
continuation `E67` (label 67: `WRITE_PARTREF`, `cursor.pos`, loop 68 with its calls). -/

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

/-- The step of `checkOffsets`. -/
def F65 (m : Crypto.Baseline.Memory) (t scope count : Nat) : Unit → Nat → Except Nat Unit := fun _ k =>
  if k + 1 < count then
    if u32At m (t + 4 * (k + 1)) < u32At m (t + 4 * k) then .error Status.OFFSET_UNORDERED else .ok ()
  else if scope < u32At m (t + 4 * k) then .error Status.OFFSET_PAST_SCOPE else .ok ()

theorem chk_eq (m : Crypto.Baseline.Memory) (t scope count : Nat) :
    checkOffsets m t scope count = (List.range count).foldlM (F65 m t scope count) () := rfl

theorem fold_succ (F : Unit → Nat → Except Nat Unit) (k : Nat) (h : (List.range k).foldlM F () = .ok ())
    (h2 : F () k = .ok ()) : (List.range (k + 1)).foldlM F () = .ok () := by
  rw [List.range_succ, List.foldlM_append, h]
  show List.foldlM F () [k] = _
  show (F () k >>= fun s => List.foldlM F s []) = _
  rw [h2]; rfl

theorem fold_err (F : Unit → Nat → Except Nat Unit) {k n c : Nat} (hk : k < n)
    (h : (List.range k).foldlM F () = .ok ()) (h2 : F () k = .error c) : (List.range n).foldlM F () = .error c := by
  obtain ⟨rest, hr⟩ := Ssz.Proofs.Reference.CallSite.DecodeRel.range_split k n hk
  rw [hr, List.foldlM_append, h]
  show List.foldlM F () (k :: rest) = _
  show (F () k >>= fun s => List.foldlM F s rest) = _
  rw [h2]; rfl

/-- The view in loop 65: t1 the entry index. -/
def VK (C : Call) (count k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN count), (7, ofN (pos C.m C.a)), (6, ofN k)])

/-- **Label 67** (0x1bbe): after the checks. -/
def E67 (C : Call) : Prop :=
  ∀ count, (en C).sszSize = 0 → varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok count →
    count < 2 ^ 62 → checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .ok () →
    OutcomeP C 0x1bbe (VT C count) (ME C) (tabV C count) (kL C - 2 ^ 70)

theorem tab_fit {m : Crypto.Baseline.Memory} {n : TypeNode} {scope e t count : Nat}
    (h : varTable m n scope e t = .ok count) : t + 4 * count ≤ e := by
  unfold varTable at h
  simp only at h
  split_ifs at h <;> (try cases h) <;> omega

theorem tabV_ok {C : Call} {count : Nat} (h : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .ok ()) :
    tabV C count = (List.range count).foldlM (nestedStep C.m (childOf C) (nd C).element (pos C.m C.a) (scope C.m C.a)
      count) (nestedStart (rA C) (bA C) (stA C) count) := by
  unfold tabV; rw [h]

theorem tabV_err {C : Call} {count c : Nat} (h : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .error c) :
    tabV C count = .error c := by
  unfold tabV; rw [h]

section
variable {C : Call} (g : Good C)
include g

theorem Good.kL70E : 2 ^ 71 ≤ kL C := by
  unfold kL bodyBudget stepBound stepsFor
  have : 2 ^ 72 ≤ 2 ^ (72 * (rank C.m C.a + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Loop 65 from entry `k` (`j` entries left). -/
theorem chkLoop (H67 : E67 C) {count : Nat} (hes : (en C).sszSize = 0)
    (vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok count) (cl : count < 2 ^ 62) :
    ∀ j k, k + j = count → (List.range k).foldlM (F65 C.m (pos C.m C.a) (scope C.m C.a) count) () = .ok () →
      OutcomeP C 0x1b52 (VK C count k) (ME C) (tabV C count) (40 * j + 10 + (kL C - 2 ^ 70)) := by
  have sp := span_ge
  have hk70 := Good.kL70E g
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have tf := tab_fit vt
  obtain ⟨hpe, he63, hlt⟩ := Good.encFitE g
  have scl : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  intro j
  induction j with
  | zero =>
    intro k hk hp
    simp only [Nat.add_zero] at hk; subst hk
    have S1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := VK C k k) (M := ME C) (T := 0x1bbe) at_612 (by omega)
      (by decide) rfl rfl (by rw [tk_geu] <;> first | omega | simp) (by decide))
    have hc : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) k = .ok () := by rw [chk_eq]; exact hp
    have H := H67 k hes vt cl hc
    refine (OutcomeP.preE S1 (H.monoE ?_ (fun _ h => h))).leE (by omega)
    unfold VT keep; wkr
  | succ j ih =>
    intro k hk hp
    have kc : k < count := by omega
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
      have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1bba) at_644 (by omega) (by decide) rfl rfl
        (by rw [tk_geu] <;> first | omega | simpa using hl) (by decide)))
      have fk : F65 C.m (pos C.m C.a) (scope C.m C.a) count () k =
          if scope C.m C.a < u32At C.m (pos C.m C.a + 4 * k) then .error Status.OFFSET_PAST_SCOPE else .ok () := by
        unfold F65; rw [if_neg (by omega)]
      by_cases h214 : scope C.m C.a < u32At C.m (pos C.m C.a + 4 * k)
      · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cb8) at_67a (by omega) (by decide) rfl rfl
          (by rw [tk_ltu scl (ul _)] <;> first | omega | simpa [u32At] using h214) (by decide)))
        have hc : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .error Status.OFFSET_PAST_SCOPE := by
          rw [chk_eq]; exact fold_err _ kc hp (by rw [fk, if_pos h214])
        exact OutcomeP.ofC <| out_err (tabV_err hc) (by decide) ((S8.trans (r214 (by unfold KP keep; wkr) hM)).le (by omega))
      · have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.brF at_67a (by omega) (by decide) rfl rfl
          (by rw [tk_ltu scl (ul _)] <;> first | omega | simpa [u32At] using h214)))
        have hc : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .ok () := by
          rw [chk_eq, show List.range count = List.range (k + 1) by rw [show count = k + 1 by omega]]
          exact fold_succ _ k hp (by rw [fk, if_neg h214])
        have H := H67 count hes vt cl hc
        refine (OutcomeP.preE S8 (H.monoE ?_ (fun _ h => h))).leE (by omega)
        unfold VT keep; wkr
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
      · have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1cbc) at_672 (by omega) (by decide) rfl
          rfl (by rw [tk_ltu] <;> first | exact ul _ | simpa [u32At] using h215) (by decide)))
        have hc : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .error Status.OFFSET_UNORDERED := by
          rw [chk_eq]; exact fold_err _ kc hp (by rw [fk, if_pos h215])
        exact OutcomeP.ofC <| out_err (tabV_err hc) (by decide) ((S12.trans (r215 (by unfold KP keep; wkr) hM)).le (by omega))
      · have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.brF at_672 (by omega) (by decide) rfl rfl
          (by rw [tk_ltu] <;> first | exact ul _ | simpa [u32At] using h215)))
        have S13 := RunC.snoc S12 (RunC.f1 (ssz_encode_value.E.mv at_676 (by omega) (by decide) (by decide) rfl))
        have S14 := RunC.snoc S13 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1b52) at_678 (by omega) (by decide)
          (by decide)))
        have hp' := fold_succ _ k hp (by rw [fk, if_neg h215])
        have H := ih (k + 1) (by omega) hp'
        refine (OutcomeP.preE S14 (H.monoE ?_ (fun _ h => h))).leE (by omega)
        unfold VK keep; wkr

/-- **`ETab` from `E67`.** -/
theorem eTab (H67 : E67 C) : ETab C := by
  intro count hes _ vt cl
  have sp := span_ge
  have hk70 := Good.kL70E g
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := VT C count) (M := ME C) (imm := ofN 0) at_610 (by omega)
    (by decide) (by decide))
  have L := chkLoop g H67 hes vt cl count 0 (by omega) rfl
  refine (OutcomeP.preE S1 (L.monoE ?_ (fun _ h => h))).leE (by omega)
  unfold VK keep; wkr

end

end Ssz.RISCV64.ssz_decode_value.PathE
