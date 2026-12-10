import SszProofs.RISCV64.ssz_decode_value.PathE7

/-! Group E, label 55 (`E55`): `WRITE_PARTREF (next, 0)` and `j 288`, from the write facts
of the `PartRef` at label 30 (`PartW`). -/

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

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The write facts of the `PartRef` at label 30: aligned, 16 bytes of the value region,
and the part start at or above the offset base. -/
def PartW (C : Call) : Prop :=
  writes C.m C.a = true → rA C % 8 = 0 ∧ rA C + 16 ≤ 2 ^ 64 ∧ (∀ k < 16, VR C (ofN (rA C + k))) ∧
    bA C ≤ (stA C).next ∧ (stA C).next < 2 ^ 64

section
variable {C : Call} (g : Good C)
include g

theorem wr8 (hw : writes C.m C.a = true) {r : Nat} (hreg : ∀ k < 16, VR C (ofN (r + k))) {j : Nat} (hj : j + 8 ≤ 16) :
    ∀ i < 8, writable C.m C.a (ofN r + ofN j + ofN i) := fun i hi => by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]; exact wOf hw (hreg (j + i) (by omega))

/-- The two stores of `WRITE_PARTREF` at `s4` (0(s4), 8(s4)) as one run piece: their
alignment, permission and footprint. -/
theorem prAcc (hw : writes C.m C.a = true) {r : Nat} (r8 : r % 8 = 0) (hr : r + 16 ≤ 2 ^ 64)
    (hreg : ∀ k < 16, VR C (ofN (r + k))) {j : Nat} (hj : j + 8 ≤ 16) (j8 : j % 8 = 0) :
    (ofN r + ofN j).toNat % 8 = 0 ∧ C.e.cpu.mem.canWrite (ofN r + ofN j) 8 = true ∧
      Q C (.write (ofN r + ofN j) .double) := by
  have hX := wr8 g hw hreg hj
  refine ⟨by rw [← BitVec.ofNat_add, toNat_ofN_small (by omega)]; omega,
    Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (hX i hi)).2,
    Footprint.ok_write _ _ fun i hi _ _ => hX i (by simpa [Width.bytes] using hi)⟩

theorem e55 (hP : PartW C) : E55 C := by
  have sp := span_ge
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have S1 := ldCur g (R := VE C) (M := ME C) (k := 8) (val := ofN (stA C).next) at_546 (by omega) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (fun mem h => h.2.next)
  have S2 := RunC.snoc S1 (ldCtx g (k := 16) at_54a (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have cw : u64At C.m (C.a.ctx + 16) = ctxWrite C.m C.a.ctx := ctxWrite_eq C
  have cl : ctxWrite C.m C.a.ctx < 2 ^ 64 := by rw [← cw]; exact MerkleRec.u64_lt _ _
  rcases g.ctxW01 with h0 | h1
  · have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, h0] at e; exact absurd e (by decide)
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1a9e) (vy := ofN 0) at_54e (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cl (by decide)] <;> first | omega | simpa using h0) (by decide))))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_55e (by omega) (by decide) (by decide)))
    refine (S4.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_).le (by omega)
    · unfold viewOk keep; wkr
    · intro mem ⟨F, cu⟩; exact ⟨F, Cur.measure cu hw _⟩
  · have hw : writes C.m C.a = true := g.writes_iff.mpr h1
    obtain ⟨r8, hr, hreg, hbc, hc⟩ := hP hw
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_54e (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cl (by decide)] <;> first | omega | simp [h1]))))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.sub at_552 (by omega) (by decide) (by decide) rfl rfl rfl))
    obtain ⟨a0, w0, q0⟩ := prAcc g hw r8 hr hreg (j := 0) (by decide) (by decide)
    obtain ⟨a8, w8, q8⟩ := prAcc g hw r8 hr hreg (j := 8) (by decide) (by decide)
    have S5 := RunC.snoc S4 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => ∃ mem0, ME C mem0 ∧ mem = mem0.write64 (ofN (rA C) + 0x0) (ofN (stA C).next - ofN (bA C)))
      at_556 (by omega) (by decide) rfl rfl a0 w0 (fun mem h => ⟨mem, h, rfl⟩)) q0)
    have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.sdZ
      (M' := fun mem => Frm C mem ∧ Cur C (st55 C) mem)
      at_55a (by omega) (by decide) rfl a8 w8 (fun mem h => by
        obtain ⟨mem0, ⟨F, cu⟩, rfl⟩ := h
        exact prStore g F cu hw (n := 0) hr hreg hbc hc (by decide))) q8)
    have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_55e (by omega) (by decide) (by decide)))
    refine S7.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
    unfold viewOk keep; wkr

end

end Ssz.RISCV64.ssz_decode_value.PathE
