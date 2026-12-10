import SszProofs.RISCV64.ssz_decode_value.PubGEb5

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C : Call} (g : Good C)
include g

theorem pre67_u (hP : PartW C) {count : Nat} (cl : count < 2 ^ 62) :
    RunCU C 0x1bbe (VT C count) (ME C) 0x1be4 (W68 C count 0) (M68 C (nst C count)) 12 := by
  have sp := span_ge
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have S1 := ldCurX g (R := VT C count) (M := ME C) (k := 8) (val := ofN (stA C).next) at_67e (by omega) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (fun mem h => h.2.next)
  have S2 := RunC.snoc S1 (ldCtxX g (k := 16) at_682 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have cw : u64At C.m (C.a.ctx + 16) = ctxWrite C.m C.a.ctx := ctxWrite_eq C
  have cwl : ctxWrite C.m C.a.ctx < 2 ^ 64 := by rw [← cw]; exact MerkleRec.u64_lt _ _
  have T := tail67 g hP cl
  by_cases h0 : ctxWrite C.m C.a.ctx = 0
  · have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, h0] at e; exact absurd e (by decide)
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1bd6) (vy := ofN 0) at_686 (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cwl (by decide)] <;> first | omega | simpa using h0) (by decide))))
    have S3' := S3.mono (R0 := VT C count) (fun _ _ h => h) (fun _ h => h) (by unfold VT keep; wkrF)
      (M0 := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) count)) mem)
      (fun mem ⟨F, cu⟩ => ⟨F, Cur.measure cu hw _⟩)
    exact (S3'.trans T).le (by omega)
  · have h1 : ctxWrite C.m C.a.ctx = 1 := g.ctxW01.resolve_left h0
    have hw : writes C.m C.a = true := g.writes_iff.mpr h1
    obtain ⟨r8, hr, hreg, hbc, hc⟩ := hP hw
    have S3 := RunC.snoc S2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vy := ofN 0) at_686 (by omega)
      (by decide) rfl rfl (by rw [cw, tk_eq cwl (by decide)] <;> first | omega | simp [h1]))))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.sub at_68a (by omega) (by decide) (by decide) rfl rfl rfl))
    obtain ⟨a0, w0, q0⟩ := prAcc g hw r8 hr hreg (j := 0) (by decide) (by decide)
    obtain ⟨a8, w8, q8⟩ := prAcc g hw r8 hr hreg (j := 8) (by decide) (by decide)
    have S5 := RunC.snoc S4 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => ∃ mem0, ME C mem0 ∧ mem = mem0.write64 (ofN (rA C) + 0x0) (ofN (stA C).next - ofN (bA C)))
      at_68e (by omega) (by decide) rfl rfl a0 w0 (fun mem h => ⟨mem, h, rfl⟩)) q0)
    have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) count)) mem)
      at_692 (by omega) (by decide) rfl rfl a8 w8 (fun mem h => by
        obtain ⟨mem0, ⟨F, cu⟩, rfl⟩ := h
        exact prStore g F cu hw hr hreg hbc hc (by omega))) q8)
    have S6' := S6.mono (R0 := VT C count) (fun _ _ h => h) (fun _ h => h) (by unfold VT keep; wkrF) (fun _ h => h)
    exact (S6'.trans T).le (by omega)


end

extract_lists pre67_u as pre67_acc

end Ssz.RISCV64.ssz_decode_value.PathE

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.DecodeAgree (EncSame)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

theorem pair_pre67 (gp : GoodPair C₁ C₂) (hP₁ : PartW C₁) (hP₂ : PartW C₂) {count : Nat} (cl : count < 2 ^ 62) :
    RunPair C₁ C₂ 0x1bbe (VT C₁ count) (VT C₂ count) (ME C₁) (ME C₂) 0x1be4 (W68 C₁ count 0) (W68 C₂ count 0)
      (M68 C₁ (nst C₁ count)) (M68 C₂ (nst C₁ count)) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have hw := Agree2.ctxWrite g₁ h
  rw [Agree2.ctx h] at hw
  have r₁ := pre67_acc g₁ hP₁ cl
  have r₂ := pre67_acc g₂ hP₂ cl
  have eqA : pre67_acc_A (C := C₂) = pre67_acc_A (C := C₁) := by
    unfold pre67_acc_A
    simp only [h.base, Agree2.sp1 h, Agree2.cur h, Agree2.ctx h, hw, Agree2.rA g₁ h]
  rw [eqA, nst_same gp] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem e67Pair (gp : GoodPair C₁ C₂) (h30 : Is30 C₁)
    (hs : (nd C₁).kind = kindVector ∨ (nd C₁).kind = kindList) (hP₁ : PartW C₁) (hP₂ : PartW C₂) :
    E67Pair C₁ C₂ := by
  intro count hes vt cl hc
  have ws₁ := wsPR gp.g₁ hP₁ _ _ (nst_writes C₁ count)
  have ws₂ := wsPR gp.g₂ hP₂ _ _ (nst_writes C₂ count)
  have hnst := nst_same gp count
  rw [hnst] at ws₂
  have O := loop68Pair gp h30 hs hes cl vt ((varTable_same gp).trans vt) hc
    ((checkOffsets_same gp (tab_fit vt)).trans hc) count 0 (nst C₁ count) (by omega) rfl (by rw [hnst]; rfl)
    ws₁ ws₂
  exact OutcomePair.preB (pair_pre67 gp hP₁ hP₂ cl) O

end

end Ssz.RISCV64.ssz_decode_value.Pub
