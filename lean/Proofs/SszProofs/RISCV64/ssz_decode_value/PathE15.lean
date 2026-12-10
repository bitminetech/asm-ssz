import SszProofs.RISCV64.ssz_decode_value.PathE14

/-! Group E, **label 67** (0x1bbe → 0x1be4): `WRITE_PARTREF (next, count)`, `cursor.pos := t +
4·count`, the table address `t` to `72(sp)`, `s6 := 0`. The walk state is `nestedStart`
(`nst`). Also the loop state names of loop 68 (`W68`, `M68`, `g68`) and the facts of the
offsets that `checkOffsets` gives (`chk_at`, `start_le_stop`). -/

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
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall nestedStep nestedStart nestedStop)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk state before the first nested entry. -/
def nst (C : Call) (count : Nat) : DState := nestedStart (rA C) (bA C) (stA C) count

/-- The step of loop 68. -/
def g68 (C : Call) (count : Nat) : DState → Nat → Except Nat DState :=
  nestedStep C.m (childOf C) (nd C).element (pos C.m C.a) (scope C.m C.a) count

/-- The view at 0x1be4 (loop 68) after `k` entries: s6 the entry index. -/
def W68 (C : Call) (count k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN k), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN count)])

/-- The frame word of loop 68: the table address at `72(sp)`. -/
def L68 (C : Call) : List (Nat × Addr) := [(72, ofN (pos C.m C.a))]

/-- The memory at 0x1be4. -/
def M68 (C : Call) (st : DState) (mem : Memory) : Prop := Frm C mem ∧ CurF C st mem ∧ LocW C (L68 C) mem

theorem nst_writes (C : Call) (count : Nat) :
    (nst C count).writes = [(rA C, partRefBytes ((stA C).next - bA C) count)] := by
  unfold nst nestedStart; simp only [DState.store, stA_writes, List.nil_append]; rfl

theorem stApr_writes (C : Call) (count : Nat) :
    ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) count)).writes =
      [(rA C, partRefBytes ((stA C).next - bA C) count)] := by
  simp only [DState.store, stA_writes, List.nil_append]; rfl

theorem tabV_eq {C : Call} {count : Nat} (h : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .ok ()) :
    tabV C count = (List.range count).foldlM (g68 C count) (nst C count) := tabV_ok h

/-- Each step of `checkOffsets` accepts. -/
theorem chk_at {m : Crypto.Baseline.Memory} {t scope count k : Nat}
    (h : checkOffsets m t scope count = .ok ()) (hk : k < count) : F65 m t scope count () k = .ok () := by
  rw [chk_eq] at h
  obtain ⟨rest, hr⟩ := Ssz.Proofs.Reference.CallSite.DecodeRel.range_split k count hk
  rw [hr, List.foldlM_append] at h
  cases hp : (List.range k).foldlM (F65 m t scope count) () with
  | error c => rw [hp] at h; cases h
  | ok u =>
    rw [hp] at h
    change (F65 m t scope count () k >>= fun s => List.foldlM (F65 m t scope count) s rest) = _ at h
    cases h2 : F65 m t scope count () k with
    | error c => rw [h2] at h; cases h
    | ok v => rfl

/-- Entry `k` starts at or before it stops. -/
theorem start_le_stop {m : Crypto.Baseline.Memory} {t scope count k : Nat}
    (h : checkOffsets m t scope count = .ok ()) (hk : k < count) :
    u32At m (t + 4 * k) ≤ nestedStop m t scope count k := by
  have h1 := chk_at h hk
  unfold F65 at h1
  unfold nestedStop
  split at h1
  · rw [if_pos (by assumption)]
    split at h1
    · cases h1
    · omega
  · rw [if_neg (by assumption)]
    split at h1
    · cases h1
    · omega

section
variable {C : Call} (g : Good C)
include g

/-- 0x1bd6 → 0x1be4: `cursor.pos`, `72(sp)`, `s6 := 0`. -/
theorem tail67 (hP : PartW C) {count : Nat} (cl : count < 2 ^ 62) :
    RunC C 0x1bd6 (VT C count)
      (fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) count)) mem)
      0x1be4 (W68 C count 0) (M68 C (nst C count)) 5 := by
  have sp := span_ge
  have hW0 : WalkStoresIn C.m C.a ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) count)) :=
    wsPR g hP _ _ (stApr_writes C count)
  have hW1 : WalkStoresIn C.m C.a (nst C count) := wsPR g hP _ _ (nst_writes C count)
  have T1 := RunC.f1 (C := C) (ssz_encode_value.E.slli (R := VT C count)
    (M := fun mem => Frm C mem ∧ Cur C ((stA C).store (partRefWrite (rA C) (stA C).next (bA C) count)) mem)
    (val := ofN (4 * count)) at_696 (by omega) (by decide) (by decide) rfl (shl2 (by omega)))
  have T2 := RunC.snoc T1 (RunC.f1 (ssz_encode_value.E.add (val := ofN (pos C.m C.a + 4 * count)) at_69a (by omega)
    (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))
  have T3 := RunC.snoc T2 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C (nst C count) mem) at_69c (by omega) (by decide) rfl rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curWr (k := 0) (by decide))
    (fun mem H => by
      rw [MerkleRec.addZ]
      obtain ⟨cu, -⟩ := CurF.posStore g ⟨H.2, sinOf g hW0⟩ (pos C.m C.a + 4 * count)
      refine ⟨Frm.posStore g H.1 _, Cur.congr cu ?_ rfl (fun _ => rfl), sinOf g hW1⟩
      show (stA C).pos + 4 * count = pos C.m C.a + 4 * count
      rw [stA_pos]))
    (by have := g.qCur (k := 0) (by decide) true; simpa using this))
  have T4 := RunC.snoc T3 (RunC.f2 (ssz_encode_value.E.sd (M' := M68 C (nst C count)) at_6a0 (by omega) (by decide)
    rfl rfl (g.slotAl (k := 72) (by decide) (by decide)) (g.slotW (k := 72) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 72) (by decide) (by decide) _, CurF.locStore g H.2 (j := 72) (by decide) _,
      LocW.ofStore g (l := []) (fun _ h => by simp at h) (fun _ h => by simp at h) (j := 72) (by decide)
        (fun _ h => by simp at h) _⟩))
    (g.qSlot (k := 72) (by decide) .double (by decide) true))
  have T5 := RunC.snoc T4 (RunC.f1 (ssz_encode_value.E.li at_6a2 (by omega) (by decide) (by decide)))
  exact T5.mono (fun _ _ h => h) (fun _ h => h) (by unfold W68 keep; wkrF) (fun _ h => h)

/-- **Label 67** (0x1bbe → 0x1be4). -/
theorem pre67 (hP : PartW C) {count : Nat} (cl : count < 2 ^ 62) :
    RunC C 0x1bbe (VT C count) (ME C) 0x1be4 (W68 C count 0) (M68 C (nst C count)) 12 := by
  have sp := span_ge
  have hM : ∀ mem, ME C mem → Frm C mem := fun _ h => h.1
  have S1 := ldCur g (R := VT C count) (M := ME C) (k := 8) (val := ofN (stA C).next) at_67e (by omega) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (fun mem h => h.2.next)
  have S2 := RunC.snoc S1 (ldCtx g (k := 16) at_682 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have cw : u64At C.m (C.a.ctx + 16) = ctxWrite C.m C.a.ctx := ctxWrite_eq C
  have cwl : ctxWrite C.m C.a.ctx < 2 ^ 64 := by rw [← cw]; exact MerkleRec.u64_lt _ _
  have T := tail67 g hP cl
  rcases g.ctxW01 with h0 | h1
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
  · have hw : writes C.m C.a = true := g.writes_iff.mpr h1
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

end Ssz.RISCV64.ssz_decode_value.PathE
