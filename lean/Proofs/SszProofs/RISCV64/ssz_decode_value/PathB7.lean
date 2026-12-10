import SszProofs.RISCV64.ssz_decode_value.PathB6

/-! Group B, `BitList` after the checks (0x1768..0x17d8): `cursor.pos`, the data size,
`WRITE_PARTREF (next, bits)`, `COPY_IN`, and the skip of the bit clear when `d = 0`. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/- Memory reads stay folded: a failing definitional check must not evaluate them. -/
attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

/-- At 0x1790 (`COPY_IN`) and after it. -/
def VB2 (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(7, ofN (sB C).pos), (22, ofN (dB C)), (25, ofN (dataB C)), (26, ofN (sB C).next)])

/-- At 0x1780: `s9 = data`, `s10 = next`, `a6 = ctx.write`. -/
def bV1 (C : Call) : Regs :=
  Function.update (Function.update (Function.update (Function.update (bW8 C) 25 (some (ofN (bitsB C + 7)))) 25
    (some (ofN (dataB C)))) 26 (some (ofN (sB C).next))) 16 (some (ofN (ctxWrite C.m C.a.ctx)))

/-- The walk state after `cursor.pos` moves (`BitList`). -/
def bsP (C : Call) : DState := ⟨(sB C).pos + scope C.m C.a, (sB C).next, (sB C).writes⟩

/-- The walk state after `WRITE_PARTREF`. -/
def bs1 (C : Call) : DState :=
  (⟨(sB C).pos + scope C.m C.a, (sB C).next, (sB C).writes⟩ : DState).store
    (partRefWrite (rA C) (sB C).next (bA C) (bitsB C))

/-- The state after the copy. -/
def bsC (C : Call) : DState := (bs1 C).store ((sB C).next, bytesAt C.m (sB C).pos (dataB C))

/-- The cleared last byte. -/
def clrB (C : Call) : UInt8 :=
  byteAt C.m ((sB C).pos + dataB C - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat (dB C))

/-- The state after the delimiter bit. -/
def bsT (C : Call) : DState :=
  if dB C = 0 then bsC C else (bsC C).store ((sB C).next + dataB C - 1, ⟨#[clrB C]⟩)

/-- The accepted `BitList` state. -/
def bsF (C : Call) : DState := { bsT C with next := (sB C).next + roundUp8 (dataB C) }

section
variable {C : Call} (g : Good C)
include g

/-- 0x1768..0x1780: LIMIT passed, `cursor.pos` moves, the data size, `s10 := next`, `a6 := ctx.write`. -/
theorem blsMidA (hS : scope C.m C.a < 2 ^ 57) (hL : ¬(nd C).length < bitsB C) :
    RunC C 0x1768 (bW8 C) (MA C) 0x1780
      (bV1 C)
      (fun mem => Frm C mem ∧ Cur C (bsP C) mem) 6 := by
  have hsp := span_ge
  have hb := bitsLt g hS
  have M1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := bW8 C) (M := MA C)
    (vx := ofN (nd C).length) (vy := ofN (bitsB C)) at_228 (by omega) (by decide) rfl rfl
    (by rw [tk_ltu g.lengthLt (by omega)]; simp [hL]))
  have M2 := RunC.snoc M1 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ Cur C (bsP C) mem)
    (vb := cur C) (vr := ofN ((sB C).pos + scope C.m C.a)) at_22c (by omega) (by decide)
    rfl rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curWr (k := 0) (by decide))
    (fun mem h => g.posStore (st := sB C) h.1 h.2 (nows _ (sB_writes C)) _))
    (by have := g.qCur (k := 0) (by decide) true; simpa using this))
  have M3 := RunC.snoc M2 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (bitsB C)) (val := ofN (bitsB C + 7)) at_230
    (by omega) (by decide) (by decide) rfl (addN _ 7)))
  have M4 := RunC.snoc M3 (RunC.f1 (ssz_encode_value.E.srli (vx := ofN (bitsB C + 7)) (val := ofN (dataB C)) at_234
    (by omega) (by decide) (by decide) rfl (shr3 (by omega))))
  have M5 := RunC.snoc M4 (RunC.f2 (ssz_encode_value.E.ld (vb := cur C) (val := ofN (sB C).next) at_238 (by omega)
    (by decide) (by decide) rfl (g.curAl (k := 8) (by decide) (by decide))
    (g.curR (k := 8) (by decide)) (fun mem h => h.2.next))
    (by have := g.qCur (k := 8) (by decide) false; simpa using this))
  exact RunC.snoc M5 (RunC.f2 (ssz_encode_value.E.ld (vb := ofN C.a.ctx) (val := ofN (ctxWrite C.m C.a.ctx))
    at_23c (by omega) (by decide) (by decide) rfl
    (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide))) (fun mem h => g.wrRd h.1))
    (g.roQ (g.ctxRO (k := 16) (by decide))))

theorem blsMidM (hw : writes C.m C.a = false) :
    RunC C 0x1780
      (bV1 C)
      (fun mem => Frm C mem ∧ Cur C (bsP C) mem) 0x1790 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bs1 C) mem) 1 := by
  have hsp := span_ge
  have w0 : ctxWrite C.m C.a.ctx = 0 := by
    rcases g.ctxW01 with h | h
    · exact h
    · rw [← g.writes_iff] at h; rw [hw] at h; cases h
  have M7 := RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (bV1 C) 0 (some 0))
    (M := fun mem => Frm C mem ∧ Cur C (bsP C) mem) (T := 0x1790)
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) at_240 (by omega) (by decide) rfl rfl
    (by rw [w0]; decide) (pcAdd (k := 0x10) rfl)))
  refine M7.mono (fun _ _ h => h) (fun _ h => h) (by unfold VB2 keep; wkrB) ?_
  intro mem ⟨F, cu⟩
  have ep : (bs1 C).pos = (bsP C).pos := store_pos _ _
  have en : (bs1 C).next = (bsP C).next := store_next _ _
  exact ⟨F, cu.measure hw ep en⟩

theorem blsMidW (hS : scope C.m C.a < 2 ^ 57) (hw : writes C.m C.a = true) (hal : rA C % 8 = 0)
    (hbc : bA C ≤ (sB C).next) (hc : (sB C).next < 2 ^ 64) (hr : rA C + 16 ≤ 2 ^ 64)
    (hX : ∀ i < 16, VR C (ofN (rA C + i))) :
    RunC C 0x1780
      (bV1 C)
      (fun mem => Frm C mem ∧ Cur C (bsP C) mem) 0x1790 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bs1 C) mem) 4 := by
  have hsp := span_ge
  have hb := bitsLt g hS
  have w1 : ctxWrite C.m C.a.ctx = 1 := g.writes_iff.mp hw
  have M7 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brF
    (R := Function.update (bV1 C) 0 (some 0)) (M := fun mem => Frm C mem ∧ Cur C (bsP C) mem)
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) at_240 (by omega) (by decide) rfl rfl
    (by rw [w1]; decide)))).mono (fun _ _ h => h) (fun _ h => h) (upd_keep (R := bV1 C) rfl) (fun _ h => h)
  have M8 := RunC.snoc M7 (RunC.f1 (ssz_encode_value.E.sub (vx := ofN (sB C).next) (vy := ofN (bA C))
    (val := ofN (sB C).next - ofN (bA C)) at_244 (by omega) (by decide) (by decide) rfl
    rfl rfl))
  have hr8 : (ofN (rA C) + 0x0 : Addr).toNat % 8 = 0 := by rw [add0, toNat_ofN_small (by omega)]; exact hal
  have hcw : ∀ k, k + 8 ≤ 16 → C.e.cpu.mem.canWrite (ofN (rA C) + ofN k) 8 = true := fun k hk =>
    Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (by
      rw [addN, addN]; exact wOf hw (by rw [Nat.add_assoc]; exact hX (k + i) (by omega)))).2
  have hq : ∀ k, k + 8 ≤ 16 → Q C (.write (ofN (rA C) + ofN k) .double) := fun k hk =>
    Footprint.ok_write _ _ fun i hi _ _ => by
      rw [addN, addN]; exact wOf hw (by rw [Nat.add_assoc]; exact hX (k + i) (by simp [Width.bytes] at hi; omega))
  have M9 := RunC.snoc M8 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ Cur C ⟨(sB C).pos + scope C.m C.a, (sB C).next,
      (sB C).writes ++ [(rA C, u64Bytes ((sB C).next - bA C))]⟩ mem)
    (vb := ofN (rA C)) (vr := ofN (sB C).next - ofN (bA C)) at_248 (by omega) (by decide)
    rfl rfl hr8 (hcw 0 (by decide))
    (fun mem h => g.pr1 hw h.1 h.2 hbc hc hr hX)) (hq 0 (by decide)))
  have M10 := RunC.snoc M9 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (bs1 C) mem)
    (vb := ofN (rA C)) (vr := ofN (bitsB C)) at_24c (by omega) (by decide) rfl rfl
    (by rw [show (ofN (rA C) + 0x8 : Addr) = ofN (rA C + 8) from addN _ 8, toNat_ofN_small (by omega)]; omega)
    (hcw 8 (by decide))
    (fun mem h => by
      have e := g.pr2 hw h.1 h.2 (k := bitsB C) (by omega) hr hX
      have eq : bs1 C = ⟨(sB C).pos + scope C.m C.a, (sB C).next,
          (sB C).writes ++ [(rA C, u64Bytes ((sB C).next - bA C) ++ u64Bytes (bitsB C))]⟩ := by
        unfold bs1 DState.store partRefWrite; rfl
      rw [eq]; exact e)) (hq 8 (by decide)))
  exact M10.mono (fun _ _ h => h) (fun _ h => h) (by unfold VB2 keep; wkrB) (fun _ h => h)

theorem blsMid (hS : scope C.m C.a < 2 ^ 57) (hL : ¬(nd C).length < bitsB C)
    (hW : writes C.m C.a = true → rA C % 8 = 0 ∧ bA C ≤ (sB C).next ∧ (sB C).next < 2 ^ 64 ∧
      rA C + 16 ≤ 2 ^ 64 ∧ ∀ i < 16, VR C (ofN (rA C + i))) :
    RunC C 0x1768 (bW8 C) (MA C) 0x1790 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bs1 C) mem) 10 := by
  cases hw : writes C.m C.a
  · exact ((blsMidA g hS hL).trans (blsMidM g hw)).le (by omega)
  · obtain ⟨hal, hbc, hc, hr, hX⟩ := hW hw
    exact (blsMidA g hS hL).trans (blsMidW g hS hw hal hbc hc hr hX)

theorem blsCopy (hn : dataB C < 2 ^ 64)
    (hW : writes C.m C.a = true → (sB C).next + dataB C ≤ 2 ^ 64 ∧
      (∀ j < dataB C, VR C (ofN ((sB C).next + j))) ∧
      ∀ j < dataB C, pos C.m C.a ≤ (sB C).pos + j ∧ (sB C).pos + j < endAddr C.m C.a) :
    RunC C 0x1790 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bs1 C) mem) 0x17b2 (VB2 C)
      (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) (7 * dataB C + 6) := by
  have L : CopyIn 0x1790 26 25 := ⟨at_250, at_254, at_258, at_25a, at_25c, at_25e, at_262, at_266, at_26a, at_26c,
    at_26e, at_270, by have := span_ge; omega, by decide, by decide⟩
  exact copyIn g L (R := VB2 C) (c := (sB C).next) (src := (sB C).pos) (n := dataB C) (st := bs1 C)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hn hW

theorem blsD0 (hd : dB C = 0) :
    RunC C 0x17b2 (VB2 C) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17d8 (VB2 C)
      (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 1 := by
  have hsp := span_ge
  refine (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (VB2 C) 0 (some 0))
    (M := cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) (T := 0x17d8) (vx := ofN (dB C)) (vy := 0) at_272
    (by omega) (by decide) rfl (by simp) (by rw [hd]; decide) (pcAdd (k := 0x26) rfl)))).mono
    (fun _ _ h => h) (fun _ h => h) (upd_keep (R := VB2 C) rfl) ?_
  intro mem h
  have e : bsT C = bsC C := by unfold bsT; rw [if_pos hd]
  rw [e]; exact h

end

end Ssz.RISCV64.ssz_decode_value
