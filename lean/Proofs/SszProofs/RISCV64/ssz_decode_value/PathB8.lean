import SszProofs.RISCV64.ssz_decode_value.PathB7

/-! Group B, `BitList`: the delimiter bit cleared (0x17b2..0x17d4) and `cursor.next`
(label 36, 0x17d8..0x17e6). -/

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

theorem bsT_ne {C : Call} (hd : dB C ≠ 0) :
    bsT C = (bsC C).store ((sB C).next + dataB C - 1, ⟨#[clrB C]⟩) := by
  unfold bsT; rw [if_neg hd]

section
variable {C : Call} (g : Good C)
include g

/-- 0x17b2..0x17ba: `d ≠ 0`, `a6 := ctx.write`. -/
theorem blsClrA (hd : dB C ≠ 0) :
    RunC C 0x17b2 (VB2 C) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17ba
      (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx))))
      (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 2 := by
  have hsp := span_ge
  have hd8 := dLt C
  have K1 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (VB2 C) 0 (some 0))
    (M := cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) (vx := ofN (dB C)) (vy := 0) at_272
    (by omega) (by decide) rfl (by simp)
    (by simp only [Branch.taken, beq_eq_false_iff_ne, ne_eq]
        exact fun e => hd (ofN_inj (by omega) (by decide) (e.trans o0)))))).mono
    (fun _ _ h => h) (fun _ h => h) (upd_keep (R := VB2 C) rfl) (fun _ h => h)
  exact RunC.snoc K1 (RunC.f2 (ssz_encode_value.E.ld (vb := ofN C.a.ctx) (val := ofN (ctxWrite C.m C.a.ctx))
    at_276 (by omega) (by decide) (by decide) rfl
    (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide))) (fun mem h => g.wrRd h.1))
    (g.roQ (g.ctxRO (k := 16) (by decide))))

theorem blsClrM (hd : dB C ≠ 0) (hw : writes C.m C.a = false) :
    RunC C 0x17ba (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx))))
      (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17d8 (VB2 C)
      (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 1 := by
  have hsp := span_ge
  have w0 : ctxWrite C.m C.a.ctx = 0 := by
    rcases g.ctxW01 with h | h
    · exact h
    · rw [← g.writes_iff] at h; rw [hw] at h; cases h
  have K3 := RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brT
    (R := Function.update (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx)))) 0 (some 0))
    (M := cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) (T := 0x17d8)
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) at_27a (by omega) (by decide) rfl rfl
    (by rw [w0]; decide) (pcAdd (k := 0x1e) rfl)))
  refine K3.mono (fun _ _ h => h) (fun _ h => h) (by unfold VB2 keep; wkrB) ?_
  intro mem ⟨F, cu⟩
  rw [bsT_ne hd]
  have e1 : (bsC C).pos = (bs1 C).pos := store_pos _ _
  have e2 : (bsC C).next = (bs1 C).next := store_next _ _
  exact ⟨F, cu.measure hw ((store_pos _ _).trans (e1.trans (store_pos _ _).symm))
    ((store_next _ _).trans (e2.trans (store_next _ _).symm))⟩

theorem blsClrW (hd : dB C ≠ 0) (hw : writes C.m C.a = true) (hc : (sB C).next + dataB C < 2 ^ 64)
    (hX : VR C (ofN ((sB C).next + dataB C - 1))) :
    RunC C 0x17ba (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx))))
      (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17d8 (VB2 C)
      (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 8 := by
  have hsp := span_ge
  have hd8 := dLt C
  have hda : 1 ≤ dataB C := by unfold dataB bitsB; omega
  have w1 : ctxWrite C.m C.a.ctx = 1 := g.writes_iff.mp hw
  have hWr : writable C.m C.a (ofN ((sB C).next + dataB C - 1)) := wOf hw hX
  have ea : ofN ((sB C).next + dataB C) + 0xffffffffffffffff = ofN ((sB C).next + dataB C - 1) :=
    decN (by omega) hc
  have qr : Q C (.read (ofN ((sB C).next + dataB C) + 0xffffffffffffffff) .byte) := by
    rw [ea]
    refine Footprint.ok_read _ _ fun i hi _ _ => ?_
    have : i = 0 := by simp [Width.bytes] at hi; omega
    subst this; rw [BitVec.add_zero]; exact Or.inr hWr
  have qw : Q C (.write (ofN ((sB C).next + dataB C) + 0xffffffffffffffff) .byte) := by
    rw [ea]
    refine Footprint.ok_write _ _ fun i hi _ _ => ?_
    have : i = 0 := by simp [Width.bytes] at hi; omega
    subst this; rw [BitVec.add_zero]; exact hWr
  have K3 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brF
    (R := Function.update (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx)))) 0 (some 0))
    (M := cpM C (bs1 C) (sB C).next (sB C).pos (dataB C))
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) at_27a (by omega) (by decide) rfl rfl
    (by rw [w1]; decide)))).mono (fun _ _ h => h) (fun _ h => h)
    (upd_keep (R := Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx)))) rfl) (fun _ h => h)
  have K4 := RunC.snoc K3 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (sB C).next) (vy := ofN (dataB C))
    (val := ofN ((sB C).next + dataB C)) at_27e (by omega) (by decide) (by decide) rfl
    rfl (addN _ _)))
  have K5 := RunC.snoc K4 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN ((sB C).next + dataB C))
    (val := (byteAt C.m ((sB C).pos + dataB C - 1)).toBitVec.zeroExtend 64) at_282 (by omega) (by decide)
    (by decide) rfl (by rw [ea]; exact (g.adm.writePerm _ hWr).1)
    (fun mem h => by
      rw [ea]
      have hb := h.2.holds hw ((sB C).next + dataB C - 1) (byteAt C.m ((sB C).pos + dataB C - 1)) (by
        show lastStore ((bs1 C).writes ++ [((sB C).next, bytesAt C.m (sB C).pos (dataB C))]) _ = _
        rw [lastStore_copy, if_pos ⟨by omega, by omega⟩, show (sB C).next + dataB C - 1 - (sB C).next =
          dataB C - 1 by omega, show (sB C).pos + (dataB C - 1) = (sB C).pos + dataB C - 1 by omega])
      exact congrArg (fun b : UInt8 => b.toBitVec.zeroExtend 64) hb))
    qr)
  have K6 := RunC.snoc K5 (RunC.f1 (ssz_encode_value.E.li at_286 (by omega) (by decide) (by decide)))
  have K7 := RunC.snoc K6 (RunC.f1 (ssz_encode_value.E.sll (vx := 1) (vy := ofN (dB C))
    (val := (1 : Addr) <<< ((ofN (dB C)).setWidth 6).toNat) at_288 (by omega) (by decide) (by decide) rfl
    rfl rfl))
  have K8 := RunC.snoc K7 (RunC.f1 (E_xori (vx := (1 : Addr) <<< ((ofN (dB C)).setWidth 6).toNat) at_28c
    (by omega) (by decide) (by decide) rfl rfl))
  have K9 := RunC.snoc K8 (RunC.f1 (E_and (vx := (byteAt C.m ((sB C).pos + dataB C - 1)).toBitVec.zeroExtend 64)
    (vy := (1 : Addr) <<< ((ofN (dB C)).setWidth 6).toNat ^^^ 0xffffffffffffffff) at_290 (by omega) (by decide)
    (by decide) rfl rfl rfl))
  have K10 := RunC.snoc K9 (RunC.f2 (ssz_encode_value.E.sb (M' := fun mem => Frm C mem ∧ Cur C (bsT C) mem)
    (vb := ofN ((sB C).next + dataB C))
    (vr := (byteAt C.m ((sB C).pos + dataB C - 1)).toBitVec.zeroExtend 64 &&&
      ((1 : Addr) <<< ((ofN (dB C)).setWidth 6).toNat ^^^ 0xffffffffffffffff)) at_294 (by omega) (by decide)
    rfl rfl (by rw [ea]; exact (g.adm.writePerm _ hWr).2)
    (fun mem h => by
      rw [ea, clr_byte _ hd8, bsT_ne hd]
      exact g.byteApp hw (p := (bsC C).pos) (n := (bsC C).next) (ws := (bsC C).writes) h.1 h.2 (by omega) hX))
    qw)
  exact K10.mono (fun _ _ h => h) (fun _ h => h) (by unfold VB2 keep; wkrB) (fun _ h => h)

theorem blsClr (hd : dB C ≠ 0)
    (hW : writes C.m C.a = true → (sB C).next + dataB C < 2 ^ 64 ∧ VR C (ofN ((sB C).next + dataB C - 1))) :
    RunC C 0x17b2 (VB2 C) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17d8 (VB2 C)
      (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 10 := by
  cases hw : writes C.m C.a
  · exact ((blsClrA g hd).trans (blsClrM g hd hw)).le (by omega)
  · obtain ⟨hc, hX⟩ := hW hw
    exact (blsClrA g hd).trans (blsClrW g hd hw hc hX)

theorem blsTail (hS : dataB C < 2 ^ 57)
    (hws : writes C.m C.a = true → ∀ x b, lastStore (bsT C).writes x = some b →
      x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) :
    RunC C 0x17d8 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 0x1c62 (viewOk C)
      (fun mem => Frm C mem ∧ Cur C (bsF C) mem) 6 := by
  have hsp := span_ge
  have T1 := RunC.f1 (C := C) (ssz_encode_value.E.mv (R := VB2 C) (M := fun mem => Frm C mem ∧ Cur C (bsT C) mem)
    (vy := ofN (dataB C)) at_298 (by omega) (by decide) (by decide) rfl)
  have T2 := RunC.snoc T1 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (dataB C)) (val := ofN (dataB C + 7)) at_29a
    (by omega) (by decide) (by decide) rfl (addN _ 7)))
  have T3 := RunC.snoc T2 (RunC.f1 (ssz_encode_value.E.andi (vx := ofN (dataB C + 7))
    (val := ofN (roundUp8 (dataB C))) at_29c (by omega) (by decide) (by decide) rfl (rnd8 (by omega))))
  have T4 := RunC.snoc T3 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (roundUp8 (dataB C)))
    (vy := ofN (sB C).next) (val := ofN ((sB C).next + roundUp8 (dataB C))) at_2a0 (by omega) (by decide)
    (by decide) rfl rfl (by rw [addN, Nat.add_comm])))
  have T5 := RunC.snoc T4 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (bsF C) mem)
    (vb := cur C) (vr := ofN ((sB C).next + roundUp8 (dataB C))) at_2a2 (by omega) (by decide)
    rfl rfl (g.curAl (k := 8) (by decide) (by decide)) (g.curWr (k := 8) (by decide))
    (fun mem h => g.nextStore h.1 h.2 hws _)) (by have := g.qCur (k := 8) (by decide) true; simpa using this))
  have T6 := RunC.snoc T5 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_2a6 (by omega) (by decide)
    (pcAdd (k := 0x47c) rfl)))
  exact T6.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewOk keep; wkrB) (fun _ h => h)

end

end Ssz.RISCV64.ssz_decode_value
