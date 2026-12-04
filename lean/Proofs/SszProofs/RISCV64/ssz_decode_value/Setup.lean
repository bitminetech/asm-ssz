import SszProofs.RISCV64.ssz_decode_value.Head

/-! The setup (0x1198..0x11c2) and the whole head (0x1180..0x11c2, `headC`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.MerkleRec (addZ)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The four frame words of the setup. -/
def vPos (C : Call) : Addr := C.e.cpu.mem.read64 (cur C)
def vNext (C : Call) : Addr := C.e.cpu.mem.read64 (cur C + ofN 8)
def vP (C : Call) : Addr := C.e.cpu.mem.read64 (ofN C.a.slot)
def vForm (C : Call) : Addr := C.e.cpu.mem.read64 (ofN C.a.slot + ofN 16)

section
variable {C : Call} (g : Good C)
include g

omit g in
theorem RunC.snoc {N N1 N2 : Nat} {R R1 R2 : Regs} {M M1 M2 : Memory → Prop} {k : Nat}
    (h1 : RunC C N R M N1 R1 M1 k) (h2 : RunC C N1 R1 M1 N2 R2 M2 1) : RunC C N R M N2 R2 M2 (k + 1) :=
  h1.trans h2

theorem setupC : RunC C 0x1198 (Function.update (viewIn C) 2 (some (sp1 C))) (HM C []) 0x11c2 (view0 C)
    (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 14 := by
  have hs := span_ge
  have c0 : ∀ mem l, HM C l mem → mem.read64 (ofN C.a.cursor + 0x0) = C.e.cpu.mem.read64 (cur C) :=
    fun mem l H => by rw [addZ]; exact H.read g (by intro i hi; have := g.curNS (k := 0) (by decide) i hi; rwa [BitVec.add_zero] at this)
  have c8 : ∀ mem l, HM C l mem → mem.read64 (ofN C.a.cursor + 0x8) = C.e.cpu.mem.read64 (cur C + ofN 8) :=
    fun mem l H => H.read g (g.curNS (k := 8) (by decide))
  have s0 : ∀ mem l, HM C l mem → mem.read64 (ofN C.a.slot + 0x0) = C.e.cpu.mem.read64 (ofN C.a.slot) :=
    fun mem l H => by
      rw [addZ]
      have := g.roNS (g.slotRO (k := 0) (by decide))
      exact H.read g (by intro i hi; have := this i hi; rwa [BitVec.add_zero] at this)
  have sK : ∀ k, k + 8 ≤ 32 → ∀ mem l, HM C l mem →
      mem.read64 (ofN C.a.slot + ofN k) = C.e.cpu.mem.read64 (ofN C.a.slot + ofN k) :=
    fun k hk mem l H => H.read g (g.roNS (g.slotRO hk))
  have n0 : ∀ mem l, HM C l mem → mem.read64 (ofN C.a.node + 0x0) = C.e.cpu.mem.read64 (ofN C.a.node) :=
    fun mem l H => by
      rw [addZ]
      have := g.roNS (g.argRO (k := 0) (by decide))
      exact H.read g (by intro i hi; have := this i hi; rwa [BitVec.add_zero] at this)
  have q0 := g.qCur (k := 0) (by decide) false
  have q8 := g.qCur (k := 8) (by decide) false
  simp only [Bool.false_eq_true, if_false] at q0 q8
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.mv (R := Function.update (viewIn C) 2 (some (sp1 C))) (M := HM C []) at_18 (by omega) (by decide) (by decide) rfl)
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.mv at_1a (by omega) (by decide) (by decide) rfl))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.mv at_1c (by omega) (by decide) (by decide) rfl))
  have R4 := RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.ld at_1e (by omega) (by decide) (by decide) rfl (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide)) (c0 · [] ·)) q0)
  have R5 := RunC.snoc R4 (RunC.f2 (ssz_encode_value.E.ld at_22 (by omega) (by decide) (by decide) rfl (g.curAl (k := 8) (by decide) (by decide)) (g.curR (k := 8) (by decide)) (c8 · [] ·)) q8)
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.sd (M' := HM C [(32, vPos C)]) at_26 (by omega) (by decide) rfl rfl (g.slotAl (k := 32) (by decide) (by decide)) (g.slotW (k := 32) (by decide)) (fun mem H => HM.store g H (k := 32) (by decide) (by simp) _)) (g.qSlot (k := 32) (by decide) .double (by decide) true))
  have R7 := RunC.snoc R6 (RunC.f2 (ssz_encode_value.E.sd (M' := HM C [(40, vNext C), (32, vPos C)]) at_28 (by omega) (by decide) rfl rfl (g.slotAl (k := 40) (by decide) (by decide)) (g.slotW (k := 40) (by decide)) (fun mem H => HM.store g H (k := 40) (by decide) (by simp) _)) (g.qSlot (k := 40) (by decide) .double (by decide) true))
  have R8 := RunC.snoc R7 (RunC.f2 (ssz_encode_value.E.ld at_2a (by omega) (by decide) (by decide) rfl (g.slotAl' (k := 0) (by decide) (by decide)) (g.roR (g.slotRO (k := 0) (by decide))) (s0 · _ ·)) (g.roQ (g.slotRO (k := 0) (by decide))))
  have R9 := RunC.snoc R8 (RunC.f2 (ssz_encode_value.E.ld at_2e (by omega) (by decide) (by decide) rfl (g.slotAl' (k := 8) (by decide) (by decide)) (g.roR (g.slotRO (k := 8) (by decide))) (sK 8 (by decide) · _ ·)) (g.roQ (g.slotRO (k := 8) (by decide))))
  have R10 := RunC.snoc R9 (RunC.f2 (ssz_encode_value.E.ld at_32 (by omega) (by decide) (by decide) rfl (g.slotAl' (k := 16) (by decide) (by decide)) (g.roR (g.slotRO (k := 16) (by decide))) (sK 16 (by decide) · _ ·)) (g.roQ (g.slotRO (k := 16) (by decide))))
  have R11 := RunC.snoc R10 (RunC.f2 (ssz_encode_value.E.ld at_36 (by omega) (by decide) (by decide) rfl (g.slotAl' (k := 24) (by decide) (by decide)) (g.roR (g.slotRO (k := 24) (by decide))) (sK 24 (by decide) · _ ·)) (g.roQ (g.slotRO (k := 24) (by decide))))
  have R12 := RunC.snoc R11 (RunC.f2 (ssz_encode_value.E.sd (M' := HM C [(48, vP C), (40, vNext C), (32, vPos C)]) at_3a (by omega) (by decide) rfl rfl (g.slotAl (k := 48) (by decide) (by decide)) (g.slotW (k := 48) (by decide)) (fun mem H => HM.store g H (k := 48) (by decide) (by simp) _)) (g.qSlot (k := 48) (by decide) .double (by decide) true))
  have R13 := RunC.snoc R12 (RunC.f2 (ssz_encode_value.E.sd (M' := HM C [(56, vForm C), (48, vP C), (40, vNext C), (32, vPos C)]) at_3c (by omega) (by decide) rfl rfl (g.slotAl (k := 56) (by decide) (by decide)) (g.slotW (k := 56) (by decide)) (fun mem H => HM.store g H (k := 56) (by decide) (by simp) _)) (g.qSlot (k := 56) (by decide) .double (by decide) true))
  have R14 := RunC.snoc R13 (RunC.f2 (ssz_encode_value.E.ld at_3e (by omega) (by decide) (by decide) rfl (g.argAl (k := 0) (by decide) (by decide)) (g.roR (g.argRO (k := 0) (by decide))) (n0 · _ ·)) (g.roQ (g.argRO (k := 0) (by decide))))
  have R := R14
  refine R.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun mem H => HM.fin g H rfl rfl rfl rfl)
  unfold view0 keep
  wkr

end

end Ssz.RISCV64.ssz_decode_value
