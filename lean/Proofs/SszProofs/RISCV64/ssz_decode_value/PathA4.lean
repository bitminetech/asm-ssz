import SszProofs.RISCV64.ssz_decode_value.PathA3

/-! The leaf (label 10, walk `decLeaf`): from 0x11f0 the checks 201 (SCOPE), 202
(TRUNCATED), 203 (NOT_A_BIT), 204 (PADDING_BITS), then at 0x1238 `cursor.pos` moves and
`COPY_IN` copies the bytes (`copy0`), then `j 288`. -/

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

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- `srl dst, x, y`. -/
theorem E_srl {base : Addr} {m0 : Memory} {N : Nat} {R : Regs} {M : Memory → Prop} {dst x y : Reg}
    {vx vy val : Addr} (listed : localAt N = some (.alu .srl dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : vx >>> (vy.setWidth 6).toNat = val) :
    Run base m0 N R M (N + 4) (Function.update R dst (some val)) M [.fetch (base + ofN N) 4] 1 [] :=
  ssz_encode_value.E.pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance 4).put dst (s.reg x >>> ((s.reg y).setWidth 6).toNat) = _
    rw [hs x vx hx, hs y vy hy, he]

theorem ze_ofN (b : BitVec 8) : b.zeroExtend 64 = ofN b.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

theorem srl_val (b : BitVec 8) {k : Nat} (hk : k < 8) :
    b.zeroExtend 64 >>> ((ofN k).setWidth 6).toNat = ofN (b.toNat >>> k) := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  have e1 : ((ofN k).setWidth 6).toNat = k := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e1, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, toNat_ofN_small (by
    have : b.toNat >>> k ≤ b.toNat := Nat.shiftRight_le _ _
    omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem andi7 (x : Nat) (hx : x < 2 ^ 64) : (ofN x &&& 0x7) = ofN (x % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofN_small hx, toNat_ofN_small (by omega)]
  show x &&& 7 = x % 8
  rw [show (7 : Nat) = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The view at 0x1238: p, `ssz_size`, `pos`, `pos + ssz_size`. -/
def VC (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(20, ofN (sl C).p), (6, ofN (nd C).sszSize), (7, ofN (st0 C).pos), (28, ofN ((st0 C).pos + (nd C).sszSize))])

/-- The accepted leaf state. -/
def stL (C : Call) : DState :=
  { st0 C with pos := (st0 C).pos + (nd C).sszSize }.store ((sl C).p, bytesAt C.m (st0 C).pos (nd C).sszSize)

section
variable {C : Call} (g : Good C)
include g

/-- 0x1238..0x125e: `cursor.pos` moves, the bytes are copied, `j 288`. -/
theorem copy0 (hs : (nd C).sszSize ≠ 0) (hin : inner C = .ok (stL C))
    (hE : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a) :
    RunC C 0x1238 (VC C) (M0 C) 0x18a2 (viewOk C) (fun mem => Frm C mem ∧ Cur C (stL C) mem)
      (7 * (nd C).sszSize + 8) := by
  have hsp := span_ge
  have hS := g.bounds.1
  have hP0 : (st0 C).pos = pos C.m C.a := rfl
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.sd (R := VC C) (M := M0 C)
    (M' := fun mem => Frm C mem ∧ Cur C { st0 C with pos := (st0 C).pos + (nd C).sszSize } mem)
    (vb := cur C) (vr := ofN ((st0 C).pos + (nd C).sszSize)) at_b8 (by omega) (by decide) rfl rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curWr (k := 0) (by decide))
    (fun mem h => g.posStore h.1 h.2 (nows _ rfl) _))
    (by have := g.qCur (k := 0) (by decide) true; simpa using this)
  have L : CopyIn 0x123c 20 6 := ⟨at_bc, at_c0, at_c4, at_c6, at_c8, at_ca, at_ce, at_d2, at_d6, at_d8, at_da,
    at_dc, by omega, by decide, by decide⟩
  have S2 := copyIn g L (R := VC C) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (c := (sl C).p) (src := (st0 C).pos) (n := (nd C).sszSize) rfl rfl rfl rfl (by omega)
    (st := { st0 C with pos := (st0 C).pos + (nd C).sszSize }) (fun hw => by
      have hst := g.okStores hin hw ((sl C).p, bytesAt C.m (st0 C).pos (nd C).sszSize)
        (by simp [stL, DState.store])
      simp only [bytesAt_size] at hst
      refine ⟨?_, fun j hj => (hst ((sl C).p + j) (by omega) (by omega)).2, fun j hj => ⟨by omega, by omega⟩⟩
      have := (hst ((sl C).p + ((nd C).sszSize - 1)) (by omega) (by omega)).1
      omega)
  have S3 := RunC.f1 (C := C) (ssz_encode_value.E.jump (R := VC C) (M := cpM C { st0 C with pos := (st0 C).pos + (nd C).sszSize } (sl C).p (st0 C).pos (nd C).sszSize)
    (T := 0x18a2) at_de (by omega) (by decide) (pcAdd (k := 0x644) rfl))
  refine ((S1.trans S2).trans S3).mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h) |>.le (by omega)
  unfold viewOk keep VC; wkr

end

end Ssz.RISCV64.ssz_decode_value
