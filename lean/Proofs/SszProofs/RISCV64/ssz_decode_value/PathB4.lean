import SszProofs.RISCV64.ssz_decode_value.PathB2

/-! Group B, `BitList` helpers: the instructions `xori` and `and`, the numbers of the
delimiter (`Nat.log2` by shifts), the bit count, and the cleared last byte. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/- Memory reads stay folded: a failing definitional check must not evaluate them. -/
attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

section
variable {base : Addr} {m0 : Memory} {N : Nat} {R : Regs} {M : Memory → Prop}

/-- `xori dst, x, imm`. -/
theorem E_xori {dst x : Reg} {imm vx val : Addr} (listed : localAt N = some (.alui .xori dst x imm))
    (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (he : (vx ^^^ imm) = val) :
    Run base m0 N R M (N + 4) (Function.update R dst (some val)) M [.fetch (base + ofN N) 4] 1 [] :=
  ssz_encode_value.E.pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance 4).put dst (AluI.eval .xori (s.reg x) imm) = _
    rw [hs x vx hx, ← he]; rfl

/-- `and dst, x, y`. -/
theorem E_and {dst x y : Reg} {k : Nat} {vx vy val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.and dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) (he : (vx &&& vy) = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  ssz_encode_value.E.pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg x &&& s.reg y) = _
    rw [hs x vx hx, hs y vy hy, he]

end

/-! ## Numbers -/

theorem shr1 {x : Nat} (hx : x < 2 ^ 64) : ofN x >>> (1 : BitVec 6).toNat = ofN (x >>> 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofN_small hx, toNat_ofN_small (by
    have : x >>> 1 ≤ x := Nat.shiftRight_le _ _
    omega)]
  rfl

theorem shr3 {x : Nat} (hx : x < 2 ^ 64) : ofN x >>> (3 : BitVec 6).toNat = ofN (x / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofN_small hx, toNat_ofN_small (by omega)]
  show x >>> 3 = x / 8
  rw [Nat.shiftRight_eq_div_pow]

theorem shl3 {x : Nat} (hx : 8 * x < 2 ^ 64) : ofN x <<< (3 : BitVec 6).toNat = ofN (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofN_small (by omega), toNat_ofN_small hx]
  show x <<< 3 % 2 ^ 64 = 8 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The shifts of a nonzero byte: `x >>> (i + 1) = 0` exactly at `i = log2 x`. -/
theorem shr_log2 {x i : Nat} (hx : x ≠ 0) (hi : i ≤ Nat.log2 x) :
    (x >>> (i + 1) = 0 ↔ i = Nat.log2 x) := by
  have h1 := Nat.lt_log2_self (n := x)
  have h2 := Nat.log2_self_le hx
  rw [Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    by_contra hne
    have : 2 ^ (i + 1) ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by omega) (by omega)
    have : 1 ≤ x / 2 ^ (i + 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    omega
  · intro h
    subst h
    exact Nat.div_eq_of_lt h1

theorem shr_ne {x i : Nat} (hx : x ≠ 0) (hi : i ≤ Nat.log2 x) : x >>> i ≠ 0 := by
  have h2 := Nat.log2_self_le hx
  rw [Nat.shiftRight_eq_div_pow]
  have : 2 ^ i ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by omega) hi
  have : 1 ≤ x / 2 ^ i := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  omega

theorem log2_lt8 {x : Nat} (hx : x < 256) : Nat.log2 x < 8 := by
  by_cases h0 : x = 0
  · subst h0; decide
  · have := Nat.log2_self_le h0
    by_contra hc
    have : 2 ^ 8 ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- The cleared byte of `BitList` (labels 0x1402..0x1414). -/
theorem clr_byte (u : UInt8) {d : Nat} (hd : d < 8) :
    ((u.toBitVec.zeroExtend 64 &&& ((1 : Addr) <<< ((ofN d).setWidth 6).toNat ^^^ 0xffffffffffffffff)).setWidth 8) =
      (u &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)).toBitVec := by
  have e6 : ((ofN d).setWidth 6).toNat = d := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e6, show (0xffffffffffffffff : Addr) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hn' : (UInt8.ofNat d).toBitVec % 8 = BitVec.ofNat 8 d := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_not, UInt8.toBitVec_shiftLeft, hn', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  simp [hi, show i < 64 by omega, Nat.mod_eq_of_lt (show d < 256 by omega)]

end Ssz.RISCV64.ssz_decode_value
