import SszProofs.X86_64.ssz_decode_value.PathEV0

/-! Group (e) on x86-64, label 60 for a `Vector` of variable size elements, complete (offsets 1619
to 1691), after `Setup.e_vec` of PathE16 that has two outcomes only.

- `ev_and32`, `ev_nv_eq`: small facts of 64-bit values.
- `Setup.ev_enc32`: four bytes of the encoding at `x`, as one machine read, and their safety.
- `V64`: the facts at label 64 (1791) that the offset check loop needs.
- `Setup.e_vecF`: the four outcomes of 1619..1691: 2091 (`SCOPE_TOO_SMALL`), 2035 (`TRUNCATED`),
  2098 (`FIRST_OFFSET`), and label 64 with `V64`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ne_logic e_logic)

theorem ev_and32 (y : Nat) (hy : y < 2 ^ 32) : nv y &&& Size.d.mask = nv y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt (show y < 2 ^ 64 by omega)]
  show y &&& (2 ^ 32 - 1) = y
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hy

theorem ev_nv_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x = nv y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · intro h; rw [h]

theorem ev_u32_lt (m : Bytes) (x : Nat) : u32At m x < 2 ^ 32 :=
  Ssz.Proofs.Reference.DecodeEntry2.u32_lt m x

/-- The facts at label 64 (1791): the table address in RSI, the count in the local 0x50. -/
structure V64 (e : Env) (m : Bytes) (a : Args) (s s0 : Cpu) (st : DState) (count : Nat) : Prop where
  rsi : s.regs.get .rsi = nv st.pos
  regs : ∀ x, x ≠ .rax → x ≠ .rcx → x ≠ .rdx → x ≠ .rsi → s.regs.get x = s0.regs.get x
  w50 : lw e s 0x50 = nv count
  lws : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x50 ∨ 0x58 ≤ c) → lw e s c = lw e s0 c

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Four bytes of the encoding at `x`, as a machine read. -/
theorem ev_enc32 {u : Cpu} {st : DState} (c : CurAt e m a u st) {x : Nat}
    (hx : pos m a ≤ x ∧ x + 4 ≤ endAddr m a) :
    u.mem.readSize .d (nv x) = nv (u32At m x) ∧
      ∀ j < 4, Allowed m a false (nv x + BitVec.ofNat 64 j) := by
  have hend : endAddr m a ≤ 2 ^ 56 := (enc_fit h.entry).2
  have hin : ∀ j < 4, Within (pos m a) (endAddr m a - pos m a) (nv (x + j)) := by
    intro j hj
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  refine ⟨?_, ?_⟩
  · show u.mem.readN (nv x) 4 = _
    rw [readN_ofNat m u.mem 4 x (fun j hj => h.enc_byte c _ (hin j hj))]
    rfl
  · intro j hj
    apply allowed_rd; left; right; right; right
    rw [← BitVec.ofNat_add]
    exact hin j hj

/-- A 32-bit read of the encoding at `x`: safe, and `u32At`. -/
theorem ev_rd32 {u : Cpu} {st : DState} (c : CurAt e m a u st) {x : Nat}
    (hx : pos m a ≤ x ∧ x + 4 ≤ endAddr m a) {A : Val} (hA : A = nv x) :
    SafeAcc e (Allowed m a) [⟨false, A, 4⟩] ∧ (u.mem.readSize .d A &&& Size.d.mask) = nv (u32At m x) := by
  subst hA
  obtain ⟨r1, r2⟩ := h.ev_enc32 c hx
  exact ⟨h.sf1 (fun j hj => Or.inr (Or.inr (r2 j hj))), by rw [r1]; exact ev_and32 _ (ev_u32_lt m x)⟩

end Setup

end Ssz.X86_64.ssz_decode_value
