import SszProofs.RISCV64.ssz_deserialize.Clear

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes writes_read8_outside)
open Ssz.RISCV64.ssz_child_level (toNat_of)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The second call's setup writes only local frame and scratch bytes. -/
def WriteLocal (e : Env) (m : Bytes) (a : Args) (W : List (Addr × Addr)) : Prop :=
  ∀ w ∈ W, ∀ p, (p - w.1).toNat < 8 →
    Machine.stack bound e p ∨ Within a.scratch (scratchSize m a.scratch) p

theorem writeLocal_keep {e : Env} {m : Bytes} {a : Args} {W : List (Addr × Addr)}
    (hW : WriteLocal e m a W) (u : Memory) (p : Addr)
    (hS : ¬Machine.stack bound e p) (hT : ¬Within a.scratch (scratchSize m a.scratch) p) :
    (writes u W).read8 p = u.read8 p := by
  apply writes_read8_outside
  intro w hw
  apply Nat.le_of_not_gt
  intro h
  exact (hW w hw p h).elim hS hT

theorem writeLocal_value {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {W : List (Addr × Addr)}
    (g : Good base e m a P) (hW : WriteLocal e m a W) (u : Memory) {p : Addr}
    (h : Within a.value (writtenExtent m a) p) : (writes u W).read8 p = u.read8 p := by
  obtain ⟨hs, ht⟩ := valueSeparate g h
  exact writeLocal_keep hW u p hs ht

/-- Thus a byte cleared before materializing the write pass's arguments is zero at the call. -/
theorem writeLocal_zero {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    {W : List (Addr × Addr)} {original cleared : Memory} {size : Nat}
    (g : Good base e m a P) (hW : WriteLocal e m a W)
    (hclear : ZeroPrefix original (zeroStart a P) (a.value + size) cleared)
    (hsize : writtenExtent m a = size) {p : Addr}
    (hlo : zeroStart a P ≤ p.toNat) (hhi : p.toNat < a.value + size) :
    (writes cleared W).read8 p = 0 := by
  have hV : Within a.value (writtenExtent m a) p := by
    unfold Within
    rw [hsize]
    unfold zeroStart at hlo
    split at hlo <;> exact ⟨by omega, hhi⟩
  rw [writeLocal_value g hW cleared hV, hclear p, ite_eq_left ⟨hlo, hhi⟩]

/-- If a byte is touched by a nonwrapping word store, it belongs to the word's range. -/
theorem within_word {x : Nat} {p : Addr} (hx : x + 8 ≤ 2 ^ 64)
    (hp : (p - ofN x).toNat < 8) : Within x 8 p := by
  rw [BitVec.toNat_sub, toNat_of (by omega : x < 2 ^ 64)] at hp
  have := p.isLt
  unfold Within
  omega

theorem spc_nat (P : Pub) : ofN (slN P) = spc P := by
  have h : spc P = P.sp - ofN 160 := by unfold spc; bv_omega
  rw [h]
  unfold slN
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem writeFrameWord {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (C : CallFacts e m a P) {k : Nat} (hk : k + 8 ≤ 48)
    {p : Addr} (hp : (p - (spc P + ofN k)).toNat < 8) : Machine.stack bound e p := by
  rw [← spc_nat P, ← BitVec.ofNat_add] at hp
  have hs := slN_eq g C
  have hi := C.spR.2
  have hf : slN P + k + 8 ≤ 2 ^ 64 := by omega
  have hw := within_word hf hp
  apply loc_stack g C
  exact within_sub (by omega) (by omega) hw

theorem writeScratchWord {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (C : CallFacts e m a P) {k : Nat} (hk : k + 8 ≤ 144)
    {p : Addr} (hp : (p - ofN (a.scratch + k)).toNat < 8) :
    Within a.scratch (scratchSize m a.scratch) p := by
  have hbig : 256 ≤ scratchSize m a.scratch := C.big
  have hf : a.scratch + scratchSize m a.scratch ≤ 2 ^ 64 := C.sF
  refine within_sub (by omega) (by omega) (within_word (by omega) hp)


end Ssz.RISCV64.ssz_deserialize
