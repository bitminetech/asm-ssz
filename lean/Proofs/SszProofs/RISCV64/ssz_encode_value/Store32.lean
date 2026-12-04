import SszProofs.RISCV64.ssz_encode_value.Elems65

/-! The `STORE32` macro (four `sb` with `srli`): the offset `v` patched into the walk state
at `at_` (`patchOffset`), written byte by byte at `out + at_` in write mode. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem patch_size' (W : ByteArray) (at_ v : Nat) (h : at_ + 4 ≤ W.size) : (patchOffset W at_ v).size = W.size :=
  Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq W at_ v h

theorem patch_in (W : ByteArray) (at_ v k : Nat) (h : at_ + 4 ≤ W.size) (hk : k < 4)
    (hi : at_ + k < (patchOffset W at_ v).size) :
    (patchOffset W at_ v)[at_ + k] = UInt8.ofNat (v / 256 ^ k) := by
  unfold patchOffset
  have s1 : (W.extract 0 at_).size = at_ := by simp; omega
  have s2 : (u32Bytes v).size = 4 := Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size v
  rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, s1, s2]; omega),
    ByteArray.getElem_append_right (by rw [s1]; omega)]
  simp only [s1, Nat.add_sub_cancel_left]
  simp [u32Bytes, ByteArray.getElem_eq_getElem_data]

theorem patch_out (W : ByteArray) (at_ v i : Nat) (h : at_ + 4 ≤ W.size) (hi : i < W.size)
    (hn : ¬(at_ ≤ i ∧ i < at_ + 4)) (hi' : i < (patchOffset W at_ v).size) :
    (patchOffset W at_ v)[i] = W[i] := by
  unfold patchOffset
  have s1 : (W.extract 0 at_).size = at_ := by simp; omega
  have s2 : (u32Bytes v).size = 4 := Ssz.Proofs.Reference.CallSite.EncodeChild.u32Bytes_size v
  by_cases hlt : i < at_
  · rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, s1, s2]; omega),
      ByteArray.getElem_append_left (by rw [s1]; omega)]
    simp [ByteArray.getElem_eq_getElem_data, Array.getElem_extract]
    rfl
  · rw [ByteArray.getElem_append_right (by simp only [ByteArray.size_append, s1, s2]; omega)]
    simp only [ByteArray.size_append, s1, s2]
    simp [ByteArray.getElem_eq_getElem_data, Array.getElem_extract]
    congr 1; omega

theorem byte_u32 (v k : Nat) (hv : v < 2 ^ 64) :
    (UInt8.ofNat (v / 256 ^ k)).toBitVec = (ofN v >>> (8 * k)).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [UInt8.toBitVec_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hv, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]
  exact BitVec.toNat_ofNat _ _

section
variable {C : Call} {e : Env} {m' : Bytes} {W : ByteArray} {H : Nat → Prop} {mem : Memory}

/-- The walk state patched where the memory has holes. -/
theorem Inv.patch (I : Inv C e m' W H mem) {at_ v : Nat} (h : at_ + 4 ≤ W.size)
    (hh : ∀ i, at_ ≤ i → i < at_ + 4 → H i) : Inv C e m' (patchOffset W at_ v) H mem := by
  have hs := patch_size' W at_ v h
  refine ⟨⟨I.fr, by rw [hs]; exact I.le, by rw [hs]; exact I.cur, fun hw i hi hn => ?_, I.rest⟩, I.loc⟩
  rw [patch_out W at_ v i h (by omega) (fun hx => hn (hh i hx.1 hx.2))]
  exact I.ob hw i (by omega) hn

end

/-- The instructions of `STORE32 t3, t4` at `N`. -/
structure St32At (N : Nat) : Prop where
  l0 : localAt N = some (.base (.scalar ⟨.store .byte 28 29 0x0, 4⟩))
  l1 : localAt (N + 4) = some (.base (.scalar ⟨.srli 16 28 8, 4⟩))
  l2 : localAt (N + 8) = some (.base (.scalar ⟨.store .byte 16 29 0x1, 4⟩))
  l3 : localAt (N + 12) = some (.base (.scalar ⟨.srli 16 28 16, 4⟩))
  l4 : localAt (N + 16) = some (.base (.scalar ⟨.store .byte 16 29 0x2, 4⟩))
  l5 : localAt (N + 20) = some (.base (.scalar ⟨.srli 16 28 24, 4⟩))
  l6 : localAt (N + 24) = some (.base (.scalar ⟨.store .byte 16 29 0x3, 4⟩))
  span : N + 28 ≤ imageSpan
  even : N % 2 = 0
  small : N + 28 < 2 ^ 32

section
variable {C : Call} {N : Nat} (L : St32At N) {R : V} {W : ByteArray} {H : Nat → Prop} {at_ v : Nat}
include L

theorem store32 (href : entry C.m C.a) (hw : writes C.m C.a = true) (hat : at_ + 4 ≤ W.size)
    (hW : W.size ≤ encodedLength C.m C.a) (hv : v < 2 ^ 64)
    (r28 : ∀ e m', Good C e m' → R e m' 28 = some (ofN v))
    (r29 : ∀ e m', Good C e m' → R e m' 29 = some (ofN (out C.m C.a + at_))) :
    RunG C N R (fun e m' => Inv C e m' (patchOffset W at_ v) H) (N + 28)
      (upd R 16 fun _ _ => ofN v >>> 24)
      (fun e m' => Inv C e m' (patchOffset W at_ v) (fun i => H i ∧ ¬(at_ ≤ i ∧ i < at_ + 4))) 7 := by
  have sm := L.small; have ev := L.even; have sp := L.span
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  have hs := patch_size' W at_ v hat
  have addr_k : ∀ k : Nat, k < 4 → ofN (out C.m C.a + at_) + ofN k = ofN (out C.m C.a + (at_ + k)) := by
    intro k hk; rw [← Nat.add_assoc]; exact (BitVec.ofNat_add _ _).symm
  have stk : ∀ (k : Nat) (hk : k < 4) (Hk : Nat → Prop) (e : Env) (m'' : Bytes) (g : Good C e m'') (mem : Memory),
      Inv C e m'' (patchOffset W at_ v) Hk mem →
      Inv C e m'' (patchOffset W at_ v) (fun j => Hk j ∧ j ≠ at_ + k)
        (mem.write8 (ofN (out C.m C.a + at_) + ofN k) ((ofN v >>> (8 * k)).setWidth 8)) := by
    intro k hk Hk e m'' g mem I
    have := I.stOut g hw (i := at_ + k) (by omega)
    rw [patch_in W at_ v k hat hk (by omega), byte_u32 v k hv, ← addr_k k hk] at this
    exact this
  have S1 := ((G.sb L.l0 (by omega) (by omega) (C := C) (R := R)
      (M := fun e m' => Inv C e m' (patchOffset W at_ v) H) (vb := ofN (out C.m C.a + at_))
      (vr := fun _ _ => ofN v) (M' := fun e m' => Inv C e m' (patchOffset W at_ v) (fun j => H j ∧ j ≠ at_ + 0))
      r29 r28 (fun e m' g => by rw [show (0x0 : Addr) = ofN 0 from rfl, addr_k 0 (by omega)]; exact g.canWOut hw (by omega))
      (fun e m' g mem I => by
        have := stk 0 (by omega) H e m' g mem I
        simpa using this)
      (fun e m' g => by rw [show (0x0 : Addr) = ofN 0 from rfl, addr_k 0 (by omega)]; exact g.qOut hw (by omega))).trans
    (G.srli L.l1 (by omega) (by omega) (by decide) (vx := fun _ _ => ofN v) (val := fun _ _ => ofN v >>> 8)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact r28 e m' g) (fun _ _ _ => rfl))).trans
    (G.sb L.l2 (by omega) (by omega) (vb := ofN (out C.m C.a + at_)) (vr := fun _ _ => ofN v >>> 8)
      (M' := fun e m' => Inv C e m' (patchOffset W at_ v) (fun j => (H j ∧ j ≠ at_ + 0) ∧ j ≠ at_ + 1)) (N' := N + 12)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact r29 e m' g) (fun e m' g => by simp [upd])
      (fun e m' g => by rw [show (0x1 : Addr) = ofN 1 from rfl, addr_k 1 (by omega)]; exact g.canWOut hw (by omega))
      (fun e m' g mem I => by
        have := stk 1 (by omega) _ e m' g mem I
        simpa using this)
      (fun e m' g => by rw [show (0x1 : Addr) = ofN 1 from rfl, addr_k 1 (by omega)]; exact g.qOut hw (by omega)))
  have S2 := (((S1.trans
    (G.srli L.l3 (by omega) (by omega) (by decide) (vx := fun _ _ => ofN v) (val := fun _ _ => ofN v >>> 16)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact r28 e m' g) (fun _ _ _ => rfl))).trans
    (G.sb L.l4 (by omega) (by omega) (vb := ofN (out C.m C.a + at_)) (vr := fun _ _ => ofN v >>> 16)
      (M' := fun e m' => Inv C e m' (patchOffset W at_ v)
        (fun j => ((H j ∧ j ≠ at_ + 0) ∧ j ≠ at_ + 1) ∧ j ≠ at_ + 2))
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact r29 e m' g) (fun e m' g => by simp [upd])
      (fun e m' g => by rw [show (0x2 : Addr) = ofN 2 from rfl, addr_k 2 (by omega)]; exact g.canWOut hw (by omega))
      (fun e m' g mem I => by
        have := stk 2 (by omega) _ e m' g mem I
        simpa using this)
      (fun e m' g => by rw [show (0x2 : Addr) = ofN 2 from rfl, addr_k 2 (by omega)]; exact g.qOut hw (by omega)))).trans
    (G.srli L.l5 (by omega) (by omega) (by decide) (vx := fun _ _ => ofN v) (val := fun _ _ => ofN v >>> 24)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact r28 e m' g) (fun _ _ _ => rfl))).trans
    (G.sb L.l6 (by omega) (by omega) (vb := ofN (out C.m C.a + at_)) (vr := fun _ _ => ofN v >>> 24)
      (M' := fun e m' => Inv C e m' (patchOffset W at_ v)
        (fun j => (((H j ∧ j ≠ at_ + 0) ∧ j ≠ at_ + 1) ∧ j ≠ at_ + 2) ∧ j ≠ at_ + 3)) (N' := N + 28)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact r29 e m' g) (fun e m' g => by simp [upd])
      (fun e m' g => by rw [show (0x3 : Addr) = ofN 3 from rfl, addr_k 3 (by omega)]; exact g.canWOut hw (by omega))
      (fun e m' g mem I => by
        have := stk 3 (by omega) _ e m' g mem I
        simpa using this)
      (fun e m' g => by rw [show (0x3 : Addr) = ofN 3 from rfl, addr_k 3 (by omega)]; exact g.qOut hw (by omega)))
  refine (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le (by omega)
  · intro e m' g x v hx
    simp only [upd, Function.update_apply] at hx ⊢
    split_ifs at hx ⊢ <;> simp_all
  · intro e m' g mem I
    exact I.holes fun j h => ⟨h.1.1.1.1, by omega⟩

end

end Ssz.RISCV64.ssz_encode_value
