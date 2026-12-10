import SszProofs.RISCV64.ssz_deserialize.Post
import SszProofs.RISCV64.ssz_encode_value.Run

/-! The RISC-V deserializer's two zeroing loops, using aligned word writes followed by bytes. -/

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Layout
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.RISCV64.ssz_encode_value.E
open Ssz.RISCV64.ssz_child_level (toNat_of)
open Ssz.RISCV64 (localAt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The prefix of the output has been cleared, with all other bytes preserved. -/
def ZeroPrefix (initial : Memory) (lo cur : Nat) (m : Memory) : Prop :=
  ∀ p : Addr, m.read8 p = if lo ≤ p.toNat ∧ p.toNat < cur then 0 else initial.read8 p

theorem zeroPrefix_begin (m : Memory) (lo : Nat) : ZeroPrefix m lo lo m := by
  intro p
  rw [if_neg (by omega)]

private theorem zeroPrefix_extend {initial m m' : Memory} {lo cur k : Nat} (hlo : lo ≤ cur)
    (P : ZeroPrefix initial lo cur m)
    (write : ∀ p : Addr, m'.read8 p = if cur ≤ p.toNat ∧ p.toNat < cur + k then 0 else m.read8 p) :
    ZeroPrefix initial lo (cur + k) m' := by
  intro p
  rw [write p, P p]
  by_cases h : cur ≤ p.toNat ∧ p.toNat < cur + k
  · rw [if_pos h, if_pos (by omega)]
  · by_cases h' : lo ≤ p.toNat ∧ p.toNat < cur
    · rw [if_neg h, if_pos h', if_pos (by omega)]
    · rw [if_neg h, if_neg h', if_neg (by omega)]

private theorem sub_address {x y : Nat} (h : x ≤ y) (hy : y < 2 ^ 64) :
    ofN y - ofN x = ofN (y - x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_of hy, toNat_of (by omega : x < 2 ^ 64), toNat_of (by omega : y - x < 2 ^ 64)]
  rw [show 2 ^ 64 - x + y = (y - x) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem zeroPrefix_word {initial m : Memory} {lo cur : Nat}
    (hle : lo ≤ cur) (hf : cur + 8 < 2 ^ 64) (P : ZeroPrefix initial lo cur m) :
    ZeroPrefix initial lo (cur + 8) (m.write64 (ofN cur) 0) := by
  refine zeroPrefix_extend hle P (fun p => ?_)
  rw [Ssz.RISCV64.Bytes.read8_write64]
  have hbit : (p - ofN cur).toNat < 8 ↔ cur ≤ p.toNat ∧ p.toNat < cur + 8 := by
    have pc : (ofN cur).toNat = cur := toNat_of (by omega)
    rw [BitVec.toNat_sub, pc]
    have pb := p.isLt
    omega
  by_cases hp : cur ≤ p.toNat ∧ p.toNat < cur + 8
  · rw [if_pos (hbit.mpr hp), if_pos hp]
    simp [BitVec.extractLsb']
  · rw [if_neg (fun h => hp (hbit.mp h)), if_neg hp]

private theorem zeroPrefix_byte {initial m : Memory} {lo cur : Nat}
    (hle : lo ≤ cur) (hf : cur < 2 ^ 64) (P : ZeroPrefix initial lo cur m) :
    ZeroPrefix initial lo (cur + 1) (m.write8 (ofN cur) 0) := by
  refine zeroPrefix_extend hle P (fun p => ?_)
  rw [Crypto.ARM64.Imported.read8_write8]
  by_cases hp : p.toNat = cur
  · have e : p = ofN cur := BitVec.eq_of_toNat_eq (by rw [toNat_of hf]; exact hp)
    subst p
    rw [if_pos rfl, if_pos (by rw [toNat_of hf]; omega)]
  · have e : p ≠ ofN cur := fun h => hp (by rw [h, toNat_of hf])
    rw [if_neg e, if_neg (by omega)]

/-- The loop's known registers extend the preserved caller view with its cursor and limit. -/
def zeroView (R : Regs) (cur hi : Nat) : Regs :=
  Function.update (Function.update (Function.update (Function.update R 0 (some 0))
    28 (some (ofN hi))) 30 (some 8)) 7 (some (ofN cur))

private theorem view_advance (R : Regs) (cur hi next : Nat) :
    Function.update (zeroView R cur hi) 7 (some (ofN next)) = zeroView R next hi := by
  funext r
  by_cases hr : r = 7
  · subst r
    simp [zeroView]
  · rw [Function.update_of_ne hr]
    simp only [zeroView, Function.update_of_ne hr]

private theorem view_drop (R : Regs) (hR : R 29 = none) (cur hi : Nat) (v : Addr) :
    ∀ r x, zeroView R cur hi r = some x →
      Function.update (zeroView R cur hi) 29 (some v) r = some x := by
  intro r x hx
  by_cases hr : r = 29
  · subst r
    simp [zeroView, Function.update] at hx
    change R 29 = some x at hx
    rw [hR] at hx
    cases hx
  · rw [Function.update_of_ne hr]
    exact hx

private theorem view_advance_drop (R : Regs) (hR : R 29 = none) (cur hi next : Nat) (v : Addr) :
    ∀ r x, zeroView R next hi r = some x →
      Function.update (Function.update (zeroView R cur hi) 29 (some v)) 7 (some (ofN next)) r = some x := by
  intro r x hx
  by_cases hr : r = 7
  · subst r
    simpa [zeroView] using hx
  · rw [Function.update_of_ne hr]
    exact view_drop R hR cur hi v r x (by simpa only [zeroView, Function.update_of_ne hr] using hx)

/-- The byte loop's exact accesses, indexed by its current address and remaining length. -/
def zeroByteTrace (base : Addr) (cur : Nat) : Nat → List Access
  | 0 => [.fetch (base + ofN 0x1f8e) 4]
  | gap + 1 =>
    ((([.fetch (base + ofN 0x1f8e) 4] ++
      [.fetch (base + ofN 0x1f92) 4, .write (ofN cur + 0) .byte]) ++
      [.fetch (base + ofN 0x1f96) 2]) ++ [.fetch (base + ofN 0x1f98) 2]) ++
      zeroByteTrace base (cur + 1) gap

/-- The complete zero fill's accesses, including the final branch to the byte loop. -/
def zeroWordTrace (base : Addr) (cur gap : Nat) : List Access :=
  if gap < 8 then
    [.fetch (base + ofN 0x1f7e) 4, .fetch (base + ofN 0x1f82) 4] ++ zeroByteTrace base cur gap
  else
    (((([.fetch (base + ofN 0x1f7e) 4] ++ [.fetch (base + ofN 0x1f82) 4]) ++
      [.fetch (base + ofN 0x1f86) 4, .write (ofN cur + 0) .double]) ++
      [.fetch (base + ofN 0x1f8a) 2]) ++ [.fetch (base + ofN 0x1f8c) 2]) ++
      zeroWordTrace base (cur + 8) (gap - 8)
termination_by gap
decreasing_by omega

section
variable {base : Addr} {anchor initial : Memory} {Qf : Access → Prop}
variable (R : Regs) (hR : R 29 = none) {lo hi : Nat} (hhi : hi < 2 ^ 64)
variable (hf : ∀ ad k, Qf (.fetch ad k))
variable (canW : ∀ p : Addr, lo ≤ p.toNat → p.toNat < hi → anchor.canWrite p 1 = true)
variable (allowed : ∀ (cur : Nat) (w : Width), lo ≤ cur → cur + w.bytes ≤ hi → Qf (.write (ofN cur + 0) w))

include hhi hf canW allowed

/-- The byte loop starts with fewer than eight bytes left. -/
theorem zeroBytesExact (cur : Nat) (hle : lo ≤ cur) (hc : cur ≤ hi) :
    (∀ x ∈ zeroByteTrace base cur (hi - cur), Qf x) ∧
      Run base anchor 0x1f8e (zeroView R cur hi) (ZeroPrefix initial lo cur)
        0x1f9a (zeroView R hi hi) (ZeroPrefix initial lo hi)
        (zeroByteTrace base cur (hi - cur)) (4 * (hi - cur) + 1) [] := by
  induction hd : hi - cur using Nat.strong_induction_on generalizing cur with
  | _ d ih =>
    by_cases he : cur = hi
    · subst cur
      rw [← hd, Nat.sub_self]
      change (∀ x ∈ [.fetch (base + ofN 0x1f8e) 4], Qf x) ∧ _
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        rw [hx]
        exact hf _ _
      · exact brT at_14e (by imgS) (by decide) rfl rfl
          (by simp [Branch.taken, BitVec.ult]) (T := 0x1f9a) (by decide)
    · have hlt : cur < hi := by omega
      have hcur : cur < 2 ^ 64 := by omega
      have b := brF (base := base) (m0 := anchor) (R := zeroView R cur hi) (M := ZeroPrefix initial lo cur)
        at_14e (by imgS) (by decide) (vx := ofN cur) (vy := ofN hi) rfl rfl
        (by simp [Branch.taken, BitVec.ult, toNat_of hcur, toNat_of hhi, hlt])
      have w := sb (base := base) (m0 := anchor) (R := zeroView R cur hi) (M := ZeroPrefix initial lo cur)
        (M' := ZeroPrefix initial lo (cur + 1)) at_152 (by imgS) (by decide) (vb := ofN cur) (vr := 0)
        rfl rfl (by rw [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero]; exact canW _ (by rw [toNat_of hcur]; exact hle) (by rw [toNat_of hcur]; exact hlt))
        (fun mem hm => by rw [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero]; exact zeroPrefix_byte hle hcur hm)
      have plus := addi (base := base) (m0 := anchor) (R := zeroView R cur hi) (M := ZeroPrefix initial lo (cur + 1))
        at_156 (by imgS) (by decide) (by decide) (v := ofN cur) rfl (val := ofN (cur + 1)) (by rw [BitVec.ofNat_add]; rfl)
      have j := jump (base := base) (m0 := anchor) (M := ZeroPrefix initial lo (cur + 1))
        (R := zeroView R (cur + 1) hi) at_158 (by imgS) (by decide) (T := 0x1f8e) (by decide)
      have plus' := plus.mono (fun _ _ h => h) (fun _ h => h)
        (R0 := zeroView R (cur + 1) hi) (fun r v h => by rw [view_advance]; exact h) (fun _ h => h)
      obtain ⟨hA, run⟩ := ih (hi - (cur + 1)) (by omega) (cur + 1) (by omega) (by omega) rfl
      rw [← hd, show hi - cur = hi - (cur + 1) + 1 by omega, zeroByteTrace]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (((rfl | (rfl | rfl)) | rfl) | rfl) | hx
        · exact hf _ _
        · exact hf _ _
        · exact allowed cur .byte hle (by change cur + 1 ≤ hi; omega)
        · exact hf _ _
        · exact hf _ _
        · exact hA _ hx
      · exact ((((b.trans w).trans plus').trans j).trans run).cast rfl (by omega) rfl

include hR

/-- Clear aligned words until fewer than eight bytes remain, then clear those bytes. -/
theorem zeroWordsExact (cur : Nat) (hle : lo ≤ cur) (hc : cur ≤ hi) (hal : cur % 8 = 0) :
    let n := 5 * ((hi - cur) / 8) + 4 * ((hi - cur) % 8) + 3
    (∀ x ∈ zeroWordTrace base cur (hi - cur), Qf x) ∧
      Run base anchor 0x1f7e (zeroView R cur hi) (ZeroPrefix initial lo cur)
        0x1f9a (zeroView R hi hi) (ZeroPrefix initial lo hi) (zeroWordTrace base cur (hi - cur)) n [] := by
  dsimp only
  induction hd : hi - cur using Nat.strong_induction_on generalizing cur with
  | _ d ih =>
    have hgap : hi - cur < 2 ^ 64 := by omega
    let RΔ := Function.update (zeroView R cur hi) 29 (some (ofN (hi - cur)))
    have lead := sub (base := base) (m0 := anchor) (R := zeroView R cur hi) (M := ZeroPrefix initial lo cur)
      at_13e (by imgS) (by decide) (by decide) (vx := ofN hi) (vy := ofN cur) rfl rfl (sub_address hc hhi)
    by_cases hshort : hi - cur < 8
    · have br := brT (base := base) (m0 := anchor) (R := RΔ) (M := ZeroPrefix initial lo cur)
        at_142 (by imgS) (by decide) (vx := ofN (hi - cur)) (vy := ofN 8) rfl rfl
        (by simp [Branch.taken, BitVec.ult, toNat_of hgap, hshort]) (T := 0x1f8e) (by decide)
      have jumpToTail := (lead.trans br).mono (fun _ _ h => h) (fun _ h => h)
        (R0 := zeroView R cur hi) (view_drop R hR cur hi _) (fun _ h => h)
      obtain ⟨hA, run⟩ := zeroBytesExact (base := base) (anchor := anchor) (initial := initial)
        R hhi hf canW allowed cur hle hc
      rw [← hd, zeroWordTrace, ite_eq_left hshort]
      refine ⟨?_, (jumpToTail.trans run).cast rfl (by omega) rfl⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl) | hx
      · exact hf _ _
      · exact hf _ _
      · exact hA _ hx
    · have h8 : cur + 8 ≤ hi := by omega
      have hcur : cur < 2 ^ 64 := by omega
      have br := brF (base := base) (m0 := anchor) (R := RΔ) (M := ZeroPrefix initial lo cur)
        at_142 (by imgS) (by decide) (vx := ofN (hi - cur)) (vy := ofN 8) rfl rfl
        (by simp [Branch.taken, BitVec.ult, toNat_of hgap, hshort])
      have cw : anchor.canWrite (ofN cur + 0) 8 = true := by
        rw [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero]
        apply Ssz.RISCV64.Mem.canWrite_from
        intro i hi'
        rw [← BitVec.ofNat_add]
        apply canW <;> rw [toNat_of (by omega)] <;> omega
      have wr := sdZ (base := base) (m0 := anchor) (R := RΔ) (M := ZeroPrefix initial lo cur)
        (M' := ZeroPrefix initial lo (cur + 8)) at_146 (by imgS) (by decide) (vb := ofN cur)
        rfl (by rw [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero, toNat_of hcur]; exact hal) cw
        (fun mem hm => by rw [show (0 : Addr) = 0#64 from rfl, BitVec.add_zero]; exact zeroPrefix_word hle (by omega) hm)
      have plus := addi (base := base) (m0 := anchor) (R := RΔ) (M := ZeroPrefix initial lo (cur + 8))
        at_14a (by imgS) (by decide) (by decide) (v := ofN cur) rfl
        (val := ofN (cur + 8)) (by rw [BitVec.ofNat_add]; rfl)
      have plus' := plus.mono (fun _ _ h => h) (fun _ h => h)
        (R0 := zeroView R (cur + 8) hi) (view_advance_drop R hR cur hi (cur + 8) _) (fun _ h => h)
      have j := jump (base := base) (m0 := anchor) (R := zeroView R (cur + 8) hi) (M := ZeroPrefix initial lo (cur + 8))
        at_14c (by imgS) (by decide) (T := 0x1f7e) (by decide)
      obtain ⟨hA, run⟩ := ih (hi - (cur + 8)) (by omega) (cur + 8) (by omega) h8 (by omega) rfl
      rw [← hd, zeroWordTrace, ite_eq_right hshort, show hi - cur - 8 = hi - (cur + 8) by omega]
      refine ⟨?_, (((((lead.trans br).trans wr).trans plus').trans j).trans run).cast rfl (by omega) rfl⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((((rfl | rfl) | (rfl | rfl)) | rfl) | rfl) | hx
      · exact hf _ _
      · exact hf _ _
      · exact hf _ _
      · exact allowed cur .double hle (by change cur + 8 ≤ hi; exact h8)
      · exact hf _ _
      · exact hf _ _
      · exact hA _ hx

omit hR in
theorem zeroBytes (cur : Nat) (hle : lo ≤ cur) (hc : cur ≤ hi) :
    ∃ A n, n = 4 * (hi - cur) + 1 ∧ (∀ x ∈ A, Qf x) ∧
      Run base anchor 0x1f8e (zeroView R cur hi) (ZeroPrefix initial lo cur)
        0x1f9a (zeroView R hi hi) (ZeroPrefix initial lo hi) A n [] := by
  obtain ⟨ok, run⟩ := zeroBytesExact R hhi hf canW allowed cur hle hc
  exact ⟨_, _, rfl, ok, run⟩

theorem zeroWords (cur : Nat) (hle : lo ≤ cur) (hc : cur ≤ hi) (hal : cur % 8 = 0) :
    ∃ A n, n ≤ 5 * (hi - cur) + 3 ∧ (∀ x ∈ A, Qf x) ∧
      Run base anchor 0x1f7e (zeroView R cur hi) (ZeroPrefix initial lo cur)
        0x1f9a (zeroView R hi hi) (ZeroPrefix initial lo hi) A n [] := by
  obtain ⟨ok, run⟩ := zeroWordsExact R hR hhi hf canW allowed cur hle hc hal
  exact ⟨_, _, by omega, ok, run⟩

end

end Ssz.RISCV64.ssz_deserialize
