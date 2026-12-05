import SszProofs.RISCV64.Machine
import Proofs.RISCV64.CallCoverage

/-! From a per-access footprint check to the `reads` and `writes` guarantees of
the projected run. -/

namespace Ssz.RISCV64.Footprint

open Crypto.RISCV64
open Ssz.RISCV64.Machine (Env Address accesses dataBytes)

/-- Every byte of the access outside the stack region and the image is allowed:
by `W` for a write, by `R` or `W` for a read. -/
def Ok (bound : Nat) (e : Env) (R W : Address → Prop) (x : Access) : Prop :=
  ∀ p ∈ Machine.Access.bytes x, ¬Machine.stack bound e p → ¬Machine.image e p →
    (Machine.Access.isWrite x = true → W p) ∧ (Machine.Access.isRead x = true → R p ∨ W p)

theorem mem_dataBytes {bound : Nat} {e : Env} {pick : Access → Bool} {evs : List Ssz.RISCV64.Event} {p : Address}
    (h : p ∈ dataBytes bound e pick evs) :
    ∃ x ∈ accesses evs, pick x = true ∧ p ∈ Machine.Access.bytes x ∧ ¬Machine.stack bound e p ∧
      ¬Machine.image e p := by
  simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨x, ⟨hx, hp⟩, hb⟩, hs, hi⟩ := h
  exact ⟨x, hx, hp, hb, hs, hi⟩

theorem writes_of {bound : Nat} {e : Env} {R W : Address → Prop} {evs : List Ssz.RISCV64.Event}
    (h : ∀ x ∈ accesses evs, Ok bound e R W x) : ∀ p ∈ dataBytes bound e Machine.Access.isWrite evs, W p := by
  intro p hp
  obtain ⟨x, hx, hw, hb, hs, hi⟩ := mem_dataBytes hp
  exact (h x hx p hb hs hi).1 hw

theorem reads_of {bound : Nat} {e : Env} {R W : Address → Prop} {evs : List Ssz.RISCV64.Event}
    (h : ∀ x ∈ accesses evs, Ok bound e R W x) : ∀ p ∈ dataBytes bound e Machine.Access.isRead evs, R p ∨ W p := by
  intro p hp
  obtain ⟨x, hx, hr, hb, hs, hi⟩ := mem_dataBytes hp
  exact (h x hx p hb hs hi).2 hr

/-- The data bytes depend on the entry only through its `sp` and load base. -/
theorem dataBytes_congr {bound : Nat} {e₁ e₂ : Env} {pick : Access → Bool} {evs₁ evs₂ : List Ssz.RISCV64.Event}
    (hacc : accesses evs₁ = accesses evs₂) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (hb : e₁.base = e₂.base) :
    dataBytes bound e₁ pick evs₁ = dataBytes bound e₂ pick evs₂ := by
  unfold dataBytes
  rw [hacc]
  apply List.filter_congr
  intro p _
  have hs : Machine.stack bound e₁ p ↔ Machine.stack bound e₂ p := by unfold Machine.stack; rw [hsp]
  have hi : Machine.image e₁ p ↔ Machine.image e₂ p := by unfold Machine.image; rw [hb]
  simp only [hs, hi]

section
variable {bound : Nat} {e : Env} {R W : Address → Prop}

theorem ok_fetch (a : Addr) (n : Nat) : Ok bound e R W (.fetch a n) := by
  intro p hp; simp [Machine.Access.bytes] at hp

theorem ok_read (a : Addr) (w : Width)
    (h : ∀ i < w.bytes, ¬Machine.stack bound e (a + BitVec.ofNat 64 i) →
      ¬Machine.image e (a + BitVec.ofNat 64 i) → R (a + BitVec.ofNat 64 i) ∨ W (a + BitVec.ofNat 64 i)) :
    Ok bound e R W (.read a w) := by
  intro p hp hs hi
  simp only [Machine.Access.bytes, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi', rfl⟩ := hp
  exact ⟨fun h' => by simp [Machine.Access.isWrite] at h', fun _ => h i hi' hs hi⟩

theorem ok_write (a : Addr) (w : Width)
    (h : ∀ i < w.bytes, ¬Machine.stack bound e (a + BitVec.ofNat 64 i) →
      ¬Machine.image e (a + BitVec.ofNat 64 i) → W (a + BitVec.ofNat 64 i)) :
    Ok bound e R W (.write a w) := by
  intro p hp hs hi
  simp only [Machine.Access.bytes, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi', rfl⟩ := hp
  exact ⟨fun _ => h i hi' hs hi, fun h' => by simp [Machine.Access.isRead] at h'⟩

/-- The accesses of a checked `crypto_sha256` call: fetches, and data accesses
inside its call regions. -/
theorem ok_sha {base : Addr} {c : CPU} {size : Nat} {code : List Instruction}
    (foot : ∀ x ∈ dataTrace code c, CallData base c size x)
    (data : ∀ x, CallData base c size x → Ok bound e R W x) :
    ∀ x ∈ accessTrace code c, Ok bound e R W x := by
  intro x hx
  cases x with
  | fetch a n => exact ok_fetch a n
  | read a w =>
    apply data
    apply foot
    rw [dataTrace_eq]
    exact List.mem_filter.mpr ⟨hx, rfl⟩
  | write a w =>
    apply data
    apply foot
    rw [dataTrace_eq]
    exact List.mem_filter.mpr ⟨hx, rfl⟩

/-- The bytes of an access inside `InRegion`. -/
theorem inRegion_byte {r addr : Addr} {len : Nat} {w : Width} (valid : r.toNat + len ≤ 2 ^ 64)
    (h : InRegion r len addr w) {i : Nat} (hi : i < w.bytes) :
    r.toNat ≤ (addr + BitVec.ofNat 64 i).toNat ∧ (addr + BitVec.ofNat 64 i).toNat < r.toNat + len := by
  obtain ⟨off, hoff, -, rfl⟩ := h
  have : r + BitVec.ofNat 64 off + BitVec.ofNat 64 i = r + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [this]
  bv_omega

end

end Ssz.RISCV64.Footprint
