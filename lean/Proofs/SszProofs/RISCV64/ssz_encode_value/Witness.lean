import SszProofs.RISCV64.ssz_encode_value.Main
import SszProofs.RISCV64.ssz_value_level.Example

/-! Non-vacuity of the RISC-V `ssz_encode_value` contract: one concrete entry meets the
contract entry and the admissible entry of the machine of `ssz_encode_value.equal`.

The memory of `ssz_value_level.Example`: the descriptor of a `Boolean` at B, the `Ctx` at
B + 0x200 (`write` 0, so the call measures), the slot at B + 0x280 for the value at
B + 0x400, and the cursor at B + 0x500 (`out` 0). -/

namespace Ssz.RISCV64.ssz_encode_value.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0
open Ssz.Contract.EncodeValue
open Ssz.RISCV64.Example (env dataLo dataHi admissible read8_data)
open Ssz.RISCV64.ssz_value_level.Example (B desc ctx slot zero node dataF mW dvalid ctxFor size_eq sha_eq zero_eq
  node_zero nodes_one n0)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def cursor : Nat := B + 0x500

def a0 : Args := ⟨ctx, node, slot, cursor, desc⟩

def e0 : Machine.Env := env Image.ssz_encode_value (args a0) dataF

def m0 : Machine.Bytes := fun p => e0.cpu.mem.read8 p

theorem m0_eq : m0 = mW := by
  funext p
  unfold m0 mW
  split
  · next h => exact read8_data _ h
  · rfl

theorem nodeIndex_eq : nodeIndex mW a0 = 0 := by decide +kernel
theorem slotRef_eq : slotRef mW a0 = ⟨B + 0x400, B + 0x400, 0⟩ := by decide +kernel

theorem slotValid : SlotValid (D mW a0) mW (nodeIndex mW a0) (slotRef mW a0) := by
  rw [nodeIndex_eq, slotRef_eq]
  have hn : (D mW a0).node? 0 = some n0 := node_zero
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0]; decide
  · simp only [SlotFits, hn, Option.getD_some, Fits, n0, B]; decide

theorem span (p : Crypto.Baseline.Address) (hp : slotSpan (D mW a0) mW (nodeIndex mW a0) (slotRef mW a0) p) :
    B + 0x400 ≤ p.toNat ∧ p.toNat < B + 0x401 := by
  rw [nodeIndex_eq, slotRef_eq] at hp
  have hn : (D mW a0).node? 0 = some n0 := node_zero
  simp only [slotSpan, hn, Option.getD_some, Within, n0] at hp
  rw [if_pos (by decide), if_pos (by decide)] at hp
  exact ⟨hp.1, by omega⟩

theorem out_len : out mW a0 + encodedLength mW a0 < 2 ^ 64 := by decide +kernel

theorem writes_false : writes mW a0 = false := by decide +kernel

theorem levels_le : ((Builder.info (D mW a0) (D mW a0).fuel (nodeIndex mW a0)).map (·.levels)).getD 0 ≤
    Builder.maxLevels := by decide +kernel

theorem entryW : entry mW a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨0, by show 0 < (descriptorAt mW desc).nodesCount; rw [nodes_one]; decide,
    by decide +kernel⟩, by decide, by unfold Fits; decide, slotValid, by decide, by unfold Fits; decide,
    ?_, ?_, ?_, (by intro h; rw [writes_false] at h; cases h), out_len, (by intro h; rw [writes_false] at h; cases h), levels_le⟩
  · show Apart cursor 16 desc (descriptorAt mW desc).size ∧ Apart cursor 16 ctx 64 ∧
      Apart cursor 16 (ctxSha mW ctx) 88 ∧ Apart cursor 16 (ctxZero mW ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Apart cursor desc ctx zero B; decide
  · show Apart cursor 16 slot 32
    unfold Apart cursor slot B; decide
  · intro p hp w
    have := span p hp
    simp only [Within, a0, cursor, B] at w
    unfold B at this
    omega

/-- The readable and writable bytes lie in `[B, zero + 2080)`. -/
theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  rcases hp with r | w
  · rcases r with sh | sl | cu | sp
    · change Within desc (descriptorAt mW desc).size p ∨ Within ctx 64 p ∨
        Within (ctxSha mW ctx) 88 p ∨ Within (ctxZero mW ctx) (65 * 32) p at sh
      rw [size_eq, sha_eq, zero_eq] at sh
      rcases sh with hd | hc | hs | hz
      · change B ≤ p.toNat ∧ p.toNat < B + 120 at hd
        exact ⟨hd.1, Nat.lt_of_lt_of_le hd.2 (Nat.add_le_add_left (by decide : 120 ≤ 0x10000 + 2080) B)⟩
      · change B + 0x200 ≤ p.toNat ∧ p.toNat < B + 0x200 + 64 at hc
        unfold zero; omega
      · change B + 0x300 ≤ p.toNat ∧ p.toNat < B + 0x300 + 88 at hs
        unfold zero; omega
      · change zero ≤ p.toNat ∧ p.toNat < zero + 2080 at hz
        exact ⟨Nat.le_trans (Nat.le_add_right B 0x10000) hz.1, hz.2⟩
    · change B + 0x280 ≤ p.toNat ∧ p.toNat < B + 0x280 + 32 at sl
      unfold zero; omega
    · change B + 0x500 ≤ p.toNat ∧ p.toNat < B + 0x500 + 16 at cu
      unfold zero; omega
    · have := span p sp; unfold zero; omega
  · rcases w with w | ⟨h, -⟩
    · change B + 0x500 ≤ p.toNat ∧ p.toNat < B + 0x500 + 8 at w
      unfold zero; omega
    · rw [writes_false] at h; cases h

theorem adm0 : machine.admissible e0 m0 a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 m0
  apply MachineL.Admissible.ofMachine
  exact admissible _ _ _ (by unfold bound; decide) (by decide)
    (fun x hx => by
      simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (fun p hp => by
      have hp' : readable mW a0 p ∨ writable mW a0 p := by rw [← m0_eq]; exact hp
      have := data_range p hp'
      unfold dataLo dataHi; unfold zero B at this
      omega)

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_encode_value.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, by rw [m0_eq]; exact entryW, adm0⟩

end Ssz.RISCV64.ssz_encode_value.Witness
