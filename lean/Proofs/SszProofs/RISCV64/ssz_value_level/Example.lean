import SszProofs.RISCV64.ssz_value_level.Main
import SszProofs.RISCV64.ssz_get_generalized_index.Board
import SszProofs.Reference.ZeroTable

/-! Non-vacuity of the RISC-V `ssz_value_level` contract: one concrete entry meets the
contract entry and the general RISC-V admissible entry (`MachineL.Admissible`).

Placement in the data window of `Board.lean` (base B = 0x80100000): a descriptor of one
`Boolean` node at B (120 bytes), the `Ctx` at B + 0x200 (nodes B + 0x30, fields B + 0x78,
write 0, sha B + 0x300, zero B + 0x10000), the slot at B + 0x280 (`SSZ_FORM_PLACE`, the
value byte at B + 0x400), the `sha` ByteList header at B + 0x300, `level` at B + 0x500,
the 65 true zero roots (`ZeroTableBytes.bits`) at B + 0x10000. -/

namespace Ssz.RISCV64.ssz_value_level.Example

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.ValueLevel
open Ssz.Contract.L0
open Ssz.RISCV64.Example (env dataLo dataHi wordData admissible InData byteOf read8_data)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def B : Nat := 0x80100000
def desc : Nat := B
def ctx : Nat := B + 0x200
def slot : Nat := B + 0x280
def level : Nat := B + 0x500
def zero : Nat := B + 0x10000
def node : Nat := B + 0x30

/-- The descriptor, the `Ctx`, the slot and the `sha` header, as u64 words. -/
def words : List (Nat × Nat) :=
  [(B, 120), (B + 8, 48), (B + 16, 1), (B + 24, 120),
   (B + 0x30, 2), (B + 0x48, 1), (B + 0x50, 1), (B + 0x58, 1), (B + 0x60, 1), (B + 0x68, 1), (B + 0x70, 328),
   (B + 0x200, B + 0x30), (B + 0x208, B + 0x78), (B + 0x220, B + 0x300), (B + 0x228, B + 0x10000),
   (B + 0x280, B + 0x400), (B + 0x288, B + 0x400),
   (B + 0x300, 88), (B + 0x308, 24), (B + 0x310, 64)]

/-- The data bytes: the zero table at `zero`, the words elsewhere. -/
def dataF (q : Nat) : BitVec 8 :=
  if zero ≤ q ∧ q < zero + 2080 then Ssz.Reference.ZeroTableBytes.bits[q - zero]?.getD 0 else wordData words q

def a0 : Args := ⟨ctx, node, slot, level, desc⟩

def e0 : Machine.Env := env Image.ssz_value_level (args a0) dataF

def m0 : Bytes := fun p => e0.cpu.mem.read8 p

/-- A memory that equals `m0` and evaluates fast on the data window. -/
def mW : Bytes := fun p =>
  if dataLo ≤ p.toNat ∧ p.toNat < dataHi then dataF p.toNat else byteOf dataF p

theorem m0_eq : m0 = mW := by
  funext p
  unfold m0 mW
  split
  · next h => exact read8_data _ h
  · rfl

theorem zeroTable : ZeroTable mW zero := by
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bits mW zero (by unfold Fits zero B; omega)
  intro i hi
  have v : (Ssz.Layout.addr (zero + i)).toNat = zero + i := by
    simp only [Ssz.Layout.addr, BitVec.toNat_ofNat]; unfold zero B; omega
  have hl : i < Ssz.Reference.ZeroTableBytes.bits.length := by
    rw [Ssz.Proofs.Reference.ZeroTable.bits_length]; exact hi
  unfold mW dataF
  rw [v, if_pos (by unfold dataLo dataHi zero B; omega), if_pos (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hl]
  rfl

def n0 : TypeNode := ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩
def i0 : Builder.Info := ⟨1, 1, 1, 1, 1, 72, 1, []⟩

theorem nodes_one : (descriptorAt mW desc).nodesCount = 1 := by decide +kernel
theorem node_zero : (descriptorAt mW desc).node? 0 = some n0 := by decide +kernel

theorem node_only (i : Nat) (n : TypeNode) (hn : (descriptorAt mW desc).node? i = some n) : n = n0 := by
  have hi : i < 1 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_one] at h; exact h
    · cases hn
  have : i = 0 := by omega
  subst this
  rw [node_zero] at hn; cases hn; rfl

theorem info_zero : Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 0 = some i0 := by
  decide +kernel

theorem size_eq : (descriptorAt mW desc).size = 120 := by decide +kernel

theorem dvalid : DescriptorValid mW desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_one] at hi
    have : i = 0 := by omega
    subst this
    exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
      rfl, fun h => by revert h; decide, fun h => by revert h; decide,
      fun h => absurd h (by decide), fun _ => by decide, fun h => absurd h (by decide)⟩
  · exact ⟨i0, info_zero, by decide⟩
  · have hs : (descriptorAt mW desc).rootDesc.isSome = true := by decide +kernel
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d, hd, by
      have : (descriptorAt mW desc).rootDesc.map (fun d => decide (d.wellFormed = .ok ())) = some true := by
        decide +kernel
      rw [hd] at this
      simpa using this⟩
  · refine ⟨?_, ?_⟩
    · intro i _ n hn hk
      have e := node_only i n hn; subst e; revert hk; decide
    · intro i n hn hk
      have e := node_only i n hn; subst e; revert hk; decide

theorem zero_eq : ctxZero mW ctx = zero := by decide +kernel
theorem sha_eq : ctxSha mW ctx = B + 0x300 := by decide +kernel

theorem ctxFor : CtxFor mW ctx desc := by
  refine ⟨by decide, by unfold Fits ctx B; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits B; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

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

theorem entryW : entry mW a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨0, by show 0 < (descriptorAt mW desc).nodesCount; rw [nodes_one]; decide,
    by decide +kernel⟩, by decide, by unfold Fits; decide, slotValid, by decide,
    by unfold Fits; decide, ?_, ?_, ?_⟩
  · show Apart level levelSize desc (descriptorAt mW desc).size ∧ Apart level levelSize ctx 64 ∧
      Apart level levelSize (ctxSha mW ctx) 88 ∧ Apart level levelSize (ctxZero mW ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Apart levelSize level desc ctx zero B; decide
  · show Apart level levelSize slot 32
    unfold Apart levelSize level slot B; decide
  · intro p hp w
    have := span p hp
    simp only [Within, levelSize, a0, level, B] at w
    unfold B at this
    omega

theorem entry0 : entry m0 a0 := by rw [m0_eq]; exact entryW

/-- The readable and writable bytes lie in `[B, zero + 2080)`. -/
theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  rcases hp with r | w
  · rcases r with sh | sl | sp
    · rcases sh with d | c | s | z
      · change Within desc (descriptorAt mW desc).size p at d
        rw [size_eq] at d
        unfold Within desc zero B at *
        omega
      · change Within ctx 64 p at c
        unfold Within ctx zero B at *
        omega
      · change Within (ctxSha mW ctx) 88 p at s
        rw [sha_eq] at s
        unfold Within zero B at *
        omega
      · change Within (ctxZero mW ctx) (65 * 32) p at z
        rw [zero_eq] at z
        unfold Within zero B at *
        omega
    · change Within slot 32 p at sl
      unfold Within slot zero at *
      omega
    · have := span p sp; unfold zero; omega
  · change Within level 96 p at w
    unfold Within level zero B at *
    omega

theorem adm0 : Adm e0 m0 a0 := by
  apply MachineL.Admissible.ofMachine
  apply admissible _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by rw [← m0_eq]; exact hp
    have := data_range p hp'
    unfold dataLo dataHi; unfold zero B at this
    omega

/-- The contract entry and the general RISC-V entry assumptions of `ssz_value_level`
hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, entry0, adm0⟩

end Ssz.RISCV64.ssz_value_level.Example
