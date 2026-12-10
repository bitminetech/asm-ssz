import SszProofs.RISCV64.ssz_child_level.Main
import SszProofs.RISCV64.ssz_get_generalized_index.Board
import SszProofs.Reference.ZeroTable

/-! Non-vacuity of the RISC-V `ssz_child_level` contract: one concrete entry meets the
contract entry and the general RISC-V admissible entry (`MachineL.Admissible`).

Placement in the data window of `Board.lean` (base B = 0x80100000): a descriptor at B
(224 bytes) of a container (node 0) with one `Boolean` field (node 1, field record 0),
the `Ctx` at B + 0x200, the `sha` header at B + 0x300, the container value (one byte) at
B + 0x400, `level` at B + 0x500 exactly as `valueLevel` writes it for that value
(`SSZ_MODE_FIELDS`, one leaf), `index` = 0 at B + 0x580, `child` at B + 0x600, the 65 true
zero roots at B + 0x10000. -/

namespace Ssz.RISCV64.ssz_child_level.Example

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.ChildLevel
open Ssz.Contract.L0
open Ssz.Reference
open Ssz.RISCV64.Example (env dataLo dataHi wordData admissible InData byteOf read8_data)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def B : Nat := 0x80100000
def desc : Nat := B
def ctx : Nat := B + 0x200
def level : Nat := B + 0x500
def index : Nat := B + 0x580
def child : Nat := B + 0x600
def zero : Nat := B + 0x10000

/-- The descriptor, the `Ctx`, the `sha` header and `level`, as u64 words. -/
def words : List (Nat × Nat) :=
  [(B, 224), (B + 8, 48), (B + 16, 2), (B + 24, 192), (B + 32, 1),
   (B + 0x30, 9), (B + 0x38, 1), (B + 0x48, 1), (B + 0x50, 1), (B + 0x58, 1), (B + 0x60, 1), (B + 0x68, 1),
   (B + 0x70, 504),
   (B + 0x78, 2), (B + 0x90, 1), (B + 0x98, 1), (B + 0xa0, 1), (B + 0xa8, 1), (B + 0xb0, 1), (B + 0xb8, 328),
   (B + 0xc0, 1),
   (B + 0x200, B + 0x30), (B + 0x208, B + 0xc0), (B + 0x220, B + 0x300), (B + 0x228, B + 0x10000),
   (B + 0x300, 88), (B + 0x308, 24), (B + 0x310, 64),
   (B + 0x500, 3), (B + 0x508, 1), (B + 0x510, B + 0x30), (B + 0x518, B + 0x400)]

/-- The data bytes: the zero table at `zero`, the words elsewhere. -/
def dataF (q : Nat) : BitVec 8 :=
  if zero ≤ q ∧ q < zero + 2080 then Ssz.Reference.ZeroTableBytes.bits[q - zero]?.getD 0 else wordData words q

def a0 : Args := ⟨ctx, level, index, child, desc, 0, ⟨B + 0x400, B + 0x400, 0⟩⟩

def e0 : Machine.Env := env Image.ssz_child_level (args a0) dataF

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

def n0 : TypeNode := ⟨9, 1, 0, 1, 1, 1, 1, 1, 504⟩
def n1 : TypeNode := ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩
def i0 : Builder.Info := ⟨1, 1, 1, 1, 1, 248, 2, [(0, 0, 0)]⟩
def i1 : Builder.Info := ⟨1, 1, 1, 1, 1, 72, 1, []⟩

theorem nodes_two : (descriptorAt mW desc).nodesCount = 2 := by decide +kernel
theorem fields_one : (descriptorAt mW desc).fieldsCount = 1 := by decide +kernel
theorem node_zero : (descriptorAt mW desc).node? 0 = some n0 := by decide +kernel
theorem node_one : (descriptorAt mW desc).node? 1 = some n1 := by decide +kernel
theorem field_zero : (descriptorAt mW desc).fieldsOf n0 = some [⟨1, 0, 0, 0⟩] := by decide +kernel

theorem node_cases (i : Nat) (n : TypeNode) (hn : (descriptorAt mW desc).node? i = some n) : n = n0 ∨ n = n1 := by
  have hi : i < 2 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_two] at h; exact h
    · cases hn
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [node_zero] at hn; cases hn; exact Or.inl rfl
  · rw [node_one] at hn; cases hn; exact Or.inr rfl

theorem info_zero : Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 0 = some i0 := by
  decide +kernel
theorem info_one : Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 1 = some i1 := by
  decide +kernel

theorem size_eq : (descriptorAt mW desc).size = 224 := by decide +kernel

theorem dvalid : DescriptorValid mW desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_two] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => by revert h; decide,
        fun _ => ⟨by rw [fields_one]; decide, [⟨1, 0, 0, 0⟩], field_zero,
          fun f hf => by simp at hf; subst hf; rw [nodes_two]; decide, rfl⟩,
        fun h => absurd h (by decide), fun _ => by decide, fun _ h => absurd h (by decide)⟩
    · exact ⟨n1, i1, node_one, info_one, rfl, rfl, rfl, rfl, rfl,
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
      rcases node_cases i n hn with rfl | rfl <;> revert hk <;> decide
    · intro i n hn hk
      rcases node_cases i n hn with rfl | rfl <;> revert hk <;> decide

theorem zero_eq : ctxZero mW ctx = zero := by decide +kernel
theorem sha_eq : ctxSha mW ctx = B + 0x300 := by decide +kernel

theorem ctxFor : CtxFor mW ctx desc := by
  refine ⟨by decide, by unfold Fits ctx B; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits B; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

theorem slotValid : SlotValid (D mW a0) mW 0 ⟨B + 0x400, B + 0x400, 0⟩ := by
  have hn : (D mW a0).node? 0 = some n0 := node_zero
  refine ⟨by show 0 < (descriptorAt mW desc).nodesCount; rw [nodes_two]; decide, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0]; decide
  · simp only [SlotFits, hn, Option.getD_some, Fits, n0, B]; decide

/-- `level` holds exactly the `Level` that `valueLevel` gives for the container value. -/
theorem L_eq : L mW a0 = valueLevel (D mW a0) mW 0 ⟨B + 0x400, B + 0x400, 0⟩ := by decide +kernel

theorem span (p : Crypto.Baseline.Address) (hp : slotSpan (D mW a0) mW 0 ⟨B + 0x400, B + 0x400, 0⟩ p) :
    B + 0x400 ≤ p.toNat ∧ p.toNat < B + 0x401 := by
  have hn : (D mW a0).node? 0 = some n0 := node_zero
  simp only [slotSpan, hn, Option.getD_some, Within, n0] at hp
  rw [if_pos (by decide), if_pos (by decide)] at hp
  exact ⟨hp.1, by omega⟩

theorem entryW : entry mW a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨slotValid, Or.inl L_eq⟩, by decide, by unfold Fits; decide, by decide,
    by unfold Fits; decide, by decide +kernel, by decide +kernel, by decide, by unfold Fits; decide,
    by unfold Apart levelSize; decide, by unfold Apart levelSize; decide, ?_, ?_, ?_, ?_⟩
  · show Apart child levelSize desc (descriptorAt mW desc).size ∧ Apart child levelSize ctx 64 ∧
      Apart child levelSize (ctxSha mW ctx) 88 ∧ Apart child levelSize (ctxZero mW ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Apart levelSize child desc ctx zero B; decide
  · show Apart level levelSize desc (descriptorAt mW desc).size ∧ Apart level levelSize ctx 64 ∧
      Apart level levelSize (ctxSha mW ctx) 88 ∧ Apart level levelSize (ctxZero mW ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Apart levelSize level desc ctx zero B; decide
  · intro p hp w
    have := span p hp
    simp only [Within, levelSize, a0, child, B] at w
    unfold B at this
    omega
  · intro p hp w
    have := span p hp
    simp only [Within, levelSize, a0, level, B] at w
    unfold B at this
    omega

theorem entry0 : entry m0 a0 := by rw [m0_eq]; exact entryW

private theorem sharedRange (m : Bytes) (p : Crypto.Baseline.Address)
    (hd : (descriptorAt m desc).size = 224)
    (hs : ctxSha m ctx = B + 0x300)
    (hz : ctxZero m ctx = zero)
    (h : sharedReads m ctx desc p) : B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  change Within desc (descriptorAt m desc).size p ∨ Within ctx 64 p ∨
    Within (ctxSha m ctx) 88 p ∨ Within (ctxZero m ctx) (65 * 32) p at h
  rw [hd, hs, hz] at h
  change
    (B ≤ p.toNat ∧ p.toNat < B + 224) ∨
    (B + 0x200 ≤ p.toNat ∧ p.toNat < B + 0x200 + 64) ∨
    (B + 0x300 ≤ p.toNat ∧ p.toNat < B + 0x300 + 88) ∨
    (B + 0x10000 ≤ p.toNat ∧ p.toNat < B + 0x10000 + 65 * 32) at h
  change B ≤ p.toNat ∧ p.toNat < B + 0x10000 + 2080
  omega

/-- The readable and writable bytes lie in `[B, zero + 2080)`. -/
theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  rcases hp with r | w
  · rcases r with sh | sl | ix | sp
    · exact sharedRange mW p size_eq sha_eq zero_eq sh
    · simp only [Within, a0, level, levelSize] at sl; unfold zero; omega
    · simp only [Within, a0, index] at ix; unfold zero; omega
    · have := span p sp; unfold zero; omega
  · rcases w with c | wb
    · simp only [Within, a0, child, levelSize] at c; unfold zero B at *; omega
    · simp only [walkBytes, Within, a0, level] at wb; unfold zero B at *; omega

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

/-- The contract entry and the general RISC-V entry assumptions of `ssz_child_level`
hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, entry0, adm0⟩

end Ssz.RISCV64.ssz_child_level.Example
