import SszProofs.RISCV64.ssz_level_root.Witness

/-! The concrete memory of the RISC-V witness of `ssz_progressive_root`.

Placement as in `MerkleWitness` (base B = 0x80100000), with a progressive `BitList` instead of a
container: the descriptor (one node, kind BitList, `chunks` = `chunksSpine`, 120 bytes) at B, the
`Ctx` at B + 0x200, the `sha` header at B + 0x300, the value at B + 0x400 (a `PartRef` (offset 16,
count 1) and the part byte 1 at B + 0x410), `level` at B + 0x500 as `ssz_value_level` writes it
(packed, one leaf, depth 64, mixin length), the range (0, 0) at B + 0x600, the work area at
B + 0x800 with size word 2120, `out` at B + 0x1100, the 65 zero roots at B + 0x10000. -/

namespace Ssz.RISCV64.ProgWitness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0
open Ssz.Reference
open Ssz.RISCV64.Example (env dataLo dataHi wordData byteOf read8_data)
open Ssz.RISCV64.MerkleWitness (admissibleBig)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def B : Nat := 0x80100000
def desc : Nat := B
def ctx : Nat := B + 0x200
def level : Nat := B + 0x500
def index : Nat := B + 0x580
def range : Nat := B + 0x600
def work : Nat := B + 0x800
def out : Nat := B + 0x1100
def zero : Nat := B + 0x10000

/-- The words: the descriptor, the `Ctx`, the `sha` header, the value, `level`, the work size word. -/
def words : List (Nat × Nat) :=
  [(B, 120), (B + 8, 48), (B + 16, 1), (B + 24, 120),
   (B + 0x30, 6), (B + 0x38, 2 ^ 64 - 8), (B + 0x50, 16), (B + 0x58, 8), (B + 0x60, 24),
   (B + 0x68, 2 ^ 64 - 1), (B + 0x70, 2376),
   (B + 0x200, B + 0x30), (B + 0x208, B + 0x78), (B + 0x220, B + 0x300), (B + 0x228, B + 0x10000),
   (B + 0x300, 88), (B + 0x308, 24), (B + 0x310, 64),
   (B + 0x400, 16), (B + 0x408, 1), (B + 0x410, 1),
   (B + 0x508, 1), (B + 0x510, B + 0x410), (B + 0x518, 1), (B + 0x528, 64), (B + 0x530, 1), (B + 0x538, 1),
   (B + 0x800, 2120)]

def dataF (q : Nat) : BitVec 8 :=
  if zero ≤ q ∧ q < zero + 2080 then Ssz.Reference.ZeroTableBytes.bits[q - zero]?.getD 0 else wordData words q

/-- A memory that evaluates fast on the data window. -/
def mW : Machine.Bytes := fun p =>
  if dataLo ≤ p.toNat ∧ p.toNat < dataHi then dataF p.toNat else byteOf dataF p

theorem env_mem (r : Ssz.RISCV64.Routine) (args : List Nat) : (fun p => (env r args dataF).cpu.mem.read8 p) = mW := by
  funext p
  unfold mW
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

def n0 : TypeNode := ⟨6, 2 ^ 64 - 8, 0, 0, 16, 8, 24, 2 ^ 64 - 1, 2376⟩

def i0 : Builder.Info := ⟨0, 16, 8, 24, 2 ^ 64 - 1, 2120, 1, []⟩

theorem nodes_one : (descriptorAt mW desc).nodesCount = 1 := by decide +kernel
theorem fields_zero : (descriptorAt mW desc).fieldsCount = 0 := by decide +kernel
theorem node_zero : (descriptorAt mW desc).node? 0 = some n0 := by decide +kernel

theorem node_cases (i : Nat) (n : TypeNode) (hn : (descriptorAt mW desc).node? i = some n) : n = n0 := by
  have hi : i < 1 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_one] at h; exact h
    · cases hn
  rcases (show i = 0 by omega) with rfl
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
    rcases (show i = 0 by omega) with rfl
    exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
      rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd rfl h, fun h => absurd h (by decide)⟩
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
      obtain rfl := node_cases i n hn; revert hk; decide
    · intro i n hn hk
      obtain rfl := node_cases i n hn; revert hk; decide

theorem zero_eq : ctxZero mW ctx = zero := by decide +kernel
theorem sha_eq : ctxSha mW ctx = B + 0x300 := by decide +kernel

theorem ctxFor : CtxFor mW ctx desc := by
  refine ⟨by decide, by unfold Fits ctx B; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits B; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

def slot0 : SlotRef := ⟨B + 0x400, B + 0x400, 0⟩

theorem part_off : B + 0x400 + partOffset mW (B + 0x400) = B + 0x410 := by decide +kernel
theorem part_used : partUsed (descriptorAt mW desc) mW 0 (B + 0x410) (partCount mW (B + 0x400)) = 1 := by
  decide +kernel

theorem slotValid : SlotValid (descriptorAt mW desc) mW 0 slot0 := by
  have hn : (descriptorAt mW desc).node? 0 = some n0 := node_zero
  refine ⟨by show 0 < (descriptorAt mW desc).nodesCount; rw [nodes_one]; decide, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0, slot0, formPlace]
    refine ⟨by decide, by decide, fun _ => ?_⟩
    decide +kernel
  · simp only [SlotFits, hn, Option.getD_some, n0, slot0, formPlace, part_off, part_used]
    simp only [Fits]
    decide

theorem L_eq : levelAt mW level = valueLevel (descriptorAt mW desc) mW 0 slot0 := by decide +kernel

theorem span (p : Crypto.Baseline.Address) (hp : slotSpan (descriptorAt mW desc) mW 0 slot0 p) :
    B + 0x400 ≤ p.toNat ∧ p.toNat < B + 0x411 := by
  have hn : (descriptorAt mW desc).node? 0 = some n0 := node_zero
  have h2 : slotSpan (descriptorAt mW desc) mW 0 slot0 p ↔
      (Ssz.Layout.Within (B + 0x400) 16 p ∨ Ssz.Layout.Within (B + 0x410) 1 p) := by
    unfold slotSpan
    simp only [hn, Option.getD_some, n0, slot0, formPlace, part_off, part_used]
    simp
  rw [h2] at hp
  simp only [Ssz.Layout.Within] at hp
  omega

theorem ws_eq : workSize mW work = 2120 := by decide +kernel

theorem levels_le : ((Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 0).map (·.levels)).getD 0 ≤
    Builder.maxLevels := by
  rw [info_zero]; decide

theorem shared (w n : Nat) (h : (B + 0x400 ≤ w ∧ w + n ≤ B + 0x10000 ∧ (w + n ≤ B + 0x300 ∨ B + 0x358 ≤ w))) :
    ApartFromShared mW ctx desc w n := by
  show Apart w n desc (descriptorAt mW desc).size ∧ Apart w n ctx 64 ∧
    Apart w n (ctxSha mW ctx) 88 ∧ Apart w n (ctxZero mW ctx) (65 * 32)
  rw [size_eq, sha_eq, zero_eq]; unfold Apart desc ctx zero B at *; omega

theorem value_apart (w n : Nat) (h : B + 0x411 ≤ w ∨ w + n ≤ B + 0x400) :
    ApartFromValue (descriptorAt mW desc) mW 0 slot0 w n := by
  intro p hp hw
  have := span p hp
  unfold Within at hw
  unfold B at *
  omega

theorem shared_range (p : Crypto.Baseline.Address) (h : sharedReads mW ctx desc p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  change Within desc (descriptorAt mW desc).size p ∨ Within ctx 64 p ∨
    Within (ctxSha mW ctx) 88 p ∨ Within (ctxZero mW ctx) (65 * 32) p at h
  rw [size_eq, sha_eq, zero_eq] at h
  change
    (B ≤ p.toNat ∧ p.toNat < B + 120) ∨
    (B + 0x200 ≤ p.toNat ∧ p.toNat < B + 0x200 + 64) ∨
    (B + 0x300 ≤ p.toNat ∧ p.toNat < B + 0x300 + 88) ∨
    (B + 0x10000 ≤ p.toNat ∧ p.toNat < B + 0x10000 + 65 * 32) at h
  change B ≤ p.toNat ∧ p.toNat < B + 0x10000 + 2080
  omega

theorem sha_range (p : Crypto.Baseline.Address) (h : shaInput mW ctx p) : B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  simp only [shaInput, Within] at h; rw [sha_eq] at h; unfold zero; omega

theorem need_le : workNeed (descriptorAt mW desc) 0 ≤ 2120 := by decide +kernel

end Ssz.RISCV64.ProgWitness
