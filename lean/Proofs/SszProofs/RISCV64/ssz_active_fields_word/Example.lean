import SszProofs.RISCV64.ssz_active_fields_word.Main
import SszProofs.RISCV64.ssz_get_generalized_index.Board
import SszProofs.Reference.ZeroTable

/-! Non-vacuity of the RISC-V `ssz_active_fields_word` contract: one concrete entry meets the
contract entry and the general RISC-V admissible entry (`MachineL.Admissible`).

Placement in the data window of `Board.lean` (base B = 0x80100000): a descriptor at B
(224 bytes) of a progressive container (node 0, `SSZ_CHUNKS_SPINE`) with one `Boolean` field
(node 1, field record 0 at layout position 2), the `Ctx` at B + 0x200, the `sha` header at
B + 0x300, `out` at B + 0x400, the 65 true zero roots at B + 0x10000. -/

namespace Ssz.RISCV64.ssz_active_fields_word.Example

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.ActiveFieldsWord
open Ssz.Contract.L0
open Ssz.RISCV64.Example (env dataLo dataHi wordData admissible InData byteOf read8_data)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def B : Nat := 0x80100000
def desc : Nat := B
def ctx : Nat := B + 0x200
def out : Nat := B + 0x400
def zero : Nat := B + 0x10000
def node : Nat := B + 0x30

/-- The descriptor, the `Ctx` and the `sha` header, as u64 words. -/
def words : List (Nat × Nat) :=
  [(B, 224), (B + 8, 48), (B + 16, 2), (B + 24, 192), (B + 32, 1),
   (B + 0x30, 9), (B + 0x38, 1), (B + 0x48, 1), (B + 0x50, 1), (B + 0x58, 1), (B + 0x60, 1),
   (B + 0x68, 2 ^ 64 - 1), (B + 0x70, 2552),
   (B + 0x78, 2), (B + 0x90, 1), (B + 0x98, 1), (B + 0xa0, 1), (B + 0xa8, 1), (B + 0xb0, 1), (B + 0xb8, 328),
   (B + 0xc0, 1), (B + 0xd8, 512),
   (B + 0x200, B + 0x30), (B + 0x208, B + 0xc0), (B + 0x220, B + 0x300), (B + 0x228, B + 0x10000),
   (B + 0x300, 88), (B + 0x308, 24), (B + 0x310, 64)]

/-- The data bytes: the zero table at `zero`, the words elsewhere. -/
def dataF (q : Nat) : BitVec 8 :=
  if zero ≤ q ∧ q < zero + 2080 then Ssz.Reference.ZeroTableBytes.bits[q - zero]?.getD 0 else wordData words q

def a0 : Args := ⟨ctx, node, out, desc⟩

def e0 : Machine.Env := env Image.ssz_active_fields_word (args a0) dataF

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

def n0 : TypeNode := ⟨9, 1, 0, 1, 1, 1, 1, chunksSpine, 2552⟩
def n1 : TypeNode := ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩
def i0 : Builder.Info := ⟨1, 1, 1, 1, chunksSpine, 2296, 2, [(0, 0, 512)]⟩
def i1 : Builder.Info := ⟨1, 1, 1, 1, 1, 72, 1, []⟩

theorem nodes_two : (descriptorAt mW desc).nodesCount = 2 := by decide +kernel
theorem fields_one : (descriptorAt mW desc).fieldsCount = 1 := by decide +kernel
theorem node_zero : (descriptorAt mW desc).node? 0 = some n0 := by decide +kernel
theorem node_one : (descriptorAt mW desc).node? 1 = some n1 := by decide +kernel
theorem field_zero : (descriptorAt mW desc).fieldsOf n0 = some [⟨1, 0, 0, 512⟩] := by decide +kernel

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
    · exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => by revert h; decide,
        fun _ => ⟨by rw [fields_one]; decide, [⟨1, 0, 0, 512⟩], field_zero,
          fun f hf => by simp at hf; subst hf; rw [nodes_two]; decide, rfl⟩,
        fun _ => Or.inr (Or.inr rfl), fun h => absurd rfl h,
        fun _ _ fs hfs => by
          rw [field_zero] at hfs
          cases hfs
          exact ⟨by decide, by decide⟩⟩
    · exact ⟨n1, i1, node_one, info_one, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => by revert h; decide, fun h => by revert h; decide, fun h => by revert h; decide,
        fun _ => by decide, fun h _ _ _ => absurd h (by decide)⟩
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

theorem entryW : entry mW a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨0, by show 0 < (descriptorAt mW desc).nodesCount; rw [nodes_two]; decide,
    by decide +kernel⟩, by decide +kernel, by decide +kernel, ⟨by decide, by unfold Fits; decide⟩, ?_, ?_⟩
  · unfold Apart a0 out ctx B; decide
  · show Apart out 32 desc (descriptorAt mW desc).size
    rw [size_eq]; unfold Apart out desc B; decide

theorem entry0 : entry m0 a0 := by rw [m0_eq]; exact entryW

theorem adm0 : Adm e0 m0 a0 := by
  apply MachineL.Admissible.ofMachine
  apply admissible _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by rw [← m0_eq]; exact hp
    simp only [readable, writable, descriptorBytes, size_eq, Within, a0] at hp'
    unfold dataLo dataHi
    unfold desc ctx out B at hp'
    omega

/-- The contract entry and the general RISC-V entry assumptions of `ssz_active_fields_word`
hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, entry0, adm0⟩

end Ssz.RISCV64.ssz_active_fields_word.Example
