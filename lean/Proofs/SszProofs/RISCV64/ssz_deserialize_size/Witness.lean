import SszProofs.RISCV64.ssz_deserialize_size.Main
import SszProofs.RISCV64.ssz_level_root.Witness

/-! Non-vacuity of the RISC-V `ssz_deserialize_size` contract: one concrete entry meets the
contract entry and the admissible entry of the machine of `ssz_deserialize_size.equal`.

The memory of `ssz_level_root.Witness` (`MerkleWitness.mW`) with a serialized `ByteList` added:
the descriptor of a container with one `Boolean` field at B; the scratch at B + 0x800 (its size
word is 512); `size` at B + 0xa00; the `ByteList` at B + 0xc00 (size 32, offset 24, count 1,
the byte 0). -/

namespace Ssz.RISCV64.ssz_deserialize_size.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.Contract.DeserializeSize
open Ssz.Reference
open Ssz.RISCV64.MerkleWitness (B desc mW dataF zero admissibleBig)
open Ssz.RISCV64.Example (dataLo dataHi env wordData read8_data byteOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def serialized : Nat := B + 0xc00
def scratch : Nat := B + 0x800
def size : Nat := B + 0xa00

def wordsD : List (Nat × Nat) :=
  Ssz.RISCV64.MerkleWitness.words ++ [(serialized, 32), (serialized + 8, 24), (serialized + 16, 1)]

def dataD (q : Nat) : BitVec 8 :=
  if zero ≤ q ∧ q < zero + 2080 then Ssz.Reference.ZeroTableBytes.bits[q - zero]?.getD 0 else wordData wordsD q

def mD : Machine.Bytes := fun p =>
  if dataLo ≤ p.toNat ∧ p.toNat < dataHi then dataD p.toNat else byteOf dataD p

theorem env_memD (r : Ssz.RISCV64.Routine) (args : List Nat) : (fun p => (env r args dataD).cpu.mem.read8 p) = mD := by
  funext p
  unfold mD
  split
  · next h => exact read8_data _ h
  · rfl

def a0 : Args := ⟨desc, serialized, scratch, size⟩

def e0 : Machine.Env := env Image.ssz_deserialize_size (args a0) dataD

theorem wd_same (q : Nat) (hq : q < serialized) : wordData wordsD q = wordData Ssz.RISCV64.MerkleWitness.words q := by
  unfold wordData wordsD
  rw [List.find?_append]
  have : ([(serialized, 32), (serialized + 8, 24), (serialized + 16, 1)] : List (Nat × Nat)).find?
      (fun w => decide (w.1 ≤ q ∧ q < w.1 + 8)) = none := by
    simp only [List.find?_cons, List.find?_nil]
    have h1 : ¬(serialized ≤ q ∧ q < serialized + 8) := by omega
    have h2 : ¬(serialized + 8 ≤ q ∧ q < serialized + 8 + 8) := by omega
    have h3 : ¬(serialized + 16 ≤ q ∧ q < serialized + 16 + 8) := by omega
    simp [h1, h2, h3]
  rw [this]
  cases (Ssz.RISCV64.MerkleWitness.words.find? (fun w => decide (w.1 ≤ q ∧ q < w.1 + 8))) <;> rfl

theorem agreeD : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes mW desc) mW mD := by
  intro p hp
  have h : Within desc (descriptorAt mW desc).size p := hp
  rw [Ssz.RISCV64.MerkleWitness.size_eq] at h
  unfold Within desc B at h
  have hdata : dataLo ≤ p.toNat ∧ p.toNat < dataHi := by unfold dataLo dataHi; omega
  have hz : ¬(zero ≤ p.toNat ∧ p.toNat < zero + 2080) := by unfold zero B; omega
  have hq : p.toNat < serialized := by unfold serialized B; omega
  simp only [mD, mW, dataD, dataF, if_pos hdata, if_neg hz, wd_same _ hq]

theorem ss_eq : scratchSize mD scratch = 512 := by decide +kernel
theorem dsz_eq : (descriptorAt mD desc).size = 224 := by decide +kernel
theorem bl_eq : byteListSize mD serialized = 32 ∧ byteListOffset mD serialized = 24 ∧ byteListCount mD serialized = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem entryW : entry mD a0 := by
  refine ⟨Ssz.Proofs.Reference.Frame.descriptorValid_frame Ssz.RISCV64.MerkleWitness.dvalid agreeD, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold ByteListHeader
    show serialized % 8 = 0 ∧ 24 ≤ byteListOffset mD serialized ∧ byteListOffset mD serialized % 8 = 0 ∧
      byteListOffset mD serialized + byteListCount mD serialized ≤ byteListSize mD serialized ∧
      Fits serialized (byteListSize mD serialized)
    rw [bl_eq.1, bl_eq.2.1, bl_eq.2.2]; unfold Fits serialized B; decide
  · unfold ScratchBuffer
    refine ⟨by show scratch % 8 = 0; unfold scratch B; decide, ?_, ?_⟩
    · show 8 ≤ scratchSize mD scratch; rw [ss_eq]; decide
    · show scratch + scratchSize mD scratch ≤ 2 ^ 64; rw [ss_eq]; unfold scratch B; decide
  · show size % 8 = 0; unfold size B; decide
  · show Fits size 8; unfold Fits size B; decide
  · show Apart size 8 scratch (scratchSize mD scratch)
    rw [ss_eq]; unfold Apart size scratch B; decide
  · show Apart size 8 desc (descriptorAt mD desc).size
    rw [dsz_eq]; unfold Apart size desc B; decide
  · show Apart size 8 serialized (byteListSize mD serialized)
    rw [bl_eq.1]; unfold Apart size serialized B; decide
  · show Apart scratch (scratchSize mD scratch) desc (descriptorAt mD desc).size
    rw [ss_eq, dsz_eq]; unfold Apart scratch desc B; decide
  · show Apart scratch (scratchSize mD scratch) serialized (byteListSize mD serialized)
    rw [ss_eq, bl_eq.1]; unfold Apart scratch serialized B; decide
  · show serialized + byteListOffset mD serialized + byteListCount mD serialized ≤ 2 ^ 56
    rw [bl_eq.2.1, bl_eq.2.2]; unfold serialized B; decide
  · show desc + (descriptorAt mD desc).size < 2 ^ 64
    rw [dsz_eq]; unfold desc B; decide

theorem data_range (p : Crypto.Baseline.Address) (hp : readable mD a0 p ∨ writable mD a0 p) :
    B ≤ p.toNat ∧ p.toNat < B + 0x1000 := by
  rcases hp with r | w
  · rcases r with d | s | s2 | s3
    · have h : Within desc (descriptorAt mD desc).size p := d
      rw [dsz_eq] at h; unfold Within desc at h; omega
    · simp only [Within, a0, serialized] at s; omega
    · have h : Within (serialized + byteListOffset mD serialized) (byteListCount mD serialized) p := s2
      rw [bl_eq.2.1, bl_eq.2.2] at h; unfold Within serialized at h; omega
    · simp only [Within, a0, scratch] at s3; omega
  · rcases w with r | s
    · simp only [Within, a0, size] at r; omega
    · have h : Within scratch (scratchSize mD scratch) p := s
      rw [ss_eq] at h; unfold Within scratch at h; omega

theorem adm0 : machine.admissible e0 mD a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 mD
  rw [← env_memD Image.ssz_deserialize_size (args a0)]
  apply admissibleBig _ _ _ (by unfold bound; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mD a0 p ∨ writable mD a0 p := by
      rw [← env_memD Image.ssz_deserialize_size (args a0)]; exact hp
    have := data_range p hp'
    unfold dataLo dataHi; unfold B at this
    omega

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_deserialize_size.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, mD, a0, entryW, adm0⟩

end Ssz.RISCV64.ssz_deserialize_size.Witness
