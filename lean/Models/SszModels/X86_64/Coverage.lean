import SszModels.X86_64.Coverage.EncodeValue
import SszModels.X86_64.Coverage.SerializeSize
import SszModels.X86_64.Coverage.Serialize
import SszModels.X86_64.Coverage.DecodeValue
import SszModels.X86_64.Coverage.DeserializeSize
import SszModels.X86_64.Coverage.Deserialize
import SszModels.X86_64.Coverage.HashPair
import SszModels.X86_64.Coverage.ValueLevel
import SszModels.X86_64.Coverage.ChildLevel
import SszModels.X86_64.Coverage.LevelLeaf
import SszModels.X86_64.Coverage.LevelRoot
import SszModels.X86_64.Coverage.SubtreeRoot
import SszModels.X86_64.Coverage.ProgressiveRoot
import SszModels.X86_64.Coverage.ActiveFieldsWord
import SszModels.X86_64.Coverage.HashTreeRoot
import SszModels.X86_64.Coverage.GetGeneralizedIndex
import SszModels.X86_64.Coverage.BuildProof
import SszModels.X86_64.Coverage.VerifyMerkleProof

/-! Decode coverage of the whole asm-ssz x86-64 image. `Coverage/Check.lean` defines
`Reachable` and the certificate check `Cert`; one generated module per routine
names its instruction starts and checks them in small kernel `decide` parts.
This module combines them and checks the tiling of `.text`. -/
namespace Ssz.X86_64
open X86

/-- Each routine has a checked certificate of instruction starts. -/
theorem routines_cert : ∀ r ∈ routines, ∃ starts, Cert r starts := by
  intro r hr
  simp only [routines, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Coverage.HashPair.cert⟩
  · exact ⟨_, Coverage.ValueLevel.cert⟩
  · exact ⟨_, Coverage.ChildLevel.cert⟩
  · exact ⟨_, Coverage.LevelLeaf.cert⟩
  · exact ⟨_, Coverage.LevelRoot.cert⟩
  · exact ⟨_, Coverage.SubtreeRoot.cert⟩
  · exact ⟨_, Coverage.ProgressiveRoot.cert⟩
  · exact ⟨_, Coverage.ActiveFieldsWord.cert⟩
  · exact ⟨_, Coverage.HashTreeRoot.cert⟩
  · exact ⟨_, Coverage.GetGeneralizedIndex.cert⟩
  · exact ⟨_, Coverage.BuildProof.cert⟩
  · exact ⟨_, Coverage.VerifyMerkleProof.cert⟩
  · exact ⟨_, Coverage.EncodeValue.cert⟩
  · exact ⟨_, Coverage.SerializeSize.cert⟩
  · exact ⟨_, Coverage.Serialize.cert⟩
  · exact ⟨_, Coverage.DecodeValue.cert⟩
  · exact ⟨_, Coverage.DeserializeSize.cert⟩
  · exact ⟨_, Coverage.Deserialize.cert⟩

/-- No undecoded byte is reachable: in every routine, each offset that control
flow reaches from the entry decodes to an instruction inside the routine. -/
theorem image_decodes_fully {r : Routine} (member : r ∈ routines) {off : Nat} (reach : Reachable r off) :
    ∃ width flow, decodeSite r off = some (width, flow) ∧ 0 < width ∧ off + width ≤ r.bytes.size ∧
      ∀ t, flow = .call t → t ∈ entries := by
  obtain ⟨starts, c⟩ := routines_cert r member
  exact cert_decodes c reach

/-- Pieces of `.text` in address order: routine or gap, offset, size. -/
def insertPiece (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: rest => if p.1 ≤ q.1 then p :: q :: rest else q :: insertPiece p rest

def pieces : List (Nat × Nat) :=
  ((routines.map fun r => (r.offset, r.bytes.size)) ++ gaps.map fun g => (g.1, g.2.size)).foldr insertPiece []

def contiguous : Nat → List (Nat × Nat) → Bool
  | pos, [] => pos == zeroHashesOffset
  | pos, (o, n) :: rest => o == pos && 0 < n && contiguous (o + n) rest

/-- Routines and gaps tile `.text` up to the zero table, which ends it. -/
theorem text_tiled : contiguous 0 pieces = true ∧ zeroHashesOffset + zeroHashes.size = textSize ∧
    zeroHashes.size = 65 * 32 := by decide +kernel

/-- `crypto_sha256` call operands sit inside routines, after an `e8` opcode. -/
theorem sha_fields_are_calls : ∀ f ∈ shaFields, ∃ r ∈ routines, r.offset < f ∧ f + 4 ≤ r.offset + r.bytes.size ∧
    r.bytes[f - 1 - r.offset]? = some 0xe8 := by decide +kernel

end Ssz.X86_64
