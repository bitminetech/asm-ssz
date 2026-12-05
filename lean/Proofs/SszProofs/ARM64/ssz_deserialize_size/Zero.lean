import SszProofs.ARM64.MerkleRecCall
import SszProofs.Reference.ZeroTable

/-!
The zero table inside the loaded text: memory that holds the linked asm-ssz text at
`base` holds, at `base + 8400`, the roots of the all-zero trees of depth 0 to 64
(`ZeroTable`). The 2080 table bytes of the object words are compared with
`Ssz.Reference.ZeroTableBytes.bits` once by the kernel (`table_bits`).
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Ssz.ARM64.MerkleRec Crypto.ARM64.Imported

set_option maxRecDepth 100000

/-- The table bytes of the object words (words 2100 to 2619). -/
def tableBits : List (BitVec 8) := ((textWords.toList.drop 2100).map Program.wordToBytesLE).flatten

theorem table_bits : tableBits = Ssz.Reference.ZeroTableBytes.bits := by decide +kernel

theorem wbl_len (w : BitVec 32) : (Program.wordToBytesLE w).length = 4 := rfl

/-- Byte `4 j + r` of a word list. -/
theorem bytes_at (ws : List (BitVec 32)) (j r : Nat) (hr : r < 4) :
    (ws.map Program.wordToBytesLE).flatten[4 * j + r]? = (ws[j]?).bind fun w => (Program.wordToBytesLE w)[r]? :=
  by
  have h := Ssz.Proofs.Reference.ZeroTable.getElem?_flatten_uniform 4 (ws.map Program.wordToBytesLE)
    (fun l hl => by
      simp only [List.mem_map] at hl
      obtain ⟨w, _, rfl⟩ := hl
      rfl) j r hr
  rw [h, List.getElem?_map]
  cases ws[j]? <;> rfl

theorem textWords_toList_length : textWords.toList.length = 2620 := by
  rw [Array.length_toList, textWords_size]

/-- A code byte of the table: the object byte. -/
theorem code_table (base sha : BitVec 64) (k : Nat) (hk : k < 2080) :
    (program base sha).code[8400 + k]? = tableBits[k]? := by
  have e1 : 8400 + k = 4 * (2100 + k / 4) + k % 4 := by omega
  have e2 : k = 4 * (k / 4) + k % 4 := by omega
  have hc : (program base sha).code = ((linkedWords base sha).map Program.wordToBytesLE).flatten := by
    simp only [program, Program.ofWords, List.flatMap_def]
  have h2 := bytes_at (textWords.toList.drop 2100) (k / 4) (k % 4) (by omega)
  rw [← e2] at h2
  rw [hc, e1, bytes_at _ _ _ (by omega), tableBits, h2]
  have hi : 2100 + k / 4 < textWords.size := by rw [textWords_size]; omega
  have hl : 2100 + k / 4 < (linkedWords base sha).length := by rw [linkedWords_length]; exact hi
  have hp : relocations.any (·.offset == 4 * (2100 + k / 4)) = false := by
    simp only [relocations, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    constructor <;> (intro h; omega)
  rw [List.getElem?_eq_getElem hl, linkedWords_plain base sha _ hi hp, List.getElem?_drop,
    List.getElem?_eq_getElem (by rw [textWords_toList_length]; omega)]
  simp only [Option.bind_some, Array.getElem_toList]
  rw [getElem!_pos textWords (2100 + k / 4) hi]

/-- Memory holding the linked text at `base` holds the zero table at `base + 8400`. -/
theorem zero_table {base sha : BitVec 64} {M : Arm64.Memory} (l : (program base sha).CodeLoaded M)
    (fits : base.toNat + textBytes ≤ 2 ^ 64) (mc : Crypto.Baseline.Memory)
    (hmc : ∀ k, k < 2080 → mc (base + BitVec.ofNat 64 (8400 + k)) = M.read8 (base + BitVec.ofNat 64 (8400 + k))) :
    Ssz.Layout.ZeroTable mc (base.toNat + 8400) := by
  have tb : textBytes = 10480 := rfl
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_list mc _ tableBits table_bits
    (by unfold Ssz.Layout.Fits; omega)
  intro i hi
  have hlen : 8400 + i < (program base sha).code.length := by rw [lib_length]; omega
  have ad : Ssz.Layout.addr (base.toNat + 8400 + i) = base + BitVec.ofNat 64 (8400 + i) := by
    unfold Ssz.Layout.addr; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ad, hmc i hi, ← code_table base sha i hi, List.getElem?_eq_getElem hlen]
  rw [codeLoaded_iff] at l
  exact congrArg some ((l.2.2 _ hlen).1).symm

end Ssz.ARM64.ssz_deserialize_size
