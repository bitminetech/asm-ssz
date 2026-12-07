import SszProofs.ARM64.ssz_serialize_size.Small
import SszReference.Contract.ssz_serialize_size
import SszProofs.Reference.EncodeComposes

/-!
`ssz_serialize_size` on ARM64: its machine (the shared ARM64 machine at text offset 4608),
and its contract entry as the shared facts `L2In` and `Adm`.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.SerializeSize

set_option maxRecDepth 100000

/-- The argument registers X0 to X3. -/
def argList (a : Args) : List Nat := [a.type, a.value, a.scratch, a.size]

/-- The machine of `ssz_serialize_size`: the shared ARM64 machine at text offset 4608. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 4608 argList

section
variable {e : Env} {m : Bytes} {a : Args}

theorem sAdm (adm : machine.admissible e m a) :
    Adm 4608 a.type a.value a.scratch a.size (readable m a) (writable m a) e m := adm

theorem sIn (he : entry m a) : L2In m a.type a.value a.scratch (readable m a) (writable m a) := by
  obtain ⟨tv, sb, _, _, _, ⟨hS1, hS2⟩, ⟨hC1, hC2⟩, dend, ve⟩ := id he
  refine ⟨tv, ve, sb, ⟨hC1, hC2⟩, dend, fun p hp => Or.inl hp, fun p hp => Or.inr (Or.inl hp),
    fun p hp => Or.inr (Or.inr hp), fun p hp => Or.inr hp, ?_, ?_⟩
  · intro p hp hw
    unfold descriptorBytes Ssz.Layout.Within at hp
    unfold Ssz.Layout.Apart at hS1 hC1
    rcases hw with hw | hw
    · unfold Ssz.Layout.Within at hw; omega
    · unfold scratchBytes Ssz.Layout.Within at hw; omega
  · intro p hp hw
    rcases hw with hw | hw
    · exact hS2 p hp hw
    · exact hC2 p hp hw

theorem size_fit (he : entry m a) : a.size + 8 ≤ 2 ^ 64 := he.2.2.2.1

end

end Ssz.ARM64.ssz_serialize_size
