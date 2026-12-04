import SszProofs.ARM64.ssz_serialize_size.Equal
import SszReference.Contract.ssz_serialize

/-!
`ssz_serialize` on ARM64: its machine (the shared ARM64 machine at text offset 1184), and
its contract entry as the shared facts `L2In` and `Adm` of `ssz_serialize_size/`.
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Serialize
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal equal_at run_all ok_path sIn sAdm size_fit

set_option maxRecDepth 100000

/-- The argument registers X0 to X3. -/
def argList (a : Args) : List Nat := [a.type, a.value, a.scratch, a.serialized]

/-- The machine of `ssz_serialize`: the shared ARM64 machine at text offset 1184. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 1184 argList

/-- The shared admissible entry of `ssz_serialize`. -/
abbrev SAdm (e : Env) (m : Bytes) (a : Args) : Prop :=
  Adm 1184 a.type a.value a.scratch a.serialized (readable m a) (writable m a) e m

section
variable {e : Env} {m : Bytes} {a : Args}

theorem sAdm (adm : machine.admissible e m a) : SAdm e m a := adm

theorem sIn (he : entry m a) : L2In m a.type a.value a.scratch (readable m a) (writable m a) := by
  obtain ⟨tv, ef, sb, _, _, _, _, ⟨hS1, hS2⟩, ⟨hC1, hC2⟩, dend⟩ := id he
  refine ⟨tv, ef, sb, ⟨hC1, hC2⟩, dend, fun p hp => Or.inl hp, fun p hp => Or.inr (Or.inl hp),
    fun p hp => Or.inr (Or.inr (Or.inl hp)), fun p hp => Or.inr hp, ?_, ?_⟩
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

theorem out_fit (he : entry m a) : a.serialized + outSize m a < 2 ^ 64 := he.2.2.2.2.2.1
theorem out_ge (he : entry m a) : 8 ≤ outSize m a := he.2.2.2.2.1
theorem out8 (he : entry m a) : a.serialized % 8 = 0 := he.2.2.2.1

/-- `serialized` and `scratch` are apart. -/
theorem out_scr (he : entry m a) : Ssz.Layout.Apart a.serialized (outSize m a) a.scratch (scratchSize m a.scratch) :=
  he.2.2.2.2.2.2.1

end

end Ssz.ARM64.ssz_serialize
