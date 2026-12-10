import SszProofs.RISCV64.ssz_get_generalized_index.Main
import SszProofs.RISCV64.ssz_get_generalized_index.Board

/-! Non-vacuity of the RISC-V `ssz_get_generalized_index` contract: one concrete entry
(a descriptor of one `uint64` node, an empty path, a `gindex` buffer) meets both the
contract entry and the RISC-V admissible entry assumptions. -/

namespace Ssz.RISCV64.ssz_get_generalized_index.Example

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.GetGeneralizedIndex
open Ssz.RISCV64.Example (env dataLo dataHi wordData admissible InData byteOf read8_data cpuMem)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def descA : Nat := 0x80100000
def pathA : Nat := 0x80100100
def gixA : Nat := 0x80100200

/-- The descriptor (one `uint64` node: size 120, nodes at 48, no fields), and the path header. -/
def words : List (Nat × Nat) :=
  [(descA, 120), (descA + 8, 48), (descA + 16, 1), (descA + 24, 120),
   (descA + 48, kindUint), (descA + 56, 8), (descA + 72, 8), (descA + 80, 8), (descA + 88, 8), (descA + 96, 8),
   (descA + 104, 1), (descA + 112, 328),
   (pathA, 24), (pathA + 8, 24)]

def a0 : Args := ⟨descA, pathA, gixA⟩

def e0 : Machine.Env := env Image.ssz_get_generalized_index (args a0) (wordData words)

def m0 : Bytes := fun p => e0.cpu.mem.read8 p

/-- A memory that equals `m0` and evaluates fast on the data window. -/
def mW : Bytes := fun p =>
  if dataLo ≤ p.toNat ∧ p.toNat < dataHi then wordData words p.toNat else byteOf (wordData words) p

theorem m0_eq : m0 = mW := by
  funext p
  unfold m0 mW
  split
  · next h => exact read8_data _ h
  · rfl

def node0 : TypeNode := ⟨kindUint, 8, 0, 8, 8, 8, 8, 1, 328⟩

def info0 : Builder.Info :=
  Builder.finish 8 8 8 1 none [] [] []

theorem hsize : (descriptorAt mW descA).size = 120 := by decide +kernel
theorem hcount : (descriptorAt mW descA).nodesCount = 1 := by decide +kernel
theorem hroot : (descriptorAt mW descA).root = 0 := by decide +kernel
theorem hnode : (descriptorAt mW descA).node? 0 = some node0 := by decide +kernel
theorem hinfo : Builder.info (descriptorAt mW descA) (descriptorAt mW descA).fuel 0 = some info0 := by decide +kernel

theorem valid : DescriptorValid mW descA := by
  refine ⟨by decide, by unfold Fits; rw [hsize]; decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by rw [hroot, hcount]; decide, ?_, ⟨info0, by rw [hroot]; exact hinfo, by decide⟩,
    ⟨.uint 8, ?_, rfl⟩, ?_⟩
  · intro i hi
    rw [hcount] at hi
    have : i = 0 := by omega
    subst this
    refine ⟨node0, info0, hnode, hinfo, rfl, rfl, rfl, rfl, rfl, by decide +kernel, ?_, ?_,
      fun h => absurd h (by decide), fun _ => by decide, fun h => absurd h (by decide)⟩
    · intro h; simp [node0, kindUint, kindVector, kindList] at h
    · intro h; simp [node0, kindUint, kindContainer] at h
  · have hfuel : (descriptorAt mW descA).fuel = 2 := by unfold Descriptor.fuel; rw [hcount]
    simp only [Descriptor.rootDesc, Descriptor.descOf, hfuel, hroot, Descriptor.desc, hnode]
    rfl
  · refine ⟨?_, ?_⟩
    · intro i hi n hn hk
      rw [hcount] at hi
      have : i = 0 := by omega
      subst this
      rw [hnode] at hn; cases hn
      simp [node0, kindUint, kindVector] at hk
    · intro i n hn hk
      have hi : i < (descriptorAt mW descA).nodesCount := by
        unfold Descriptor.node? at hn; split at hn
        · assumption
        · cases hn
      rw [hcount] at hi
      have : i = 0 := by omega
      subst this
      rw [hnode] at hn; cases hn
      simp [node0, kindUint, kindBitVector, kindBitList] at hk

theorem entry0 : entry m0 a0 := by
  rw [m0_eq]
  refine ⟨valid, ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by unfold Fits; decide +kernel⟩,
    ⟨by decide, by unfold Fits; decide⟩, ?_, ?_⟩
  · show Apart gixA 8 descA (descriptorAt mW descA).size
    unfold Apart; rw [hsize]; decide
  · unfold Apart; decide +kernel

theorem adm0 : Adm e0 m0 a0 := by
  apply MachineL.Admissible.ofMachine
  apply admissible _ _ _ (by unfold stackB; decide) (by decide)
  · intro x hx; simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by rw [← m0_eq]; exact hp
    have pc : pathCount mW pathA = 0 := by decide +kernel
    have po : pathOffset mW pathA = 24 := by decide +kernel
    simp only [readable, writable, descriptorBytes, hsize, pc, po, Within, a0] at hp'
    unfold dataLo dataHi
    unfold descA pathA gixA at hp'
    omega

/-- The contract entry and the RISC-V entry assumptions of `ssz_get_generalized_index` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, entry0, adm0⟩

end Ssz.RISCV64.ssz_get_generalized_index.Example
