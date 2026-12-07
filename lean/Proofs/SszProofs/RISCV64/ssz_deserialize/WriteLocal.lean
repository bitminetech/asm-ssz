import SszProofs.RISCV64.ssz_deserialize.WriteMemory
import SszProofs.RISCV64.ssz_deserialize.WriteDispatch

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}

theorem startWritesLocal (g : Good base e m a P) (C : CallFacts e m a P) :
    WriteLocal e m a (callStartW a P) := by
  intro w hw p hp
  simp only [callStartW, ctxW, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · right
    apply writeScratchWord C (k := 112) (by decide)
    change (p - (ofN (a.scratch + 96) + ofN 16)).toNat < 8 at hp
    rwa [← BitVec.ofNat_add] at hp
  · right
    apply writeScratchWord C (k := 120) (by decide)
    change (p - (ofN (a.scratch + 96) + ofN 24)).toNat < 8 at hp
    rwa [← BitVec.ofNat_add] at hp
  · exact Or.inl (writeFrameWord g C (k := 32) (by decide) hp)
  · exact Or.inl (writeFrameWord g C (k := 0) (by decide) hp)
  · exact Or.inl (writeFrameWord g C (k := 8) (by decide) hp)
  · exact Or.inl (writeFrameWord g C (k := 24) (by decide) hp)

theorem varWritesLocal (g : Good base e m a P) (C : CallFacts e m a P) :
    WriteLocal e m a (writeVarW a P) := by
  intro w hw p hp
  rcases List.mem_append.mp hw with hw | hw
  · exact startWritesLocal g C w hw p hp
  · obtain rfl := List.mem_singleton.mp hw
    exact Or.inl (writeFrameWord g C (k := 16) (by decide) hp)

theorem fixedWritesLocal (g : Good base e m a P) (C : CallFacts e m a P) :
    WriteLocal e m a (writeFixedW a P) := by
  intro w hw p hp
  rcases List.mem_append.mp hw with hw | hw
  · exact startWritesLocal g C w hw p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (writeFrameWord g C (k := 16) (by decide) hp)
    · exact Or.inl (writeFrameWord g C (k := 40) (by decide) hp)

end

end Ssz.RISCV64.ssz_deserialize
