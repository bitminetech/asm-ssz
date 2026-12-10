import SszProofs.ARM64.ssz_decode_value.Pro

/-!
The refusal exits of `ssz_decode_value`: each `mov x0, #code` (8344 to 8448, then
`b 280`; 8456 falls into 280) to label 280 (8460) with X0 = the code.

- `refusals`: the table of (offset, status) pairs of the assembly.
- `refusal_code`: the two words of each entry of the table.
- `refuse`: from any entry of the table to 7212.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The refusal exits: (offset of `mov x0, #code`, code). -/
def refusals : List (Nat × Nat) :=
  [(8344, 2), (8352, 5), (8360, 16), (8368, 15), (8376, 17), (8384, 12), (8392, 13), (8400, 14), (8408, 4),
    (8416, 3), (8424, 7), (8432, 11), (8440, 10), (8448, 9)]

theorem refusal_code {o n : Nat} (h : (o, n) ∈ refusals) :
    instrAt o = some (.moveWide .W64 .MOVZ (.gpr 0#5) (BitVec.ofNat 16 n) 0) ∧
      ∃ off, instrAt (o + 4) = some (.b off) ∧ BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 8460 ∧
      6448 ≤ o ∧ o + 8 ≤ 8496 ∧ o % 4 = 0 := by
  simp only [refusals, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨i8344, _, i8348, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8352, _, i8356, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8360, _, i8364, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8368, _, i8372, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8376, _, i8380, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8384, _, i8388, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8392, _, i8396, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8400, _, i8404, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8408, _, i8412, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8416, _, i8420, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8424, _, i8428, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8432, _, i8436, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8440, _, i8444, by decide, by decide, by decide, by decide⟩
  · exact ⟨i8448, _, i8452, by decide, by decide, by decide, by decide⟩

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- From a refusal exit of the table to 8460, X0 = the code. -/
theorem refuse {t : State} {o n : Nat} (h : (o, n) ∈ refusals) (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 o) (f0 : F 0 = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 8460 ∧ u.mem = t.mem ∧ (u.readReg64 (.gpr 0#5)).toNat = n ∧
      (∀ j, j ≠ 0#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨c1, off, c2, hd, h1, h2, h3⟩ := refusal_code h
  have hn : n < 18 := by
    simp only [refusals, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := ret) c pc (by unfold Plain; omega) c1 f0 (by decide)
  obtain ⟨u2, s2, k2, j2⟩ := step_b (ret := ret) (d := 8460) k1 r1.pc (by unfold Plain; omega) c2 hd
  refine ⟨u2, s1.trans s2, k2, j2.pc, by rw [j2.mem, r1.mem], ?_, ?_⟩
  · rw [j2.regs, r1.val]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
    omega
  · intro j hj; rw [j2.regs, r1.other _ hj]

/-- 8456 (`OFFSET_UNORDERED`, 8) falls into 7212. -/
theorem refuse_unordered {t : State} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 8456) (f0 : F 0 = false) :
    ∃ u, Seg base sha ret t u [pev base 8456 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 8460 ∧ u.mem = t.mem ∧ (u.readReg64 (.gpr 0#5)).toNat = 8 ∧
      (∀ j, j ≠ 0#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := ret) c pc (by decide) i8456 f0 (by decide)
  exact ⟨u1, s1, k1, r1.pc, r1.mem, by rw [r1.val]; rfl, fun j hj => r1.other _ hj⟩

end Ssz.ARM64.ssz_decode_value
