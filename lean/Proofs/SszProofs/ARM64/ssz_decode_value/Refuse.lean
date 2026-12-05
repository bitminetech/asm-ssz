import SszProofs.ARM64.ssz_decode_value.Pro

/-!
The refusal exits of `ssz_decode_value`: each `mov x0, #code` (7096 to 7200, then
`b 280`; 7208 falls into 280) to label 280 (7212) with X0 = the code.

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
  [(7096, 2), (7104, 5), (7112, 16), (7120, 15), (7128, 17), (7136, 12), (7144, 13), (7152, 14), (7160, 4),
    (7168, 3), (7176, 7), (7184, 11), (7192, 10), (7200, 9)]

theorem refusal_code {o n : Nat} (h : (o, n) ∈ refusals) :
    instrAt o = some (.moveWide .W64 .MOVZ (.gpr 0#5) (BitVec.ofNat 16 n) 0) ∧
      ∃ off, instrAt (o + 4) = some (.b off) ∧ BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 7212 ∧
      5200 ≤ o ∧ o + 8 ≤ 7248 ∧ o % 4 = 0 := by
  simp only [refusals, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨i7096, _, i7100, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7104, _, i7108, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7112, _, i7116, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7120, _, i7124, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7128, _, i7132, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7136, _, i7140, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7144, _, i7148, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7152, _, i7156, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7160, _, i7164, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7168, _, i7172, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7176, _, i7180, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7184, _, i7188, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7192, _, i7196, by decide, by decide, by decide, by decide⟩
  · exact ⟨i7200, _, i7204, by decide, by decide, by decide, by decide⟩

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- From a refusal exit of the table to 7212, X0 = the code. -/
theorem refuse {t : State} {o n : Nat} (h : (o, n) ∈ refusals) (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 o) (f0 : F 0 = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 7212 ∧ u.mem = t.mem ∧ (u.readReg64 (.gpr 0#5)).toNat = n ∧
      (∀ j, j ≠ 0#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨c1, off, c2, hd, h1, h2, h3⟩ := refusal_code h
  have hn : n < 18 := by
    simp only [refusals, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := ret) c pc (by unfold Plain; omega) c1 f0 (by decide)
  obtain ⟨u2, s2, k2, j2⟩ := step_b (ret := ret) (d := 7212) k1 r1.pc (by unfold Plain; omega) c2 hd
  refine ⟨u2, s1.trans s2, k2, j2.pc, by rw [j2.mem, r1.mem], ?_, ?_⟩
  · rw [j2.regs, r1.val]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
    omega
  · intro j hj; rw [j2.regs, r1.other _ hj]

/-- 7208 (`OFFSET_UNORDERED`, 8) falls into 7212. -/
theorem refuse_unordered {t : State} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 7208) (f0 : F 0 = false) :
    ∃ u, Seg base sha ret t u [pev base 7208 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 7212 ∧ u.mem = t.mem ∧ (u.readReg64 (.gpr 0#5)).toNat = 8 ∧
      (∀ j, j ≠ 0#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := ret) c pc (by decide) i7208 f0 (by decide)
  exact ⟨u1, s1, k1, r1.pc, r1.mem, by rw [r1.val]; rfl, fun j hj => r1.other _ hj⟩

end Ssz.ARM64.ssz_decode_value
