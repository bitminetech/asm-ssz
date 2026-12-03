import SszProofs.ARM64.ssz_decode_value.Pro

/-!
The refusal exits of `ssz_decode_value`: each `mov x0, #code` (3388 to 3492, then
`b 280`; 3500 falls into 280) to label 280 (3504) with X0 = the code.

- `refusals`: the table of (offset, status) pairs of the assembly.
- `refusal_code`: the two words of each entry of the table.
- `refuse`: from any entry of the table to 3504.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The refusal exits: (offset of `mov x0, #code`, code). -/
def refusals : List (Nat × Nat) :=
  [(3388, 2), (3396, 5), (3404, 16), (3412, 15), (3420, 17), (3428, 12), (3436, 13), (3444, 14), (3452, 4),
    (3460, 3), (3468, 7), (3476, 11), (3484, 10), (3492, 9)]

theorem refusal_code {o n : Nat} (h : (o, n) ∈ refusals) :
    instrAt o = some (.moveWide .W64 .MOVZ (.gpr 0#5) (BitVec.ofNat 16 n) 0) ∧
      ∃ off, instrAt (o + 4) = some (.b off) ∧ BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 3504 ∧
      1504 ≤ o ∧ o + 8 ≤ 3540 ∧ o % 4 = 0 := by
  simp only [refusals, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨i3388, _, i3392, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3396, _, i3400, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3404, _, i3408, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3412, _, i3416, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3420, _, i3424, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3428, _, i3432, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3436, _, i3440, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3444, _, i3448, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3452, _, i3456, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3460, _, i3464, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3468, _, i3472, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3476, _, i3480, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3484, _, i3488, by decide, by decide, by decide, by decide⟩
  · exact ⟨i3492, _, i3496, by decide, by decide, by decide, by decide⟩

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- From a refusal exit of the table to 3504, X0 = the code. -/
theorem refuse {t : State} {o n : Nat} (h : (o, n) ∈ refusals) (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 o) (f0 : F 0 = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 3504 ∧ u.mem = t.mem ∧ (u.readReg64 (.gpr 0#5)).toNat = n ∧
      (∀ j, j ≠ 0#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨c1, off, c2, hd, h1, h2, h3⟩ := refusal_code h
  have hn : n < 18 := by
    simp only [refusals, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := ret) c pc (by unfold Plain; omega) c1 f0 (by decide)
  obtain ⟨u2, s2, k2, j2⟩ := step_b (ret := ret) (d := 3504) k1 r1.pc (by unfold Plain; omega) c2 hd
  refine ⟨u2, s1.trans s2, k2, j2.pc, by rw [j2.mem, r1.mem], ?_, ?_⟩
  · rw [j2.regs, r1.val]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
    omega
  · intro j hj; rw [j2.regs, r1.other _ hj]

/-- 3500 (`OFFSET_UNORDERED`, 8) falls into 3504. -/
theorem refuse_unordered {t : State} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 3500) (f0 : F 0 = false) :
    ∃ u, Seg base sha ret t u [pev base 3500 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 3504 ∧ u.mem = t.mem ∧ (u.readReg64 (.gpr 0#5)).toNat = 8 ∧
      (∀ j, j ≠ 0#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := ret) c pc (by decide) i3500 f0 (by decide)
  exact ⟨u1, s1, k1, r1.pc, r1.mem, by rw [r1.val]; rfl, fun j hj => r1.other _ hj⟩

end Ssz.ARM64.ssz_decode_value
