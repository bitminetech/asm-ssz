import SszProofs.ARM64.ssz_deserialize_size.Top2

/-!
`ssz_deserialize_size` after a BL of DE_TOP, to label 89 (3928), and the ends. Machine level.

- `trail` (3904..3920 to 3928): X0 := 0 when `cursor.pos` = `ctx.end`, else TRAILING_BYTES.
- `fix_after` (3836..): a refusal goes to 3928 with X0 kept; else X26 := `mem_size`, `trail`.
- `var_after` (3876..): a refusal goes to 3928; else X26 := `cursor.next − X25`; a byte or bit
  list goes to 3924 (X0 := 0), else `trail`.
- `tail_end` (LEAVE 3948), `tail_ok` (3928..3940: the size store, X0 := 0), `tail_err`
  (3928: X0 ≠ 0), `tail_small` (3944: X0 := 1).
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next flags_z)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

/-- The registers 19 to 29 and X26 at label 89. -/
def Keep89 (v t : State) : Prop :=
  ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → t.readReg64 (.gpr j) = v.readReg64 (.gpr j)

theorem trail {v : State} (c : Ctx base sha (s0 s) F18 W v) (pcv : v.pc = base + BitVec.ofNat 64 3904)
    (spv : v.sp = S0 s) (x19 : v.readReg64 (.gpr 19#5) = cA s) (al : (S0 s).toNat % 16 = 0)
    (rdc : v.mem.canRead (S0 s + 0x80#64) 8 = true) (rde : v.mem.canRead (cA s + 0x18#64) 8 = true)
    (hp : ∀ o, P (pev base o (S0 s)))
    (h1 : P (aev base 3904 (S0 s) false (S0 s + 0x80#64))) (h2 : P (aev base 3908 (S0 s) false (cA s + 0x18#64))) :
    ∃ t, Pc base sha ret P 6 v t ∧ Ctx base sha (s0 s) F18 W t ∧ t.pc = base + BitVec.ofNat 64 3928 ∧
      t.mem = v.mem ∧ t.sp = S0 s ∧ Keep89 v t ∧
      t.readReg64 (.gpr 0#5) = (if v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64) then
        (0x0000#16 : BitVec 16).zeroExtend 64 else (0x0006#16 : BitVec 16).zeroExtend 64) := by
  obtain ⟨u1, s1, c1, r1⟩ := qstep_ldr_sp (ret := ret) c pcv (by decide) i3904 (by decide) (by decide)
    (by rw [spv]; exact al) (by rw [spv]; exact rdc)
  rw [spv] at s1 r1
  have x19_1 : u1.readReg64 (.gpr 19#5) = cA s := by rw [r1.other 19#5 (by decide), x19]
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ldr (ret := ret) c1 r1.pc (by decide) i3908 (by decide) (by decide)
    (by rw [x19_1, r1.mem]; exact rde)
  rw [x19_1] at s2 r2
  obtain ⟨u3, s3, c3, f3⟩ := qstep_cmp (ret := ret) c2 r2.pc (by decide) i3912
  obtain ⟨u4, s4, c4, r4⟩ := qstep_movz (ret := ret) c3 f3.pc (by decide) i3916 (by decide) (by decide)
  have fl : u4.pstate = subFlags (v.mem.read64 (S0 s + 0x80#64)) (v.mem.read64 (cA s + 0x18#64)) := by
    rw [r4.pstate, f3.pstate, r2.other 13#5 (by decide), r1.val, r2.val, r1.mem]
  have g4 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 13#5 → j ≠ 14#5 → u4.readReg64 (.gpr j) = v.readReg64 (.gpr j) :=
    fun j h0 h13 h14 => by rw [r4.other j h0, f3.regs, r2.other j h14, r1.other j h13]
  have mem4 : u4.mem = v.mem := by rw [r4.mem, f3.mem, r2.mem, r1.mem]
  have p4 : Pc base sha ret P 4 v u4 :=
    (((Pc.one s1 h1).trans (Pc.one s2 h2)).trans (Pc.one s3 (hp _))).trans (Pc.one s4 (hp _))
  have kp : ∀ (t : State), (∀ j : BitVec 5, j ≠ 0#5 → t.readReg64 (.gpr j) = u4.readReg64 (.gpr j)) → Keep89 v t :=
    fun t h j h1 h2 => by
      rw [h j (by intro e; rw [e] at h1; simp at h1),
        g4 j (by intro e; rw [e] at h1; simp at h1) (by intro e; rw [e] at h1; simp at h1)
          (by intro e; rw [e] at h1; simp at h1)]
  by_cases eq : v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64)
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_next (ret := ret) c4 r4.pc (by decide) i3920
      (by rw [fl, qne_iff, eq]; simp)
    obtain ⟨u6, s6, c6, r6⟩ := qstep_movz (ret := ret) c5 j5.pc (by decide) i3924 (by decide) (by decide)
    refine ⟨u6, (p4.trans (Pc.one s5 (hp _))).trans (Pc.one s6 (hp _)), c6, r6.pc,
      by rw [r6.mem, j5.mem, mem4], c6.sp, kp u6 (fun j h => by rw [r6.other j h, j5.regs]), ?_⟩
    rw [r6.val, if_pos eq]
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_taken (ret := ret) (d := 3928) c4 r4.pc (by decide) i3920 (by decide)
      (by rw [fl, qne_iff]; simp [eq])
    refine ⟨u5, (p4.trans (Pc.one s5 (hp _))).mono (by omega), c5, j5.pc, by rw [j5.mem, mem4], c5.sp,
      kp u5 (fun j _ => by rw [j5.regs]), ?_⟩
    rw [j5.regs, r4.val, if_neg eq]

end Ssz.ARM64.ssz_deserialize_size
