import SszProofs.ARM64.ssz_build_proof.Start
import SszProofs.ARM64.ssz_build_proof.Code2

/-!
`ssz_build_proof` label 30 (3564 to 3608): the slot of the caller's value at SP + 96
(`p` = `b` = value, `form` = 2 when the root's `ssz_size` is 0, else 0), X20 := the level
at `scratch + 160`, and the arguments of `ssz_value_level`, up to its BL (3612). Machine
level, for any state with the loop registers.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next)
open Ssz.ARM64.ssz_hash_tree_root (within_sub slotOffA slotOffB slotOffC)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The root node's `ssz_size`. -/
abbrev szz (s : State) : BitVec 64 := (m0 s).read64 (nodeA s + 24#64)
/-- The slot's form: 2 when `ssz_size` is 0, else 0. -/
abbrev formV (s : State) : BitVec 64 :=
  (if (subFlags (szz s) ((0x000#12 : BitVec 12).zeroExtend 64)).z = true then 1#64 else 0#64) <<< 1

/-- The memory at the BL to `ssz_value_level`: the slot words over the memory at label 30. -/
def memV (M : Arm64.Memory) (s : State) : Arm64.Memory :=
  ((M.write64 (S0 s + 0x60#64) (rV s)).write64 (S0 s + 0x68#64) (rV s)).write64 (S0 s + 0x70#64) (formV s)

def slotTr (base : BitVec 64) (s : State) : List Event :=
  [aev base 3564 (S0 s) true (S0 s + 0x60#64), aev base 3568 (S0 s) true (S0 s + 0x68#64),
   aev base 3572 (S0 s) false (nodeA s + 24#64), pev base 3576 (S0 s), pev base 3580 (S0 s),
   pev base 3584 (S0 s), aev base 3588 (S0 s) true (S0 s + 0x70#64), pev base 3592 (S0 s),
   pev base 3596 (S0 s), pev base 3600 (S0 s), pev base 3604 (S0 s), pev base 3608 (S0 s)]

/-- The state at the BL to `ssz_value_level` (3612). -/
structure VIn (base : BitVec 64) (s t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 3612
  mem : u.mem = memV t.mem s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = cA s
  x1 : u.readReg64 (.gpr 1#5) = nodeA s
  x2 : u.readReg64 (.gpr 2#5) = S0 s + (0x060#12 : BitVec 12).zeroExtend 64
  x3 : u.readReg64 (.gpr 3#5) = rS s + (0x0a0#12 : BitVec 12).zeroExtend 64
  x20 : u.readReg64 (.gpr 20#5) = rS s + (0x0a0#12 : BitVec 12).zeroExtend 64
  kept : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 20#5 →
    u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem slot_steps {t : State} (c : Ctx base sha (s0 s) F18 W t) (pc : t.pc = base + BitVec.ofNat 64 3564)
    (x19 : t.readReg64 (.gpr 19#5) = cA s) (x21 : t.readReg64 (.gpr 21#5) = rV s)
    (x23 : t.readReg64 (.gpr 23#5) = rS s) (x25 : t.readReg64 (.gpr 25#5) = nodeA s)
    (al : (S0 s).toNat % 16 = 0)
    (wsl : ∀ k, k < 96 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true)
    (hWs : ∀ p, Within (S0 s + 96#64) 112 p → W p)
    (okZ : RdOk (s0 s) W (nodeA s + 24#64)) :
    ∃ u, Seg base sha ret t u (slotTr base s) ∧ Ctx base sha (s0 s) F18 W u ∧ VIn base s t u := by
  have slW : ∀ {k : Nat}, k + 8 ≤ 96 → ∀ p, Within (S0 s + 96#64 + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hWs p (within_sub (by omega) (by norm_num) hp)
  have sp0 : t.sp = S0 s := c.sp
  -- 3564, 3568: slot.p, slot.b
  obtain ⟨u1, s1, c1, pc1, m1, g1, sp1⟩ := hstep_str_sp (ret := ret) c pc (by decide) i3564
    (by rw [sp0]; exact al) (by rw [sp0, slotOffA]; exact cw_loc c wsl (by omega))
    (fun p hp => by rw [sp0, slotOffA] at hp; exact slW (by omega) p hp)
  rw [sp0] at s1
  rw [sp0, x21] at m1
  have sp1' : u1.sp = S0 s := by rw [sp1, sp0]
  obtain ⟨u2, s2, c2, pc2, m2, g2, sp2⟩ := hstep_str_sp (ret := ret) c1 pc1 (by decide) i3568
    (by rw [sp1']; exact al) (by rw [sp1', slotOffB]; exact cw_loc c1 wsl (by omega))
    (fun p hp => by rw [sp1', slotOffB] at hp; exact slW (by omega) p hp)
  rw [sp1'] at s2
  rw [sp1', g1, x21] at m2
  -- 3572..2708: slot.form
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ld (ret := ret) c2 pc2 (by decide) i3572 (by decide) (by decide)
    (by rw [g2, g1, x25]) okZ
  obtain ⟨u4, s4, c4, f4⟩ := hstep_cmpi (ret := ret) c3 r3.pc (by decide) i3576
  obtain ⟨u5, s5, c5, r5⟩ := hstep_cset (ret := ret) c4 f4.pc (by decide) i3580 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := hstep_lsl1 (ret := ret) c5 r5.pc (by decide) i3584 (by decide) (by decide)
  have x11_6 : u6.readReg64 (.gpr 11#5) = formV s := by
    rw [r6.val, r5.val, f4.pstate, r3.val]
  have sp6 : u6.sp = S0 s := c6.sp
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := hstep_str_sp (ret := ret) c6 r6.pc (by decide) i3588
    (by rw [sp6]; exact al) (by rw [sp6, slotOffC]; exact cw_loc c6 wsl (by omega))
    (fun p hp => by rw [sp6, slotOffC] at hp; exact slW (by omega) p hp)
  rw [sp6] at s7
  rw [sp6, x11_6] at m7
  have k7 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → u7.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j h10 h11
    rw [g7, r6.other j h11, r5.other j h11, f4.regs, r3.other j h10, g2, g1]
  -- 3592..2728: the level and the arguments
  obtain ⟨u8, s8, c8, r8⟩ := hstep_addi (ret := ret) c7 pc7 (by decide) i3592 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := hstep_mov (ret := ret) c8 r8.pc (by decide) i3596 (by decide) (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := hstep_mov (ret := ret) c9 r9.pc (by decide) i3600 (by decide) (by decide)
  obtain ⟨u11, s11, c11, r11⟩ := hstep_addi (ret := ret) c10 r10.pc (by decide) i3604 (by decide) (by decide)
  obtain ⟨u12, s12, c12, r12⟩ := hstep_mov (ret := ret) c11 r11.pc (by decide) i3608 (by decide) (by decide)
  have k12 : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 → j ≠ 20#5 →
      u12.readReg64 (.gpr j) = u7.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3 h20
    rw [r12.other j (fun h => h3 (by rw [h]; rfl)), r11.other j (fun h => h2 (by rw [h]; rfl)),
      r10.other j (fun h => h1 (by rw [h]; rfl)), r9.other j (fun h => h0 (by rw [h]; rfl)), r8.other j h20]
  have x20_8 : u8.readReg64 (.gpr 20#5) = rS s + (0x0a0#12 : BitVec 12).zeroExtend 64 := by
    rw [r8.val, k7 _ (by decide) (by decide), x23]
  have mem12 : u12.mem = memV t.mem s := by
    rw [r12.mem, r11.mem, r10.mem, r9.mem, r8.mem, m7, r6.mem, r5.mem, f4.mem, r3.mem, m2, m1]
    rfl
  refine ⟨u12, ?_, c12, ⟨r12.pc, mem12, c12.sp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans s12))))))))))
    simp only [slotTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r12.other 0#5 (by decide), r11.other 0#5 (by decide), r10.other 0#5 (by decide), r9.val,
      r8.other 19#5 (by decide), k7 _ (by decide) (by decide), x19]
  · rw [r12.other 1#5 (by decide), r11.other 1#5 (by decide), r10.val, r9.other 25#5 (by decide),
      r8.other 25#5 (by decide), k7 _ (by decide) (by decide), x25]
  · rw [r12.other 2#5 (by decide), r11.val, readReg64_sp, c10.sp]
  · rw [r12.val, r11.other 20#5 (by decide), r10.other 20#5 (by decide), r9.other 20#5 (by decide), x20_8]
  · rw [r12.other 20#5 (by decide), r11.other 20#5 (by decide), r10.other 20#5 (by decide),
      r9.other 20#5 (by decide), x20_8]
  · intro j h0 h1 h2 h3 h10 h11 h20
    rw [k12 j h0 h1 h2 h3 h20, k7 j h10 h11]

end Ssz.ARM64.ssz_build_proof
