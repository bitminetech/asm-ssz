import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_level_root.Code
import SszProofs.ARM64.MerkleRecStep2
import SszProofs.ARM64.MerkleRecCall

/-!
`ssz_level_root` (text 5760) from its entry up to the BL to `ssz_subtree_root`
(5836): ENTER 48 (a 144-byte frame), X19 to X22 := ctx, level, work, out, the
`Range` (lo 0, depth `level.depth`) at SP + 96, and the arguments of the call.

`s` is the entry state; the stretch after ENTER runs under `Ctx` from the state
after ENTER (`s0`) with X18 held, and writes inside `W` (`Wr`): the caller's
writable bytes `Wc`, the stack below the frame, and the frame's locals.
-/

namespace Ssz.ARM64.ssz_level_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev s0 (s : State) : State := enterState s 144
abbrev S0 (s : State) : BitVec 64 := (s0 s).sp

/-- Only X18 is held fixed by `Ctx`; LEAVE restores X19 to X30 from the frame. -/
def F18 (n : Nat) : Bool := n == 18

/-- The bytes the run may change, besides the frame record: the caller's writable bytes,
the stack below the frame (`B` bytes granted below the entry SP), and the locals. -/
def Wr (s : State) (Wc : BitVec 64 → Prop) (B : Nat) (p : BitVec 64) : Prop :=
  Wc p ∨ (s.sp.toNat - B ≤ p.toNat ∧ p.toNat < (S0 s).toNat) ∨ Within (S0 s + 96#64) 48 p

/-- The entry registers. -/
abbrev rC (s : State) : BitVec 64 := s.readReg64 (.gpr 0#5)
abbrev rL (s : State) : BitVec 64 := s.readReg64 (.gpr 1#5)
abbrev rK (s : State) : BitVec 64 := s.readReg64 (.gpr 2#5)
abbrev rO (s : State) : BitVec 64 := s.readReg64 (.gpr 3#5)

/-- `level.depth`, read after ENTER. -/
abbrev dep (s : State) : BitVec 64 := (s0 s).mem.read64 (rL s + 40#64)

/-- The memory at the BL. -/
abbrev memBl (s : State) : Arm64.Memory :=
  (((s0 s).mem.write64 (S0 s + 96#64) 0#64).write64 (S0 s + 104#64) (dep s))

/-- The events from ENTER's end to the BL. -/
def preTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 5788 (S0 s), pev base 5792 (S0 s), pev base 5796 (S0 s), pev base 5800 (S0 s),
   aev base 5804 (S0 s) true (S0 s + 96#64), aev base 5808 (S0 s) false (rL s + 40#64),
   aev base 5812 (S0 s) true (S0 s + 104#64),
   pev base 5816 (S0 s), pev base 5820 (S0 s), pev base 5824 (S0 s), pev base 5828 (S0 s), pev base 5832 (S0 s)]

/-- The state at the BL. -/
structure PreOut (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 5836
  mem : u.mem = memBl s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rC s
  x1 : u.readReg64 (.gpr 1#5) = rL s
  x2 : u.readReg64 (.gpr 2#5) = S0 s + 96#64
  x3 : u.readReg64 (.gpr 3#5) = rK s
  x4 : u.readReg64 (.gpr 4#5) = rO s
  x19 : u.readReg64 (.gpr 19#5) = rC s
  x20 : u.readReg64 (.gpr 20#5) = rL s
  x21 : u.readReg64 (.gpr 21#5) = rK s
  x22 : u.readReg64 (.gpr 22#5) = rO s

theorem s0_reg (s : State) (j : BitVec 5) (h : j ≠ 29#5) : (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) :=
  (enter_regs s 144).2.2.2.2.1 j h

theorem within96 {S p : BitVec 64} (h : Within (S + 96#64) 8 p) : Within (S + 96#64) 48 p := by
  unfold Within at *; omega

theorem within104 {S p : BitVec 64} (h : Within (S + 104#64) 8 p) : Within (S + 96#64) 48 p := by
  unfold Within at *
  have e : p - (S + 96#64) = (p - (S + 104#64)) + 8#64 := by bv_omega
  rw [e, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

variable {base sha ret : BitVec 64} {s : State} {Wc : BitVec 64 → Prop} {B : Nat}

theorem pre (c : Ctx base sha (s0 s) F18 (Wr s Wc B) (s0 s)) (pc : (s0 s).pc = base + BitVec.ofNat 64 5788)
    (al : (S0 s).toNat % 16 = 0)
    (w96 : ∀ i, i < 16 → (s0 s).mem.canWrite (S0 s + 96#64 + BitVec.ofNat 64 i) 1 = true)
    (okD : RdOk (s0 s) (Wr s Wc B) (rL s + 40#64)) :
    ∃ u, Seg base sha ret (s0 s) u (preTr base s) ∧ Ctx base sha (s0 s) F18 (Wr s Wc B) u ∧ PreOut base s u := by
  have ne : ∀ j : BitVec 5, j ≠ 29#5 → (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) := s0_reg s
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i5788 (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i5792 (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i5796 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := ret) c3 r3.pc (by decide) i5800 (by decide) (by decide)
  have sp4 : u4.sp = S0 s := c4.sp
  have w0 : u4.mem.canWrite (u4.sp + 96#64) 8 = true := by
    rw [sp4]
    have h := canWrite_range u4.mem (S0 s + 96#64) 16 0 8 (by omega) (fun k hk => by
      rw [r4.mem, r3.mem, r2.mem, r1.mem]; exact w96 k hk)
    simpa using h
  obtain ⟨u5, s5, c5, pc5, m5, g5, sp5⟩ := step_str_sp (ret := ret) c4 r4.pc (by decide) i5804 (by rw [sp4]; exact al)
    w0 (fun p hp => Or.inr (Or.inr (by
      rw [sp4] at hp
      exact within96 hp)))
  have x20_5 : u5.readReg64 (.gpr 20#5) = rL s := by
    rw [g5, r4.other _ (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide), ne _ (by decide)]
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret) c5 pc5 (by decide) i5808 (by decide) (by decide) x20_5 okD
  have sp6 : u6.sp = S0 s := c6.sp
  have w8 : u6.mem.canWrite (u6.sp + 104#64) 8 = true := by
    rw [sp6]
    have h := canWrite_range u6.mem (S0 s + 96#64) 16 8 8 (by omega) (fun k hk => by
      rw [r6.mem, m5, canWrite_write64, r4.mem, r3.mem, r2.mem, r1.mem]; exact w96 k hk)
    rwa [BitVec.add_assoc] at h
  obtain ⟨u7, s7, c7, pc7, m7, g7, sp7⟩ := step_str_sp (ret := ret) c6 r6.pc (by decide) i5812 (by rw [sp6]; exact al)
    w8 (fun p hp => Or.inr (Or.inr (by
      rw [sp6] at hp
      exact within104 hp)))
  obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := ret) c7 pc7 (by decide) i5816 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := step_mov (ret := ret) c8 r8.pc (by decide) i5820 (by decide) (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := step_addi (ret := ret) c9 r9.pc (by decide) i5824 (by decide) (by decide)
  obtain ⟨u11, s11, c11, r11⟩ := step_mov (ret := ret) c10 r10.pc (by decide) i5828 (by decide) (by decide)
  obtain ⟨u12, s12, c12, r12⟩ := step_mov (ret := ret) c11 r11.pc (by decide) i5832 (by decide) (by decide)
  -- register values at u7
  have g7' : ∀ j : BitVec 5, j ≠ 9#5 → u7.readReg64 (.gpr j) = u4.readReg64 (.gpr j) := fun j hj => by
    rw [g7, r6.other _ hj, g5]
  have x19 : u7.readReg64 (.gpr 19#5) = rC s := by
    rw [g7' _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.val,
      ne _ (by decide)]
  have x20 : u7.readReg64 (.gpr 20#5) = rL s := by
    rw [g7' _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide),
      ne _ (by decide)]
  have x21 : u7.readReg64 (.gpr 21#5) = rK s := by
    rw [g7' _ (by decide), r4.other _ (by decide), r3.val, r2.other _ (by decide), r1.other _ (by decide),
      ne _ (by decide)]
  have x22 : u7.readReg64 (.gpr 22#5) = rO s := by
    rw [g7' _ (by decide), r4.val, r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide),
      ne _ (by decide)]
  have sp7' : u7.sp = S0 s := by rw [sp7, sp6]
  refine ⟨u12, ?_, c12, ⟨r12.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans s12))))))))))
    have e : (S0 s) = (s0 s).sp := rfl
    simp only [preTr, List.cons_append, List.nil_append] at h ⊢
    rw [sp4, sp6] at h
    have hd : (s0 s).mem.read64 (rL s + 40#64) = dep s := rfl
    exact h
  · rw [r12.mem, r11.mem, r10.mem, r9.mem, r8.mem, m7, r6.mem, m5, sp4, sp6, r6.val, r4.mem, r3.mem, r2.mem, r1.mem]
    rfl
  · rw [c12.sp]
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.val, x19]
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), r9.val, r8.other _ (by decide), x20]
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.val, readReg64_sp, c9.sp]; rfl
  · rw [r12.other _ (by decide), r11.val, r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide), x21]
  · rw [r12.val, r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide), x22]
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide),
      r8.other _ (by decide), x19]
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide),
      r8.other _ (by decide), x20]
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide),
      r8.other _ (by decide), x21]
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide),
      r8.other _ (by decide), x22]

end Ssz.ARM64.ssz_level_root.T
