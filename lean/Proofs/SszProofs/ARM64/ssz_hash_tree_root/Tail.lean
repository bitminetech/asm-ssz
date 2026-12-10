import SszProofs.ARM64.ssz_hash_tree_root.Head

/-!
`ssz_hash_tree_root`: the two ends. `tail_ok`: MOV X0, #0 (2496), B (2500) and LEAVE
(2508). `tail_small`: MOV X0, #1 (2504, BUFFER_TOO_SMALL) and LEAVE.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- What the end of a run gives. -/
structure EndOut (s u f : State) (st : BitVec 64) : Prop where
  sp : f.sp = s.sp
  regs : ∀ n, 19 ≤ n → n ≤ 30 → f.readReg64 (x n) = s.readReg64 (x n)
  x18 : f.readReg64 (x 18) = s.readReg64 (x 18)
  x0 : f.readReg64 (x 0) = st
  mem : f.mem = u.mem
  pc : f.pc = s.readReg64 (x 30)

variable {base sha : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem tail_end {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 2508)
    (al : (S0 s).toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 128)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f (leaveTrace base 2508 (S0 s) 128) ∧
      EndOut s u f (u.readReg64 (x 0)) := by
  obtain ⟨w, sp, regs, r18, r0, mem⟩ := leave_ctx leave_code c pc al frameOut perm rfl
  exact ⟨_, w, ⟨sp, regs, r18, r0, mem, w.2⟩⟩

theorem tail_ok {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 2496)
    (al : (S0 s).toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 128)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f
      ([pev base 2496 (S0 s), pev base 2500 (S0 s)] ++ leaveTrace base 2508 (S0 s) 128) ∧
      EndOut s u f 0#64 := by
  obtain ⟨u1, s1, c1, r1⟩ := hstep_movz (ret := s.readReg64 (x 30)) c pc (by decide) i2496 (by decide) (by decide)
  obtain ⟨u2, s2, c2, j2⟩ := hstep_b (ret := s.readReg64 (x 30)) (d := 2508) c1 r1.pc (by decide) i2500 (by decide)
  obtain ⟨f, w, out⟩ := tail_end c2 j2.pc al frameOut perm
  refine ⟨f, ?_, ⟨out.sp, out.regs, out.x18, ?_, by rw [out.mem, j2.mem, r1.mem], out.pc⟩⟩
  · have h := s1.walk (s2.walk w)
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using h
  · rw [out.x0]; show u2.readReg64 (.gpr 0#5) = _
    rw [j2.regs, r1.val]; rfl

theorem tail_small {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 2504)
    (al : (S0 s).toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 128)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f (pev base 2504 (S0 s) :: leaveTrace base 2508 (S0 s) 128) ∧
      EndOut s u f 1#64 := by
  obtain ⟨u1, s1, c1, r1⟩ := hstep_movz (ret := s.readReg64 (x 30)) c pc (by decide) i2504 (by decide) (by decide)
  obtain ⟨f, w, out⟩ := tail_end c1 r1.pc al frameOut perm
  refine ⟨f, ?_, ⟨out.sp, out.regs, out.x18, ?_, by rw [out.mem, r1.mem], out.pc⟩⟩
  · have h := s1.walk w
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using h
  · rw [out.x0]; show u1.readReg64 (.gpr 0#5) = _
    rw [r1.val]; rfl

end Ssz.ARM64.ssz_hash_tree_root
