import SszProofs.ARM64.ssz_deserialize_size.After2

/-!
`ssz_deserialize_size`: the ends from label 89 (8872). `tail_ok`: X0 = 0, the size store
`[X22] := X26` (8876), X0 := 0, B, LEAVE. `tail_err`: X0 ≠ 0, the CBNZ to LEAVE.
`tail_small`: MOV X0, #1 (8888, BUFFER_TOO_SMALL) and LEAVE (8892).
-/

namespace Ssz.ARM64.ssz_deserialize_size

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

variable {base sha : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

/-- The frame record facts LEAVE needs. -/
structure LeaveOk (s : State) (W : BitVec 64 → Prop) : Prop where
  al : (S0 s).toNat % 16 = 0
  frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 160)) 96 p → ¬W p
  perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 160) + BitVec.ofNat 64 k) 1 = true

theorem tail_end {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 8892)
    (lo : LeaveOk s W) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f (leaveTrace base 8892 (S0 s) 160) ∧
      EndOut s u f (u.readReg64 (x 0)) := by
  obtain ⟨w, sp, regs, r18, r0, mem⟩ := leave_ctx leave_code c pc lo.al lo.frameOut lo.perm rfl
  exact ⟨_, w, ⟨sp, regs, r18, r0, mem, w.2⟩⟩

theorem tail_err {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 8872)
    (lo : LeaveOk s W) (nz : u.readReg64 (.gpr 0#5) ≠ 0#64) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f (pev base 8872 (S0 s) :: leaveTrace base 8892 (S0 s) 160) ∧
      EndOut s u f (u.readReg64 (.gpr 0#5)) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_taken (ret := s.readReg64 (x 30)) (d := 8892) c pc (by decide) i8872
    (by decide) nz
  obtain ⟨f, w, out⟩ := tail_end c1 j1.pc lo
  refine ⟨f, ?_, ⟨out.sp, out.regs, out.x18, ?_, by rw [out.mem, j1.mem], out.pc⟩⟩
  · have h := s1.walk w
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using h
  · rw [out.x0]; show u1.readReg64 (.gpr 0#5) = _
    rw [j1.regs]

theorem tail_ok {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 8872)
    (lo : LeaveOk s W) (z : u.readReg64 (.gpr 0#5) = 0#64) (x22 : u.readReg64 (.gpr 22#5) = rZ s)
    (wz : u.mem.canWrite (rZ s + 0#64) 8 = true) (Wz : ∀ p, Within (rZ s + 0#64) 8 p → W p) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f
      ([pev base 8872 (S0 s), aev base 8876 (S0 s) true (rZ s + 0#64), pev base 8880 (S0 s),
        pev base 8884 (S0 s)] ++ leaveTrace base 8892 (S0 s) 160) ∧
      EndOut s f f 0#64 ∧ f.mem = u.mem.write64 (rZ s + 0#64) (u.readReg64 (.gpr 26#5)) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_next (ret := s.readReg64 (x 30)) c pc (by decide) i8872 z
  obtain ⟨u2, s2, c2, pc2, m2, g2, _⟩ := qstep_str (ret := s.readReg64 (x 30)) c1 j1.pc (by decide) i8876
    (by rw [j1.regs, x22, j1.mem]; exact wz) (fun p hp => by rw [j1.regs, x22] at hp; exact Wz p hp)
  rw [j1.regs, x22] at s2 m2
  obtain ⟨u3, s3, c3, r3⟩ := qstep_movz (ret := s.readReg64 (x 30)) c2 pc2 (by decide) i8880 (by decide) (by decide)
  obtain ⟨u4, s4, c4, j4⟩ := qstep_b (ret := s.readReg64 (x 30)) (d := 8892) c3 r3.pc (by decide) i8884 (by decide)
  obtain ⟨f, w, out⟩ := tail_end c4 j4.pc lo
  refine ⟨f, ?_, ⟨out.sp, out.regs, out.x18, ?_, rfl, out.pc⟩, ?_⟩
  · have h := s1.walk (s2.walk (s3.walk (s4.walk w)))
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using h
  · rw [out.x0]; show u4.readReg64 (.gpr 0#5) = _
    rw [j4.regs, r3.val]; rfl
  · rw [out.mem, j4.mem, r3.mem, m2, j1.mem, j1.regs]

theorem tail_small {u : State} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 8888)
    (lo : LeaveOk s W) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f (pev base 8888 (S0 s) :: leaveTrace base 8892 (S0 s) 160) ∧
      EndOut s u f 1#64 := by
  obtain ⟨u1, s1, c1, r1⟩ := qstep_movz (ret := s.readReg64 (x 30)) c pc (by decide) i8888 (by decide) (by decide)
  obtain ⟨f, w, out⟩ := tail_end c1 r1.pc lo
  refine ⟨f, ?_, ⟨out.sp, out.regs, out.x18, ?_, by rw [out.mem, r1.mem], out.pc⟩⟩
  · have h := s1.walk w
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using h
  · rw [out.x0]; show u1.readReg64 (.gpr 0#5) = _
    rw [r1.val]; rfl

end Ssz.ARM64.ssz_deserialize_size
