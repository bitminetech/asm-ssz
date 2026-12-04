import SszProofs.ARM64.ssz_encode_value.Copy
import SszProofs.ARM64.ssz_value_level.Lv
import SszProofs.ARM64.TraceMacros

/-!
The frame and the first words of `ssz_encode_value`: `ENTER 48` (a 144-byte
frame, text offset 0 to 24), `LEAVE 48` and RET (892 to 916), and the
prologue (28 to 52): X19 = ctx, X20 = node, X21 = cursor, X22 = `slot.p`,
X23 = `slot.b`, X9 = `slot.form`, X24 = `node.kind`.

`step_ld`: a load of a u64 that holds its value at the start of the stretch
(`RdOk`: readable, outside the write set).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem enter_code : EnterCode 0 144 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

theorem leave_code : LeaveCode 892 144 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- A load of a u64 that holds its value at the start of the stretch. -/
theorem step_ld {t : State} {o : Nat} {rd b : BitVec 5} {off A : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (hb : t.readReg64 (.gpr b) = A) (ok : RdOk s W (A + off)) :
    ∃ u, Seg base sha ret t u [aev base o s.sp false (A + off)] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (s.mem.read64 (A + off)) := by
  rw [← hb] at ok ⊢
  obtain ⟨u, h, cu, r⟩ := step_ldr (ret := ret) c pc ho code hF h31 (rd_perm c ok)
  rw [rd_val c ok] at r
  exact ⟨u, h, cu, r⟩

/-- The events of 28 to 52 from SP `S` with X1 = `N` and X2 = `L`. -/
def proTr (base S N L : BitVec 64) : List Event :=
  [pev base 28 S, pev base 32 S, pev base 36 S, aev base 40 S false (L + 0#64), aev base 44 S false (L + 8#64),
    aev base 48 S false (L + 16#64), aev base 52 S false (N + 0#64)]

/-- The registers after the prologue. -/
structure ProOut (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 56
  x19 : u.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5)
  x20 : u.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5)
  x21 : u.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 3#5)
  x22 : u.readReg64 (.gpr 22#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 0#64)
  x23 : u.readReg64 (.gpr 23#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 8#64)
  x9 : u.readReg64 (.gpr 9#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 16#64)
  x24 : u.readReg64 (.gpr 24#5) = s.mem.read64 (s.readReg64 (.gpr 1#5) + 0#64)
  other : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 → j ≠ 23#5 → j ≠ 24#5 →
    u.readReg64 (.gpr j) = s.readReg64 (.gpr j)
  mem : u.mem = s.mem
  pstate : u.pstate = s.pstate

theorem pro (c : Ctx base sha s F W s) (pc : s.pc = base + BitVec.ofNat 64 28)
    (f9 : F 9 = false) (f19 : F 19 = false) (f20 : F 20 = false) (f21 : F 21 = false) (f22 : F 22 = false)
    (f23 : F 23 = false) (f24 : F 24 = false)
    (okP : RdOk s W (s.readReg64 (.gpr 2#5) + 0#64)) (okB : RdOk s W (s.readReg64 (.gpr 2#5) + 8#64))
    (okF : RdOk s W (s.readReg64 (.gpr 2#5) + 16#64)) (okK : RdOk s W (s.readReg64 (.gpr 1#5) + 0#64)) :
    ∃ u, Seg base sha ret s u (proTr base s.sp (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 2#5))) ∧
      Ctx base sha s F W u ∧ ProOut (base := base) s u := by
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i28 f19 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i32 f20 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i36 f21 (by decide)
  have x2_3 : u3.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i40 f22 (by decide) x2_3 okP
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret) c4 r4.pc (by decide) i44 f23 (by decide)
    (by rw [r4.other _ (by decide), x2_3]) okB
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret) c5 r5.pc (by decide) i48 f9 (by decide)
    (by rw [r5.other _ (by decide), r4.other _ (by decide), x2_3]) okF
  have x20_6 : u6.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5) := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.val,
      r1.other _ (by decide)]
  obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret) c6 r6.pc (by decide) i52 f24 (by decide) x20_6 okK
  refine ⟨u7, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))), c7,
    ⟨r7.pc, ?_, ?_, ?_, ?_, ?_, ?_, r7.val, ?_, ?_, ?_⟩⟩
  · rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide), r2.other _ (by decide), r1.val]
  · rw [r7.other _ (by decide)]; exact x20_6
  · rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val,
      r2.other _ (by decide), r1.other _ (by decide)]
  · rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.val]
  · rw [r7.other _ (by decide), r6.other _ (by decide), r5.val]
  · rw [r7.other _ (by decide), r6.val]
  · intro j h9 h19 h20 h21 h22 h23 h24
    rw [r7.other _ h24, r6.other _ h9, r5.other _ h23, r4.other _ h22, r3.other _ h21, r2.other _ h20,
      r1.other _ h19]
  · rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · rw [r7.pstate, r6.pstate, r5.pstate, r4.pstate, r3.pstate, r2.pstate, r1.pstate]

end Ssz.ARM64.ssz_encode_value
