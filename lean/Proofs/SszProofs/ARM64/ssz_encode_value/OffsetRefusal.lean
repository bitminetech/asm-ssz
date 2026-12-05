import SszProofs.ARM64.ssz_encode_value.Cur
import SszProofs.ARM64.ssz_encode_value.RefusalTail

/-! The two offset checks use the same four instructions to detect a non-u32 offset.
Both branches load RANGE before entering the rollback tail. A rejected recursive call
already has that status and branches straight to rollback. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_value_level (Ctx pev aev)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure OffsetSite (o : Nat) (r : BitVec 5) (jump : BitVec 64) : Prop where
  load : instrAt o = some (.ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 21#5) 0#64))
  sub : instrAt (o + 4) = some (.addSubShift .W64 .SUB (.gpr 12#5) (.gpr 12#5) (.gpr r) .LSL 0)
  shift : instrAt (o + 8) = some (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 12#5) 32 63)
  branch : instrAt (o + 12) = some (.cbz .W64 true (.gpr 13#5) jump)
  target : BitVec.ofNat 64 (o + 12) + jump = BitVec.ofNat 64 4568
  plain : Plain o ∧ Plain (o + 4) ∧ Plain (o + 8) ∧ Plain (o + 12)
  kept : r ≠ 12#5

theorem containerOffsetSite : OffsetSite 4216 27#5 0x154#64 :=
  ⟨i4216, i4220, i4224, i4228, by decide, by decide, by decide⟩

theorem elementOffsetSite : OffsetSite 4476 28#5 0x50#64 :=
  ⟨i4476, i4480, i4484, i4488, by decide, by decide, by decide⟩

def offsetRefusalTrace (base sp K : BitVec 64) (o : Nat) : List Event :=
  [aev base o sp false (K + 0#64), pev base (o + 4) sp, pev base (o + 8) sp,
   pev base (o + 12) sp, pev base 4568 sp]

theorem offset_refusal {base sha ret : BitVec 64} {s t : State} {W : BitVec 64 → Prop}
    {o : Nat} {r : BitVec 5} {jump K X C : BitVec 64} (site : OffsetSite o r jump)
    (ctx : Ctx base sha s F18 W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (reg : t.readReg64 (.gpr 21#5) = K) (cs : CurS s W K X)
    (cur : t.mem.read64 (K + 0#64) = C) (big : (C - t.readReg64 (.gpr r)) >>> 32 ≠ 0#64) :
    ∃ u, Seg base sha ret t u (offsetRefusalTrace base s.sp K o) ∧ Ctx base sha s F18 W u ∧
      u.pc = base + BitVec.ofNat 64 4572 ∧
      u.mem = t.mem ∧ u.readReg64 (.gpr 0#5) = 31#64 ∧
      ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 12#5 → j ≠ 13#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
  obtain ⟨s1, w1, c1, r1⟩ := step_ldr (ret := ret) ctx pc site.plain.1 site.load (by decide) (by decide)
    (by rw [reg]; exact (cs.cur ctx).1)
  rw [reg] at w1 r1
  rw [cur] at r1
  obtain ⟨s2, w2, c2, r2⟩ := step_subr (ret := ret) c1 r1.pc site.plain.2.1 site.sub (by decide) (by decide)
  have pc3 : s2.pc = base + BitVec.ofNat 64 (o + 8) := by
    have h : o + 4 + 4 = o + 8 := by omega
    rw [← h]; exact r2.pc
  obtain ⟨s3, w3, c3, r3⟩ := step_lsr (ret := ret) c2 pc3 site.plain.2.2.1 site.shift
    (by decide) (by decide) (by decide)
  have pc4 : s3.pc = base + BitVec.ofNat 64 (o + 12) := by
    have h : o + 8 + 4 = o + 12 := by omega
    rw [← h]; exact r3.pc
  have shifted : s3.readReg64 (.gpr 13#5) ≠ 0#64 := by
    rw [r3.val, r2.val, r1.val, r1.other _ site.kept]
    exact big
  obtain ⟨s4, w4, c4, r4⟩ := step_cbnz_taken (ret := ret) c3 pc4 site.plain.2.2.2 site.branch site.target shifted
  obtain ⟨u, w5, c5, r5⟩ := step_movz (ret := ret) c4 r4.pc (by decide) i4568 (by decide) (by decide)
  refine ⟨u, ?_, c5, r5.pc, ?_, r5.val, ?_⟩
  · exact w1.trans (w2.trans (w3.trans (w4.trans w5)))
  · rw [r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · intro j h0 h12 h13
    rw [r5.other _ h0, r4.regs, r3.other _ h13, r2.other _ h12, r1.other _ h12]

end Ssz.ARM64.ssz_encode_value
