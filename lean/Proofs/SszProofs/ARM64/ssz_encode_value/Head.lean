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

theorem enter_code : EnterCode 3632 144 where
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

theorem leave_code : LeaveCode 4580 144 where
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

end Ssz.ARM64.ssz_encode_value
