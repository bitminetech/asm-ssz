import SszProofs.ARM64.ssz_encode_value.Head
import SszProofs.ARM64.ssz_value_level.Mid

/-!
A compare with an immediate and the conditional branch after it, as one
two-step segment: `cmp rn, #imm` at `o`, `b.cc` at `o + 4`, for EQ, NE and HI.
Each lemma gives the target and keeps memory and every general register.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_value_level (Ctx pev aev eq_iff ne_iff hi_iff)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The facts of a test: no register or memory change. -/
structure TestOut (base : BitVec 64) (d : Nat) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 d
  mem : u.mem = t.mem
  regs : ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

theorem test {t : State} {o d : Nat} {rn : Reg} {imm : BitVec 12} {cc : CondCode} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (ho4 : Plain (o + 4))
    (c1 : instrAt o = some (.addSubImm .W64 .SUBS .xzr rn imm false)) (c2 : instrAt (o + 4) = some (.bCond cc off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 d) (b : Bool)
    (hb : ConditionHolds cc (subFlags (t.readReg64 rn) (imm.zeroExtend 64)) = b) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if b then d else o + 8) t u := by
  obtain ⟨u1, s1, k1, f1⟩ := step_cmpi (ret := ret) c pc ho c1
  cases b
  · obtain ⟨u2, s2, k2, j2⟩ := step_bcond_next (ret := ret) k1 f1.pc ho4 c2 (by rw [f1.pstate, hb])
    exact ⟨u2, s1.trans s2, k2, by rw [j2.pc, if_neg (by decide), show o + 4 + 4 = o + 8 by omega],
      by rw [j2.mem, f1.mem], fun j => by rw [j2.regs, f1.regs]⟩
  · obtain ⟨u2, s2, k2, j2⟩ := step_bcond_taken (ret := ret) k1 f1.pc ho4 c2 hd (by rw [f1.pstate, hb])
    exact ⟨u2, s1.trans s2, k2, by rw [j2.pc]; rfl, by rw [j2.mem, f1.mem], fun j => by rw [j2.regs, f1.regs]⟩

theorem test_eq {t : State} {o d : Nat} {rn : Reg} {imm : BitVec 12} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (ho4 : Plain (o + 4))
    (c1 : instrAt o = some (.addSubImm .W64 .SUBS .xzr rn imm false)) (c2 : instrAt (o + 4) = some (.bCond .EQ off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 d) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if t.readReg64 rn = imm.zeroExtend 64 then d else o + 8) t u := by
  have := test (ret := ret) c pc ho ho4 c1 c2 hd _ (eq_iff _ _)
  simpa only [decide_eq_true_eq] using this

theorem test_ne {t : State} {o d : Nat} {rn : Reg} {imm : BitVec 12} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (ho4 : Plain (o + 4))
    (c1 : instrAt o = some (.addSubImm .W64 .SUBS .xzr rn imm false)) (c2 : instrAt (o + 4) = some (.bCond .NE off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 d) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if t.readReg64 rn = imm.zeroExtend 64 then o + 8 else d) t u := by
  have := test (ret := ret) c pc ho ho4 c1 c2 hd _ (ne_iff _ _)
  by_cases h : t.readReg64 rn = imm.zeroExtend 64 <;> simpa [h] using this

theorem test_hi {t : State} {o d : Nat} {rn : Reg} {imm : BitVec 12} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (ho4 : Plain (o + 4))
    (c1 : instrAt o = some (.addSubImm .W64 .SUBS .xzr rn imm false)) (c2 : instrAt (o + 4) = some (.bCond .HI off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 d) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if (imm.zeroExtend 64 : BitVec 64).toNat < (t.readReg64 rn).toNat then d else o + 8) t u := by
  have := test (ret := ret) c pc ho ho4 c1 c2 hd _ (hi_iff _ _)
  simpa only [decide_eq_true_eq] using this

end Ssz.ARM64.ssz_encode_value
