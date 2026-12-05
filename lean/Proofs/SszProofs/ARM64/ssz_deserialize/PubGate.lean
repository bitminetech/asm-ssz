import SszProofs.ARM64.ssz_deserialize.WriteGate
import SszProofs.ARM64.ssz_deserialize.PubEvents

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Bridge
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Events before reading the node's fixed serialized size. -/
def gateHeadEvents (base sp node : BitVec 64) : List Event :=
  [pev base 8056 sp, aev base 8060 sp false (node + 24#64), pev base 8064 sp]

/-- Events shared by the variable-capacity acceptance and refusal branches. -/
def gateVariableEvents (base sp node value : BitVec 64) : List Event :=
  gateHeadEvents base sp node ++
    [pev base 8068 sp, aev base 8072 sp false (value + 0#64), pev base 8076 sp, pev base 8080 sp]

/-- Exact events before the clear loop or the small-buffer return. -/
def gateEvents (base sp node value : BitVec 64) (sszSize room size : Nat) : List Event :=
  if sszSize = 0 then
    gateVariableEvents base sp node value ++ if room < size then [] else [pev base 8084 sp]
  else gateHeadEvents base sp node ++ [pev base 8068 sp]

section
variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

/-- Advance a successful measure to the start of the zero fill, or to BUFFER_TOO_SMALL. -/
theorem capacity_gate_trace {u : State} (c : Ctx base sha (s0 s) F18 W u)
    (pc : u.pc = base + BitVec.ofNat 64 8056)
    (hzero : u.readReg64 (.gpr 0#5) = 0#64)
    (node : u.readReg64 (.gpr 20#5) = nodeA s)
    (value : u.readReg64 (.gpr 22#5) = rZ s)
    {sszSize room size : Nat}
    (sizeReg : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 size)
    (sszWord : u.mem.read64 (nodeA s + 24#64) = BitVec.ofNat 64 sszSize)
    (sszFit : sszSize < 2 ^ 64) (roomFit : room < 2 ^ 64) (sizeFit : size < 2 ^ 64)
    (nRead : u.mem.canRead (nodeA s + 24#64) 8 = true)
    (vRead : sszSize = 0 → u.mem.canRead (rZ s + 0#64) 8 = true)
    (vWord : sszSize = 0 → u.mem.read64 (rZ s + 0#64) = BitVec.ofNat 64 room)
    (hp : ∀ o, P (pev base o (S0 s)))
    (pnode : P (aev base 8060 (S0 s) false (nodeA s + 24#64)))
    (pvalue : sszSize = 0 → P (aev base 8072 (S0 s) false (rZ s + 0#64))) :
    if sszSize = 0 ∧ room < size then
      ∃ t, PcTrace base sha ret P 7 u t (gateEvents base (S0 s) (nodeA s) (rZ s) sszSize room size) ∧ Ctx base sha (s0 s) F18 W t ∧ GateAt base u t 8364
    else
      ∃ t, PcTrace base sha ret P 8 u t (gateEvents base (S0 s) (nodeA s) (rZ s) sszSize room size) ∧ Ctx base sha (s0 s) F18 W t ∧ GateAt base u t 8088 ∧
        t.readReg64 (.gpr 11#5) = rZ s + (if sszSize = 0 then 8#64 else 0#64) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_next (ret := ret) c pc (by decide) i8056 hzero
  have nAddr : u1.readReg64 (.gpr 20#5) + 24#64 = nodeA s + 24#64 := by rw [j1.regs, node]
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ldr (ret := ret) c1 j1.pc (by decide) i8060 (by decide) (by decide)
    (by rw [j1.mem, nAddr]; exact nRead)
  rw [nAddr] at s2 r2
  obtain ⟨u3, s3, c3, r3⟩ := qstep_mov (ret := ret) c2 r2.pc (by decide) i8064 (by decide) (by decide)
  have gateHead : PcTrace base sha ret P 3 u u3 (gateHeadEvents base (S0 s) (nodeA s)) :=
    ((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 pnode)).trans (PcTrace.one s3 (hp _))
  have mem3 : u3.mem = u.mem := by rw [r3.mem, r2.mem, j1.mem]
  have keep3 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 11#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j j9 j11
    rw [r3.other j j11, r2.other j j9, j1.regs]
  have x9 : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 sszSize := by
    rw [r3.other 9#5 (by decide), r2.val, j1.mem, sszWord]
  have x11 : u3.readReg64 (.gpr 11#5) = rZ s := by
    rw [r3.val, r2.other 22#5 (by decide), j1.regs, value]
  by_cases hv : sszSize = 0
  · have h9zero : u3.readReg64 (.gpr 9#5) = 0#64 := by rw [x9, hv]
    obtain ⟨u4, s4, c4, j4⟩ := qstep_cbnz_next (ret := ret) c3 r3.pc (by decide) i8068 h9zero
    have vAddr : u4.readReg64 (.gpr 22#5) + 0#64 = rZ s + 0#64 := by
      rw [j4.regs, keep3 _ (by decide) (by decide), value]
    obtain ⟨u5, s5, c5, r5⟩ := qstep_ldr (ret := ret) c4 j4.pc (by decide) i8072 (by decide) (by decide)
      (by rw [j4.mem, mem3, vAddr]; exact vRead hv)
    rw [vAddr] at s5 r5
    obtain ⟨u6, s6, c6, f6⟩ := qstep_cmp (ret := ret) c5 r5.pc (by decide) i8076
    have x9a : u5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 room := by
      rw [r5.val, j4.mem, mem3, vWord hv]
    have x26a : u5.readReg64 (.gpr 26#5) = BitVec.ofNat 64 size := by
      rw [r5.other _ (by decide), j4.regs, keep3 _ (by decide) (by decide), sizeReg]
    have cc : ConditionHolds .CC u6.pstate = decide (room < size) := by
      rw [f6.pstate, x9a, x26a, cc_sub, toNat_ofNat_lt roomFit, toNat_ofNat_lt sizeFit]
    have beforeCmp : PcTrace base sha ret P 6 u u6
        (gateHeadEvents base (S0 s) (nodeA s) ++
          [pev base 8068 (S0 s), aev base 8072 (S0 s) false (rZ s + 0#64), pev base 8076 (S0 s)]) :=
      (((gateHead.trans (PcTrace.one s4 (hp _))).trans (PcTrace.one s5 (pvalue hv))).trans (PcTrace.one s6 (hp _)))
    have mem6 : u6.mem = u.mem := by rw [f6.mem, r5.mem, j4.mem, mem3]
    have keep6 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 11#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
      intro j j9 j11
      rw [f6.regs, r5.other j j9, j4.regs, keep3 j j9 j11]
    by_cases small : room < size
    · rw [if_pos ⟨hv, small⟩]
      obtain ⟨t, st, ct, jt⟩ := qstep_bcond_taken (ret := ret) (d := 8364) c6 f6.pc (by decide) i8080 (by decide)
        (by rw [cc]; exact decide_eq_true small)
      have trace : PcTrace base sha ret P 7 u t
          (gateEvents base (S0 s) (nodeA s) (rZ s) sszSize room size) := by
        simpa only [gateEvents, if_pos hv, if_pos small, List.append_nil, gateVariableEvents, List.append_assoc, List.cons_append, List.nil_append]
          using beforeCmp.trans (PcTrace.one st (hp _))
      exact ⟨t, trace, ct,
        ⟨jt.pc, jt.mem.trans mem6, (jt.regs _).trans (keep6 _ (by decide) (by decide)),
          (jt.regs _).trans (keep6 _ (by decide) (by decide)),
          (jt.regs _).trans (keep6 _ (by decide) (by decide)),
          (jt.regs _).trans (keep6 _ (by decide) (by decide)),
          (jt.regs _).trans (keep6 _ (by decide) (by decide))⟩⟩
    · rw [if_neg (fun h => small h.2)]
      obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_next (ret := ret) c6 f6.pc (by decide) i8080
        (by rw [cc]; exact decide_eq_false small)
      obtain ⟨t, st, ct, rt⟩ := qstep_addi (ret := ret) c7 j7.pc (by decide) i8084 (by decide) (by decide)
      have kept : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 11#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
        intro j j9 j11
        rw [rt.other j j11, j7.regs, keep6 j j9 j11]
      have trace : PcTrace base sha ret P 8 u t
          (gateEvents base (S0 s) (nodeA s) (rZ s) sszSize room size) := by
        simpa only [gateEvents, if_pos hv, if_neg small, gateVariableEvents, List.append_assoc, List.cons_append, List.nil_append]
          using (beforeCmp.trans (PcTrace.one s7 (hp _))).trans (PcTrace.one st (hp _))
      refine ⟨t, trace, ct,
        ⟨rt.pc, by rw [rt.mem, j7.mem, mem6], kept _ (by decide) (by decide), kept _ (by decide) (by decide),
          kept _ (by decide) (by decide), kept _ (by decide) (by decide), kept _ (by decide) (by decide)⟩, ?_⟩
      rw [rt.val, j7.regs, f6.regs, r5.other 22#5 (by decide), j4.regs, keep3 _ (by decide) (by decide), value, if_pos hv, eight_imm]
  · rw [if_neg (fun h => hv h.1)]
    have nz : u3.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [x9]
      exact ofNat_ne_zero hv sszFit
    obtain ⟨t, st, ct, jt⟩ := qstep_cbnz_taken (ret := ret) (d := 8088) c3 r3.pc (by decide) i8068 (by decide) nz
    have trace : PcTrace base sha ret P 8 u t
        (gateEvents base (S0 s) (nodeA s) (rZ s) sszSize room size) := by
      simpa only [gateEvents, if_neg hv] using (gateHead.trans (PcTrace.one st (hp _))).mono (by decide : 4 ≤ 8)
    refine ⟨t, trace, ct,
      ⟨jt.pc, jt.mem.trans mem3, (jt.regs _).trans (keep3 _ (by decide) (by decide)),
        (jt.regs _).trans (keep3 _ (by decide) (by decide)),
        (jt.regs _).trans (keep3 _ (by decide) (by decide)),
        (jt.regs _).trans (keep3 _ (by decide) (by decide)),
        (jt.regs _).trans (keep3 _ (by decide) (by decide))⟩, ?_⟩
    rw [jt.regs, x11, if_neg hv, BitVec.add_zero]

end
end Ssz.ARM64.ssz_deserialize
