import SszProofs.ARM64.ssz_deserialize.PubFinish
import SszProofs.ARM64.ssz_deserialize.WriteReference
import SszProofs.ARM64.ssz_deserialize.Paths4

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The complete post-call write trace before the common epilogue. -/
def writeReturnEvents (base sp context node kind : BitVec 64) (sszSize : Nat) : List Event :=
  (if sszSize = 0 then variableReturnEvents base sp context kind True
    else fixedReturnEvents base sp context node True) ++ [pev base 9608 sp]

/-- Advance the accepted fixed or variable write call through its post-call check to LEAVE. -/
theorem at_write_leave_trace (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f)
    (pc : f.pc = e.base + BitVec.ofNat 64 (if (rootNode m a.type).sszSize = 0 then 9556 else 9516))
    (x0 : f.readReg64 (.gpr 0#5) = 0#64) (x19 : f.readReg64 (.gpr 19#5) = cA e.state)
    (x20 : f.readReg64 (.gpr 20#5) = nodeA e.state) (x24 : f.readReg64 (.gpr 24#5) = kindW e.state)
    (x25 : f.readReg64 (.gpr 25#5) = rZ e.state)
    (trail : (rootNode m a.type).sszSize ≠ 0 ∨ ¬ (kindW e.state = 4#64 ∨ kindW e.state = 6#64) →
      f.mem.read64 (S0 e.state + 0x80#64) = f.mem.read64 (cA e.state + 0x18#64)) :
    ∃ t, PcTrace e.base e.sha (ret e) (OK e m a) 14 f t
        (writeReturnEvents e.base (S0 e.state) (cA e.state) (nodeA e.state) (kindW e.state) (rootNode m a.type).sszSize) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧
      t.pc = e.base + BitVec.ofNat 64 9616 ∧ t.mem = f.mem ∧ t.readReg64 (.gpr 0#5) = 0#64 := by
  have cA18 : cA e.state + 0x18#64 = rS e.state + BitVec.ofNat 64 120 := by
    show rS e.state + (0x060#12 : BitVec 12).zeroExtend 64 + BitVec.ofNat 64 24 = _
    rw [cA_add]
  have rdEnd : f.mem.canRead (cA e.state + 0x18#64) 8 = true := by
    rw [cA18]; exact scr_read he A big c (k := 120) (by decide)
  have rdPos : f.mem.canRead (S0 e.state + 0x80#64) 8 = true :=
    frame_read A c (k := 128) (by decide)
  have endOK : OK e m a (aev e.base 9588 (S0 e.state) false (cA e.state + 0x18#64)) :=
    ok_cA he A big (k := 24) (by decide)
  have posOK : OK e m a (aev e.base 9584 (S0 e.state) false (S0 e.state + 0x80#64)) :=
    ok_frame A (c := 128) (by decide)
  by_cases var : (rootNode m a.type).sszSize = 0
  · rw [if_pos var] at pc
    obtain ⟨u, p, cu, exit, _⟩ := variable_write_status_trace (ret := ret e) c pc c.sp x19 x24 x25 (al0 A)
      (frame_read A c (k := 136) (by decide)) rdPos rdEnd (fun _ => ok_pev A)
      (ok_frame A (c := 136) (by decide)) posOK endOK x0
    obtain ⟨t, q, ct, pcT, tm, r0⟩ := write_exit_trace (ret := ret e) cu exit (ok_pev A)
    refine ⟨t, ?_, ct, pcT, tm, ?_⟩
    · rw [writeReturnEvents, if_pos var]
      by_cases k4 : kindW e.state = 4#64
      · simpa only [variableReturnEvents, if_pos k4] using p.trans q
      · by_cases k6 : kindW e.state = 6#64
        · simpa only [variableReturnEvents, if_neg k4, if_pos k6] using p.trans q
        · have consumed := trail (Or.inr (fun h => h.elim k4 k6))
          simpa only [variableReturnEvents, if_neg k4, if_neg k6, writeTrailEvents, if_pos consumed, if_pos trivial]
            using p.trans q
    · by_cases kind : kindW e.state = 4#64 ∨ kindW e.state = 6#64
      · rw [r0, if_pos kind]; rfl
      · rw [r0, if_neg kind, if_pos (trail (Or.inr kind))]; rfl
  · rw [if_neg var] at pc
    obtain ⟨u, p, cu, exit, _⟩ := fixed_write_status_trace (ret := ret e) c pc c.sp x19 x20 (al0 A)
      (rdN he A (k := 32) (by decide)) rdPos rdEnd (fun _ => ok_pev A)
      (ok_node he A (k := 32) (by decide)) posOK endOK x0
    obtain ⟨t, q, ct, pcT, tm, r0⟩ := write_exit_trace (ret := ret e) cu exit (ok_pev A)
    have consumed := trail (Or.inl var)
    refine ⟨t, ?_, ct, pcT, tm, by rw [r0, if_pos consumed]; rfl⟩
    simpa only [writeReturnEvents, if_neg var, fixedReturnEvents, writeTrailEvents, if_pos consumed, if_pos trivial]
      using (p.trans q).mono (by decide : 10 ≤ 14)

end
end Ssz.ARM64.ssz_deserialize
