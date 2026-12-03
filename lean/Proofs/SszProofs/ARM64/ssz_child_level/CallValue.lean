import SszProofs.ARM64.LocalCall
import SszProofs.ARM64.ssz_value_level.Run
import SszProofs.ARM64.ssz_value_level.Footprint

/-!
A BL to `ssz_value_level` (text offset 4832) inside a caller's call, from the
caller's `Ctx`: the BL and the callee's whole call (the checked run lemma
`vrun`) form one flat segment of the caller's call (`Seg.call`), and the
callee's return state holds the callee's `Level` fields with every register but
X0, X9 to X17 and X30 as at the BL. Nothing is assumed about the caller's return
address.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state at the callee's first word after `bl off` from `t`. -/
def callState (t : State) (off : BitVec 64) : State := (t.writeReg64 Reg.lr (t.pc + 4#64)).setPC (t.pc + off)

/-- The event of the BL. -/
def blEv (base : BitVec 64) (o : Nat) (S : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 o, S, [], some (base + BitVec.ofNat 64 4832)⟩

variable {base sha : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem call_value {t : State} {o : Nat} {off r' : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (code : instrAt o = some (.bl off))
    (hoff : BitVec.ofNat 64 o + off = BitVec.ofNat 64 4832) (hsha : base + BitVec.ofNat 64 4832 ≠ sha)
    (perm : LvPerm (callState t off)) (ok : Ok (callState t off)) :
    ∃ f, Seg base sha r' t f (blEv base o t.sp :: trOf base (callState t off)) ∧
      VOut base sha (callState t off) f (GV (callState t off)) ∧
      (callState t off).readReg64 (.gpr 30#5) = base + BitVec.ofNat 64 (o + 4) := by
  have tpc : t.pc + off = base + BitVec.ofNat 64 4832 := by rw [pc, BitVec.add_assoc, hoff]
  have fetched := fetch_at c pc ho code
  have ev : mkEvent sha (.bl off) t = blEv base o t.sp := by
    have tpc' : base + BitVec.ofNat 64 o + off = base + BitVec.ofNat 64 4832 := by rw [← pc]; exact tpc
    simp only [mkEvent, accessesOf, lowOf, targetOf, blEv, pc, tpc', if_neg hsha]
  have u30 : (callState t off).readReg64 (.gpr 30#5) = base + BitVec.ofNat 64 (o + 4) := by
    simp only [callState, setPC_read]
    rw [read_write_eq _ _ _ (by decide), pc, pc_next]
  have linked : Linked base sha (callState t off).mem := by
    simp only [callState, setPC_mem, mem_writeReg64]; exact c.linked
  have running : (callState t off).status = .Running := by
    simp only [callState, setPC_status, status_writeReg64]; exact c.running
  have upc : (callState t off).pc = base + BitVec.ofNat 64 4832 := by simp only [callState, setPC_pc]; exact tpc
  obtain ⟨f, w, out⟩ := vrun linked running upc perm ok
  have callee : RetSeg base sha ((program base sha).evalInst (.bl off) t) f (trOf base (callState t off)) := by
    rw [exec_bl]; exact w.1.retSeg
  have seg := Seg.call (ret := r') c.running fetched rfl callee
  rw [ev] at seg
  exact ⟨f, seg, out, u30⟩

end Ssz.ARM64.ssz_child_level
