import SszProofs.ARM64.ssz_serialize_size.ZCall
import SszProofs.ARM64.ssz_verify_merkle_proof.Exec

/-!
Step lemmas over `ZPlain` for the three instruction forms of `ssz_serialize_size` and `ssz_serialize` that
the Merkle helpers lack: ADR (`zstep_adr`), CSET (`zstep_cset`, CSINC on NE) and
LSL #1 (`zstep_lsl1`, UBFM 63 62).
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut pc_next exec_cset_eq)

set_option maxRecDepth 100000

section
variable (prog : Program) (s : State)

theorem zexec_adr (rd : Reg) (off : BitVec 64) :
    prog.evalInst (.adr false rd off) s = (s.writeReg64 rd (s.pc + off)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]

theorem zexec_lsl1 (rd rn : Reg) :
    prog.evalInst (.bitfield .W64 .UBFM rd rn 63 62) s = (s.writeReg64 rd (s.readReg64 rn <<< 1)).advancePC := by
  have h : ∀ d v : BitVec 64, evalBitfield .W64 .UBFM d v 63 62 = v <<< 1 := fun _ _ => rfl
  simp only [Program.evalInst, execInstWithSvc, execBitfield, State.readReg, State.writeReg, h]

end

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem zstep_adr {t : State} {o : Nat} {rd : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : ZPlain o)
    (code : instrAt o = some (.adr false (.gpr rd) off)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.pc + off) :=
  zstep_plainReg c pc ho code rfl (zexec_adr _ _ _ _) rfl hF h31

theorem zstep_cset {t : State} {o : Nat} {rd : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : ZPlain o)
    (code : instrAt o = some (.condSelect .W64 .CSINC (.gpr rd) .xzr .xzr .NE)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (if t.pstate.z = true then 1#64 else 0#64) :=
  zstep_plainReg c pc ho code rfl (exec_cset_eq _ _ _) rfl hF h31

theorem zstep_lsl1 {t : State} {o : Nat} {rd : BitVec 5} {rn : Reg}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : ZPlain o)
    (code : instrAt o = some (.bitfield .W64 .UBFM (.gpr rd) rn 63 62)) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.readReg64 rn <<< 1) :=
  zstep_plainReg c pc ho code rfl (zexec_lsl1 _ _ _ _) rfl hF h31

end Ssz.ARM64.MerkleRec
