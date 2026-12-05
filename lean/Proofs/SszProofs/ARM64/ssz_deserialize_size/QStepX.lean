import SszProofs.ARM64.ssz_deserialize_size.QCall
import SszProofs.ARM64.ssz_verify_merkle_proof.Exec

/-!
Step lemma over `QPlain` for ADR (`qstep_adr`), which the Merkle helpers lack.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut pc_next)

set_option maxRecDepth 100000

theorem qexec_adr (prog : Program) (s : State) (rd : Reg) (off : BitVec 64) :
    prog.evalInst (.adr false rd off) s = (s.writeReg64 rd (s.pc + off)).advancePC := by
  simp [Program.evalInst, execInstWithSvc]

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem qstep_adr {t : State} {o : Nat} {rd : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.adr false (.gpr rd) off)) (hF : F rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ u, Seg base sha ret t u [pev base o s.sp] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.pc + off) :=
  qstep_plainReg c pc ho code rfl (qexec_adr _ _ _ _) rfl hF h31

end Ssz.ARM64.MerkleRec
