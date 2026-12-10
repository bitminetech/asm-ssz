import SszProofs.ARM64.ssz_verify_merkle_proof.Paths
import SszProofs.ARM64.Projection
import SszProofs.ARM64.Bridge
import SszReference.Contract.ssz_verify_merkle_proof

/-!
The ARM64 `Machine` of `ssz_verify_merkle_proof` and the translation of the
contract entry (natural-number addresses) with `Admissible` into the machine
entry `MEntry` (64-bit addresses), and of the values the call reads into the
contract layouts.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (rootAt gindexAt branchNodes branchCount branchOffset branchSize u64At bytesAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Argument registers in ABI order. -/
def argList (a : Args) : List Nat := [a.leaf, a.branch, a.gindex, a.root, a.valid]

/-- The ARM64 machine of `ssz_verify_merkle_proof`: text offset 3264. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 4512 argList

abbrev Adm (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop :=
  Admissible 4512 (argList a) 640 (readable m a) (writable m a) e m

theorem adm_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (h : machine.admissible e m a) : Adm e m a := h

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem reg0 (adm : Adm e m a) : e.state.readReg64 (x 0) = BitVec.ofNat 64 a.leaf := adm.argRegs 0 (by simp [argList])
theorem reg1 (adm : Adm e m a) : e.state.readReg64 (x 1) = BitVec.ofNat 64 a.branch := adm.argRegs 1 (by simp [argList])
theorem reg2 (adm : Adm e m a) : e.state.readReg64 (x 2) = BitVec.ofNat 64 a.gindex := adm.argRegs 2 (by simp [argList])
theorem reg3 (adm : Adm e m a) : e.state.readReg64 (x 3) = BitVec.ofNat 64 a.root := adm.argRegs 3 (by simp [argList])
theorem reg4 (adm : Adm e m a) : e.state.readReg64 (x 4) = BitVec.ofNat 64 a.valid := adm.argRegs 4 (by simp [argList])

theorem room (adm : Adm e m a) : 640 ≤ e.state.sp.toNat := adm.stackBytes ▸ adm.stackRoom

theorem stack_iff (adm : Adm e m a) (p : Address) : stack e p ↔ InStack e.state.sp p := by
  rw [inStack_iff (room adm)]; unfold stack; rw [adm.stackBytes]

theorem notStack_read (adm : Adm e m a) {p : Address} (h : readable m a p) : ¬InStack e.state.sp p := fun hs =>
  (adm.stackApart p ((stack_iff adm p).mpr hs)).2.1 h

theorem notStack_write (adm : Adm e m a) {p : Address} (h : writable m a p) : ¬InStack e.state.sp p := fun hs =>
  (adm.stackApart p ((stack_iff adm p).mpr hs)).2.2 h

theorem off_ofNat (A c : Nat) : BitVec.ofNat 64 A + BitVec.ofNat 64 c = BitVec.ofNat 64 (A + c) :=
  (BitVec.ofNat_add A c).symm

/-! ## The values read -/

theorem g_eq (adm : Adm e m a) : gOf e.state = BitVec.ofNat 64 (gindexAt m a.gindex) := by
  unfold gOf
  rw [argG, reg2 adm, BitVec.add_zero, read64_u64At m _ adm.memory]; rfl

theorem off_eq (adm : Adm e m a) : offOf e.state = BitVec.ofNat 64 (branchOffset m a.branch) := by
  unfold offOf
  rw [argB, reg1 adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat,
    read64_u64At m _ adm.memory]; rfl

theorem cnt_eq (adm : Adm e m a) : cntOf e.state = BitVec.ofNat 64 (branchCount m a.branch) := by
  unfold cntOf
  rw [argB, reg1 adm, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_ofNat,
    read64_u64At m _ adm.memory]; rfl

theorem u64_lt (m : Crypto.Baseline.Memory) (A : Nat) : u64At m A < 2 ^ 64 := by
  rw [u64At_read64 m (Arm64.Memory.ofFn m) (fun _ => rfl) A]; exact BitVec.isLt _

theorem g_toNat (adm : Adm e m a) : (gOf e.state).toNat = gindexAt m a.gindex := by
  rw [g_eq adm]; exact toNat_ofNat_lt (u64_lt m _)

theorem cnt_toNat (adm : Adm e m a) : (cntOf e.state).toNat = branchCount m a.branch := by
  rw [cnt_eq adm]; exact toNat_ofNat_lt (u64_lt m _)

theorem node_eq (adm : Adm e m a) (k : Nat) :
    nodeAddr e.state k = BitVec.ofNat 64 (a.branch + branchOffset m a.branch + 32 * k) := by
  rw [nodeAddr, argB, reg1 adm, off_eq adm, off_ofNat, off_ofNat]

theorem memBytes_bytesAt (mem : Arm64.Memory) (h : ∀ p, mem.read8 p = m p) (A n : Nat) :
    memBytes mem (BitVec.ofNat 64 A) n = bytesAt m A n := by
  simp only [memBytes, bytesAt, Ssz.Layout.byteAt, Ssz.Layout.addr, h, off_ofNat]

theorem leaf_eq (adm : Adm e m a) : leafOf e.state = rootAt m a.leaf := by
  rw [leafOf, argL, reg0 adm, memBytes_bytesAt _ adm.memory]; rfl

theorem root_eq (adm : Adm e m a) : rootOf e.state = rootAt m a.root := by
  rw [rootOf, argR, reg3 adm, memBytes_bytesAt _ adm.memory]; rfl

theorem branch_eq (adm : Adm e m a) : branchOf e.state = branchNodes m a.branch := by
  rw [branchOf, branchNodes, cnt_toNat adm]
  apply List.map_congr_left
  intro k _
  rw [node_eq adm, memBytes_bytesAt _ adm.memory]

end

end Ssz.ARM64.ssz_verify_merkle_proof
