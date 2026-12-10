import SszProofs.ARM64.ssz_encode_value.Cont1
import SszProofs.ARM64.ssz_encode_value.Saved

/-!
Label 40, pass 1 (label 41): `P1 k`, the head at 444 after `k` fields, and `p1_step`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt TypeField byteAt HoldsU64 HoldsBytes formPlace)
open Ssz.Reference (nodeRec fieldRecs fieldVariable holeBytes patchOffset encFixedPass)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep fieldSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The field table base the code computes. -/
abbrev F25 (m : Bytes) (a : Args) : BitVec 64 :=
  BitVec.ofNat 64 ((D m a).base + (D m a).fieldsOffset) + (BitVec.ofNat 64 (nd m a).element <<< 5)

/-- The head of label 41 after `k` fields. -/
structure P1 (e : Env) (m : Bytes) (a : Args) (v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : At e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 5332
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v
  x25 : u.readReg64 (.gpr 25#5) = F25 m a
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (fsl m a).length
  x27 : u.readReg64 (.gpr 27#5) = Oc m a
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (fP m a v k).size)
  out : writes m a = true → OutH (fun p => u.mem.read8 p) (out m a) (fP m a v k) (H1 (fsl m a) k)
  len : evs.length + Rs (fsl m a) k ≤ 60 + 256 * encMeasure m a * (fP m a v k).size
  hk : k ≤ (fsl m a).length
  saved : SavedOut e m a u.mem

section
variable {e : Env} {m : Bytes} {a : Args}

theorem fP_le {v k : Nat} (hk : k ≤ (fsl m a).length) : (fP m a v k).size ≤ (fP m a v (fsl m a).length).size := by
  unfold fP fixedPre
  rw [List.take_length]
  conv => rhs; rw [← List.take_append_drop k (fsl m a)]
  rw [List.foldl_append]
  refine Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono _ (fun o f => ?_) _ _
  unfold fixedStep; split
  · simp [Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]
  · exact Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _

theorem recAt_eq {u : State} {k : Nat} (x25 : u.readReg64 (.gpr 25#5) = F25 m a)
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k) :
    recAt u = BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) := by
  unfold recAt; rw [x25, x28, F25, rec_eq]

theorem fval {k : Nat} (hk : k < (fsl m a).length) :
    u64At m ((D m a).fieldAddr ((nd m a).element + k) + 0) = ((fsl m a)[k]).node ∧
    u64At m ((D m a).fieldAddr ((nd m a).element + k) + 8) = ((fsl m a)[k]).memOffset ∧
    u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) = ((fsl m a)[k]).sszOffset ∧
    u64At m ((D m a).fieldAddr ((nd m a).element + k) + 24) = ((fsl m a)[k]).flags := by
  rw [fsl_get hk]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem fvar_lsb {k : Nat} (hk : k < (fsl m a).length) :
    (BitVec.ofNat 64 ((fsl m a)[k]).flags).getLsbD 0 = fieldVariable ((fsl m a)[k]) := by
  rw [lsb0 _ (by rw [fsl_get hk]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)]; rfl

end

end Ssz.ARM64.ssz_encode_value
