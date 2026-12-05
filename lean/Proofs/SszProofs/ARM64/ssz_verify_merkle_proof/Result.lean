import SszProofs.ARM64.ssz_verify_merkle_proof.Bound
import SszProofs.ARM64.ssz_verify_merkle_proof.EntryOf
import SszProofs.Reference.VerifyWalk

/-!
The result bridge of `ssz_verify_merkle_proof`: the `Outcome` of the machine
call is the contract result, through the loop-level reference
`Ssz.Reference.verifyWalk` (`result_iff_walk`, `walk_eq`).
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (rootAt gindexAt branchNodes branchCount branchOffset branchSize u64At bytesAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem branchOf_length (s : State) : (branchOf s).length = (cntOf s).toNat := by simp [branchOf]

theorem done_valid {e : Env} {m : Crypto.Baseline.Memory} {a : Args} {f : State} {code : BitVec 64}
    (he : entry m a) (adm : Adm e m a) (d : Done e.state f code (fun _ => False)) :
    Ssz.Layout.SameBytes m (fun p => f.mem.read8 p) a.valid 8 := by
  intro i hi
  have E := entry_of he adm
  obtain ⟨-, -, -, -, -, vF, -⟩ := he
  unfold Ssz.Layout.Fits at vF
  show f.mem.read8 _ = _
  rw [d.same _ ?_ id, adm.memory]
  apply E.validOut
  rw [argV, reg4 adm, BitVec.add_zero, Ssz.Layout.addr, ← off_ofNat]
  exact within_offset _ i 8 hi (by omega)

theorem result_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} {f : State} (he : entry m a)
    (adm : Adm e m a) (out : Outcome e.state f) :
    spec.result m a (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p) := by
  rw [Ssz.Proofs.Reference.VerifyWalk.result_iff_walk, walk_eq, ← leaf_eq adm, ← root_eq adm, ← branch_eq adm,
    ← g_toNat adm, branchOf_length]
  have dl := depth_lt e.state
  unfold Outcome at out
  by_cases hg : gOf e.state = 0#64
  · rw [if_pos hg] at out
    have h0 : (gOf e.state).toNat = 0 := by rw [hg]; rfl
    rw [if_pos h0]
    exact ⟨by rw [out.x0]; rfl, done_valid he adm out⟩
  have h0 : ¬(gOf e.state).toNat = 0 := fun h => hg (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  rw [if_neg hg] at out
  rw [if_neg h0]
  by_cases hd : depthOf e.state = 0
  · rw [if_pos hd] at out
    rw [if_pos (show Nat.log2 (gOf e.state).toNat = 0 from hd)]
    exact ⟨by rw [out.x0]; rfl, done_valid he adm out⟩
  rw [if_neg hd] at out
  rw [if_neg (show ¬Nat.log2 (gOf e.state).toNat = 0 from hd)]
  have iff : (cntOf e.state).toNat ≠ Nat.log2 (gOf e.state).toNat ↔ cntOf e.state ≠ BitVec.ofNat 64 (depthOf e.state) := by
    constructor
    · intro h h'; apply h; rw [h', toNat_ofNat_lt (by omega)]; rfl
    · intro h h'; apply h; apply BitVec.eq_of_toNat_eq; rw [h', toNat_ofNat_lt (by omega)]; rfl
  by_cases hc : cntOf e.state ≠ BitVec.ofNat 64 (depthOf e.state)
  · rw [if_pos hc] at out
    rw [if_pos (iff.mpr hc)]
    exact ⟨by rw [out.x0]; rfl, done_valid he adm out⟩
  rw [if_neg hc] at out
  rw [if_neg (fun h => hc (iff.mp h))]
  obtain ⟨d, v⟩ := out
  refine ⟨by rw [d.x0]; rfl, ?_⟩
  rw [u64At_read64 _ f.mem (fun _ => rfl), ← reg4 adm, ← BitVec.add_zero (e.state.readReg64 (x 4))]
  show (f.mem.read64 (argV e.state + 0#64)).toNat = _
  rw [v]
  unfold nodeOf
  split <;> rfl

end Ssz.ARM64.ssz_verify_merkle_proof
