import SszProofs.ARM64.ssz_verify_merkle_proof.Footprint

/-!
The instruction count of `ssz_verify_merkle_proof`: at most 58 asm-ssz
instructions outside the loop, at most 22 per level, and 6264 for each call of
`crypto_sha256`, one per level.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

theorem iter_len (base sha S A : BitVec 64) (bit : Bool) : (iterTrace base sha S A bit).length ≤ 22 := by
  cases bit <;> simp [iterTrace, iterPre, iterPost, copyTrace]

theorem loop_len (base sha S B off g : BitVec 64) :
    ∀ m k, (loopTrace base sha S B off g k m).length ≤ 22 * m
  | 0, _ => by simp [loopTrace]
  | m + 1, k => by
    simp only [loopTrace, List.length_append]
    have := iter_len base sha S (B + off + BitVec.ofNat 64 (32 * k)) (g.toNat.testBit k)
    have := loop_len base sha S B off g m (k + 1)
    omega

theorem own_len (base sha : BitVec 64) (s : State) :
    (ownTrace base sha s).length + callsOf s * 6264 ≤ 58 + (cntOf s).toNat * 6286 := by
  unfold ownTrace ownTraceOf callsOf callsOfV
  split
  · simp [preTrace, enterTrace, leaveTrace]; omega
  split
  · simp [preTrace, enterTrace, leaveTrace, depthTrace]; omega
  split
  · simp [preTrace, enterTrace, leaveTrace, depthTrace, countTrace]; omega
  · have := loop_len base sha s.sp (argB s) (offOf s) (gOf s) (cntOf s).toNat 0
    simp only [List.length_append, preTrace, enterTrace, depthTrace, countTrace, setupTrace, copyTrace,
      finalTrace, leaveTrace, List.length_cons, List.length_nil]
    omega

end Ssz.ARM64.ssz_verify_merkle_proof
