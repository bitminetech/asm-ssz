import SszProofs.X86_64.ssz_verify_merkle_proof.Turn

/-! The loop of `ssz_verify_merkle_proof` by induction on the level: from
`Head 0 leaf`, `k ≤ count` turns reach `Head k`, and at `k = count` the running
node is the whole walk `verifyClimb index 0 leaf branch`. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of the first `k` turns. -/
def loopAcc (sp : Val) (b g : Nat) (S : List DataAccess) : Nat → List DataAccess
  | 0 => []
  | k + 1 => loopAcc sp b g S k ++ iterAcc sp (BitVec.ofNat 64 (b + 32 * k)) (g.testBit k) S

/-- The instructions of the first `k` turns. -/
def loopLen (g : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => loopLen g k + iterLen (g.testBit k)

theorem loopLen_le (g : Nat) : ∀ k, loopLen g k ≤ k * (30 + Crypto.X86_64.callSteps 64)
  | 0 => by simp [loopLen]
  | k + 1 => by
    have := loopLen_le g k
    have : iterLen (g.testBit k) ≤ 30 + Crypto.X86_64.callSteps 64 := by
      unfold iterLen; cases g.testBit k <;> simp
    simp only [loopLen, Nat.succ_mul]
    omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem loop {s0 : Cpu} (h0 : Head e m a 0 (leafOf m a) s0) :
    ∀ k, k ≤ dOf m a → ∃ s tr cur, Piece e s0 s tr
      (loopAcc (SP (e := e)) (bOf m a) (gOf m a) (shaAcc e.link (e.cpu.regs.get .rsp).toNat) k) (loopLen (gOf m a) k) k ∧
      Safe e m a (loopAcc (SP (e := e)) (bOf m a) (gOf m a) (shaAcc e.link (e.cpu.regs.get .rsp).toNat) k) ∧
      Head e m a k cur s
  | 0, _ => ⟨s0, [], _, Piece.nil e s0, Safe.nil e m a, h0⟩
  | k + 1, hk => by
    obtain ⟨s, tr, cur, pc, sf, hd⟩ := loop h0 k (by omega)
    obtain ⟨s', tr', pc', sf', hd'⟩ := h.turn hd (by omega)
    exact ⟨s', tr ++ tr', _, pc.append pc', sf.append sf', hd'⟩

/-- At the last level the running node is the whole walk. -/
theorem walk_done {cur : ByteArray} {s : Cpu} (hd : Head e m a (dOf m a) cur s) :
    cur = verifyClimb (gOf m a) 0 (leafOf m a) (nodesOf m a) := by
  have := hd.walk
  rw [List.drop_eq_nil_of_le (by rw [nodes_length])] at this
  simpa [verifyClimb] using this

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
