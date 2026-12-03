import SszProofs.RISCV64.ssz_verify_merkle_proof.Body

/-! The loop of `ssz_verify_merkle_proof` by induction on the level: after `i`
levels the loop head holds `nodeVal m a i`, the climb of the loop-level
reference over the first `i` branch nodes. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (gindexAt branchCount branchOffset)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)

/-- The accesses of the first `i` levels. -/
noncomputable def loopAcc (base : Addr) (S branch off g : Nat) : Nat → List Access
  | 0 => []
  | i + 1 => loopAcc base S branch off g i ++
      bodyAcc base S (BitVec.ofNat 64 (branch + off + 32 * i)) (bitOf g i)

def loopSteps (g : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => loopSteps g i + bodySteps (bitOf g i)

theorem loop {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a)
    (hg2 : 2 ≤ gindexAt m a.gindex) (hn : branchCount m a.branch = Nat.log2 (gindexAt m a.gindex)) :
    ∀ i, i ≤ branchCount m a.branch → ∃ c, Seg e.base e.cpu.mem e.cpu 0 c 0
        (acc3 e.base (e.cpu.reg 2) a (gindexAt m a.gindex) ++
          loopAcc e.base (e.cpu.reg 2).toNat a.branch (branchOffset m a.branch) (gindexAt m a.gindex) i)
        (steps3 (gindexAt m a.gindex) + loopSteps (gindexAt m a.gindex) i)
        (List.replicate i "crypto_sha256") ∧ Head e m a i c := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨c, g, hc⟩ := toHead ent adm hg2 hn
    exact ⟨c, g.cast (by simp [loopAcc]) (by simp [loopSteps]) rfl, hc⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, g, hc⟩ := ih (by omega)
    obtain ⟨c', g', hc'⟩ := body ent adm hc g.auth (by omega) hn
    refine ⟨c', (g.trans g').cast (by simp [loopAcc, nodeAt]) (by simp [loopSteps]; omega) ?_, hc'⟩
    rw [List.replicate_succ']

end Ssz.RISCV64.ssz_verify_merkle_proof
