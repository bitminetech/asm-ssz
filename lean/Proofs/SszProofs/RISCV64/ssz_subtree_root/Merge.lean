import SszProofs.RISCV64.ssz_subtree_root.Turn3

/-! `ssz_subtree_root`: one step of the merge loop (label 21): bit `j` of `k` is 1, so
`h := hash_pair(frontier[j], h)` and `j += 1` (`mergeHash`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun subtreeLeaves)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (Node)

local notation "ofN" => BitVec.ofNat 64

theorem j_le {k j mmv d : Nat} (hj : k % 2 ^ j = 2 ^ j - 1) (hk : k < mmv) (hmm : mmv < 2 ^ 64)
    (hcap : d < 64 → mmv ≤ 2 ^ d) (hd : 64 ≤ d → d = 64) : j ≤ d := by
  have h1 : 2 ^ j - 1 ≤ k := by rw [← hj]; exact Nat.mod_le _ _
  have hp := Nat.two_pow_pos j
  by_cases hd' : d < 64
  · have h2 : 2 ^ j ≤ 2 ^ d := by have := hcap hd'; omega
    exact (Nat.pow_le_pow_iff_right (by omega)).mp h2
  · have h2 : 2 ^ j ≤ 2 ^ 64 := by omega
    have := (Nat.pow_le_pow_iff_right (by omega)).mp h2
    have := hd (by omega); omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem mm_cap : dp m a < 64 → mm m a ≤ 2 ^ dp m a := by
  intro h; unfold mm subtreeLeaves; rw [if_pos h]; exact Nat.min_le_right _ _

theorem jle (ent : entry m a) {k j : Nat} (hj : k % 2 ^ j = 2 ^ j - 1) (hk : k < mm m a) : j ≤ dp m a :=
  j_le hj hk (mm_lt ent) mm_cap (fun h => by have := depth_le64 ent; omega)

/-- The view of the merge test. -/
def viewT (e : Env) (m : Bytes) (a : Args) (k j : Nat) : Regs :=
  regsOf ((7, Alu.eval .srl (ofN k) (ofN j) &&& 0x1) :: (6, ofN j) :: cv e m a ++ [(24, ofN k)])

theorem mergeTest (adm : Adm b e m a) (hb : 128 ≤ b) {u : CPU} {k j : Nat} (M : MemOk b e m a u.mem)
    (hjs : u.mem.read64 (sp1 e + 0x18) = ofN j) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x14ca [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14d4 []
      (viewT e m a k j) A 3 := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have B : RQ Tr e.base u (Q b e m a) 0x14ca [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14cc []
      (Function.update (regsOf (cv e m a ++ [(24, ofN k)])) 6 (some (ofN j)))
      [.fetch (e.base + ofN 0x14ca) 2, .read (sp1 e + 0x18) .double] 1 :=
    q2 hf (load at_ba (by imgS) (by decide) rfl (by decide) rfl (loc_al adm.spAligned big 0x18 (by decide) (by decide))
      (loc_perm adm hb M.auth 0x18 (by decide)).1 hjs) (loc_q adm hb 0x18 (by decide)).1
  have C := (B.trans (q1 hf (aluR at_bc (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (andiR at_c0 (by imgS) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewT cv; wkr

end

end Ssz.RISCV64.ssz_subtree_root
