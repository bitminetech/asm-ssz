import SszProofs.RISCV64.ssz_subtree_root.Zero

/-! `ssz_subtree_root`: the frontier and `h` that memory holds (`Fm`, `Hm`), the leaf function,
and the state at the head of the leaf loop (`AtL`, offset 0x14b0). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafRoot setSlot)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)

local notation "ofN" => BitVec.ofNat 64

/-- The leaves of the level at entry. -/
def leafF (m : Bytes) (a : Args) : Nat → ByteArray := leafRoot (D m a) m (valueFuel (D m a)) (L m a)

/-- The frontier that memory holds: slots `0 … depth`, nothing above. -/
def Fm (m : Bytes) (a : Args) (M : Memory) : Frontier :=
  fun i => if i ≤ dp m a then rootAt (fun p => M.read8 p) (fr a i) else ByteArray.empty

/-- The node `h` that memory holds. -/
def Hm (m : Bytes) (a : Args) (M : Memory) : ByteArray := rootAt (fun p => M.read8 p) (hN m a)

/-- The state at the head of the leaf loop (label 20), `k` leaves done. -/
structure AtL (b : Nat) (e : Env) (m : Bytes) (a : Args) (r0 : Frontier × ByteArray) (k : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x14b0
  regs : Regs9 e m a u
  k24 : u.reg 24 = ofN k
  mem : MemOk b e m a u.mem
  hk : k ≤ mm m a
  inv : leafLoop (leafF m a) (lo m a) (mm m a) k (Fm m a u.mem) (Hm m a u.mem) = r0

theorem Fm_congr {m : Bytes} {a : Args} {M M' : Memory}
    (h : ∀ i, i ≤ dp m a → rootAt (fun p => M'.read8 p) (fr a i) = rootAt (fun p => M.read8 p) (fr a i)) :
    Fm m a M' = Fm m a M := by
  funext i
  unfold Fm
  split
  · next hi => exact h i hi
  · rfl

theorem Fm_set {m : Bytes} {a : Args} {M M' : Memory} {j : Nat} (hj : j ≤ dp m a) {x : ByteArray}
    (h1 : rootAt (fun p => M'.read8 p) (fr a j) = x)
    (h2 : ∀ i, i ≤ dp m a → i ≠ j → rootAt (fun p => M'.read8 p) (fr a i) = rootAt (fun p => M.read8 p) (fr a i)) :
    Fm m a M' = setSlot (Fm m a M) j x := by
  funext i
  unfold Fm setSlot
  beta_reduce
  by_cases hij : i = j
  · subst hij; rw [if_pos hj, if_pos rfl, h1]
  · rw [if_neg hij]
    by_cases hi : i ≤ dp m a
    · rw [if_pos hi, if_pos hi]; exact h2 i hi hij
    · rw [if_neg hi, if_neg hi]

end Ssz.RISCV64.ssz_subtree_root
