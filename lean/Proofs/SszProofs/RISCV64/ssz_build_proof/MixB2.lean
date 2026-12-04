import SszProofs.RISCV64.ssz_build_proof.MixB
import SszProofs.RISCV64.MerkleRecBytes
import SszProofs.Reference.LevelWalk

/-! `ssz_build_proof`: the left turn at a mixin level in pass 1 (`mixL1`): the node of the turn
gets the length word (u64 `length`, 24 zero bytes), and `Cr.node` gives the state after it. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Reference (idxBit valueLevel)
open EthLib.Serialization.Ssz (lengthWord)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

local notation "ofN" => BitVec.ofNat 64

/-- The stores of the length word at `x`. -/
def lenW (x : Nat) (len : Nat) : List (Addr × Addr) :=
  [] ++ [(ofN x + 0x0, ofN len)] ++ [(ofN x + 0x8, 0)] ++ [(ofN x + 0x10, 0)] ++ [(ofN x + 0x18, 0)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

theorem lenW_in (x len : Nat) (hx : x + 32 ≤ 2 ^ 64) :
    ∀ y ∈ lenW x len, ∀ j < 8, Within x 32 (y.1 + ofN j) := by
  intro y hy j hj
  have key : ∀ c, c ≤ 24 → Within x 32 (ofN x + ofN c + ofN j) := by
    intro c hc; unfold Within; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  simp only [lenW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact key 0 (by omega)
  · exact key 8 (by omega)
  · exact key 16 (by omega)
  · exact key 24 (by omega)

/-- The level state is kept where the scratch agrees. -/
theorem st_sameS (ent : entry m a) {M M' : Memory} (st : LevelState m (fun p => M.read8 p) a lv w i s)
    (hs : ∀ p, Within a.scratch (scratchSize m a.scratch) p → M'.read8 p = M.read8 p) :
    LevelState m (fun p => M'.read8 p) a lv w i s := by
  obtain ⟨h1, h2, h3⟩ := st_fits ent st
  have F : ∀ x n, a.scratch ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => M.read8 p) (fun p => M'.read8 p) x n := by
    intro x n hx hn j hj
    obtain ⟨-, -, ⟨-, s8, sF⟩, -⟩ := id ent
    unfold Fits at sF
    exact hs _ (by unfold Within addr; rw [toNat_of (by omega)]; omega)
  have s1 := F lv 80 (by omega) (by omega)
  have s2 := F w 8 (by omega) (by omega)
  have ws : workSize (fun p => M'.read8 p) w = workSize (fun p => M.read8 p) w :=
    Ssz.Proofs.Reference.Frame.u64At_same s2
  exact ⟨st.lvLo, st.wEq, st.w8, by rw [ws]; exact st.wEnd, by rw [ws]; exact st.need,
    by rw [Ssz.Proofs.Reference.Frame.levelAt_same s1]; exact st.level, st.sub, st.lev⟩

end

end Ssz.RISCV64.ssz_build_proof
