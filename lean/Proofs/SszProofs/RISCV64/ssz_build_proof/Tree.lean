import SszProofs.RISCV64.ssz_build_proof.MixC
import SszProofs.Reference.GindexArith

/-! `ssz_build_proof`: the tree loop state at label 36 (0xc94, `At36`), frame word reads after
frame stores, and the entry from label 35 (`tree_entry`, 0xc78 to 0xc94). -/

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
open Ssz.Reference (idxBit treeLoop valueLevel treeDepth)
open Ssz.Proofs.Reference

local notation "ofN" => BitVec.ofNat 64

/-- `q` after a turn. -/
abbrev qNext (m : Bytes) (a : Args) (T step q : Nat) : Nat := 2 * q + idxBit (index m a) (T - (step + 1))

/-- The sibling range start of a turn: the tree of depth `TD` starts at leaf `base`. -/
abbrev sibLo (m : Bytes) (a : Args) (base TD T step q : Nat) : Nat :=
  base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))

/-- The depth of a value level is at most 64. -/
theorem depth64 (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) : (refL m a i s).depth ≤ 64 := by
  rw [SubtreeContract.valueLevel_depth, GindexArith.depthFor_eq_treeDepth]
  have hc := MerkleWalkBounds.node_chunks_lt (descriptorAt m a.type) i
  unfold treeDepth
  split
  · omega
  · rename_i hne
    have := (Nat.log2_lt hne).mpr (show _ < 2 ^ 64 by omega)
    omega

/-- The tree loop state at label 36: the tree of depth `TD` starts at leaf `base` (slots 0x58 and
0x60); `T` index bits for the tree, `step` turns taken, `q` the path so far, `nodes` the nodes of the
turns taken (written in pass 1). -/
structure At36 (b : Nat) (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used0 : Nat)
    (acc : List ByteArray) (base TD T step q : Nat) (nodes : List ByteArray) (u : CPU) : Prop where
  cr : Cr b e m a P lv w i s (used0 + step) (acc ++ nodes) u
  pc : u.pc = e.base + ofN 0xc94
  tW : u.mem.read64 (sp1 e + 0x50) = ofN T
  dW : u.mem.read64 (sp1 e + 0x58) = ofN TD
  bW : u.mem.read64 (sp1 e + 0x60) = ofN base
  qW : u.mem.read64 (sp1 e + 0x40) = ofN q
  sW : u.mem.read64 (sp1 e + 0x48) = ofN step
  hT : T = dD m a - used0
  sT : step ≤ T
  sD : step ≤ TD
  TDle : TD ≤ 64
  TDd : TD ≤ (refL m a i s).depth
  rs : Ssz.Contract.L0.RangeStart (refL m a i s).depth base TD
  b64 : base < 2 ^ 64
  qlt : q < 2 ^ step
  tl : treeLoop (sibR m a i s) base (index m a) T TD step q nodes =
    treeLoop (sibR m a i s) base (index m a) T TD 0 0 []
  alen : P = 1 → (acc ++ nodes).length = used0 + step

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- Two frame words at different offsets are apart. -/
theorem fr_sep (big : 208 ≤ (e.cpu.reg 2).toNat) {j k : Nat} (hj : j % 8 = 0) (hk : k % 8 = 0) (hjk : j ≠ k)
    (hj' : j + 8 ≤ 208) (hk' : k + 8 ≤ 208) : ∀ i < 8, 8 ≤ (sp1 e + ofN k + ofN i - (sp1 e + ofN j)).toNat := by
  intro i hi
  generalize sp1 e = X
  have : j + 8 ≤ k ∨ k + 8 ≤ j := by omega
  rcases this with h | h <;> bv_omega

theorem fr_sepL (big : 208 ≤ (e.cpu.reg 2).toNat) {y x : Addr} {j k : Nat} (hy : y = sp1 e + ofN k)
    (hx : x = sp1 e + ofN j) (hj : j % 8 = 0) (hk : k % 8 = 0) (hjk : j ≠ k)
    (hj' : j + 8 ≤ 208) (hk' : k + 8 ≤ 208) : ∀ i < 8, 8 ≤ (y + ofN i - x).toNat := by
  subst hy hx; exact fr_sep big hj hk hjk hj' hk'

theorem snoc_hit (M : Memory) (W : List (Addr × Addr)) (x v : Addr) : (writes M (W ++ [(x, v)])).read64 x = v :=
  Ssz.RISCV64.Mem.writes_read64_at _ _ [] _ _ (fun y hy => absurd hy List.not_mem_nil)

theorem snoc_miss (M : Memory) (W : List (Addr × Addr)) {x y v : Addr} (h : ∀ i < 8, 8 ≤ (y + ofN i - x).toNat) :
    (writes M (W ++ [(x, v)])).read64 y = (writes M W).read64 y := by
  rw [Ssz.RISCV64.Mem.writes_append]
  exact Ssz.RISCV64.Mem.writes_read64_outside _ _ _ fun z hz i hi => by
    simp only [List.mem_singleton] at hz; subst hz; exact h i hi

/-- A frame word is apart from a writable byte. -/
theorem fr_sepW (adm : Adm b e m a) (hb : 208 ≤ b) {k : Nat} (hk : k + 8 ≤ 112) {x : Addr}
    (hx : ∀ j < 8, writable m a (x + ofN j)) : ∀ i < 8, 8 ≤ (sp1 e + ofN k + ofN i - x).toNat := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  exact ssz_hash_tree_root.sep8 (Machine.stack b e) (writable m a) (fun i hi => fr_stack hb big hk hi) hx
    (fun p h1 h2 => (adm.stackApart p h1).2.2 h2)

end

end Ssz.RISCV64.ssz_build_proof
