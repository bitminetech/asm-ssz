import SszProofs.RISCV64.ssz_get_generalized_index.Spec
import SszProofs.RISCV64.ssz_get_generalized_index.Listed

/-! The loop body of `ssz_get_generalized_index`, segment by segment. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

theorem span_ge : 0x2480 ≤ imageSpan := by unfold imageSpan Image.shaOffset; omega

macro "img" : tactic => `(tactic| exact Nat.le_trans (by decide) span_ge)

theorem toNat_of {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem geu_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    Branch.geu.taken (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp [Branch.taken, BitVec.ult, toNat_of ha, toNat_of hb, h]

theorem geu_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    Branch.geu.taken (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp [Branch.taken, BitVec.ult, toNat_of ha, toNat_of hb]; omega


/-- `li a0, code` and the jump to `99:` (or the fall-through for the last code). -/
theorem exit_at (P : Pub) {N : Nat} {R : Regs} {c : Nat} {imm : Addr}
    (l1 : localAt N = some (.base (.scalar ⟨.addi 10 0 (BitVec.ofNat 64 c), 2⟩)))
    (l2 : localAt (N + 2) = some (.base (.scalar ⟨.jump imm, 2⟩)))
    (ht : BitVec.ofNat 64 (N + 2) + imm = BitVec.ofNat 64 0x1860) (hN : N + 4 ≤ 0x2480) (even : N % 2 = 0)
    (h0 : R 0 = some 0) :
    RunB P N R 0x1860 (regsOf [(10, BitVec.ofNat 64 c)]) 2 := by
  refine RunB.of (((addiR l1 (Nat.le_trans (by omega) span_ge) even rfl (by decide) h0).trans
    (jumpR l2 (Nat.le_trans (by omega) span_ge) (by omega) ht)).weaken ?_) (by omega)
  apply regsOf_weaken
  simp

theorem Good.p0F {P : Pub} (hg : Good P) : P.p0 + 8 * P.cnt ≤ 2 ^ 64 := by
  have := hg.pS; have := hg.pF; unfold Pub.p0; omega

theorem Good.p0A {P : Pub} (hg : Good P) : P.p0 % 8 = 0 := by
  have := hg.pA; have := hg.pOA; unfold Pub.p0; omega

theorem step_addr {k p0 : Nat} (h : p0 + 8 * k + 8 ≤ 2 ^ 64) :
    ((BitVec.ofNat 64 k <<< (3 : BitVec 6).toNat) + BitVec.ofNat 64 p0 + 0#64).toNat = p0 + 8 * k := by
  have : (3 : BitVec 6).toNat = 3 := rfl
  rw [this]; bv_omega

theorem addr_imm (a : Nat) (imm : Addr) (h : a + imm.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 a + imm).toNat = a + imm.toNat := by
  bv_omega

/-- The step value of step `k`. -/
def stepAt (P : Pub) (k : Nat) : Nat := u64At P.V (P.p0 + 8 * k)

theorem Good.t0 {P : Pub} (hg : Good P) {i : Nat} (hi : i < P.D.nodesCount) :
    P.t0 + 72 * i + 72 ≤ P.d + P.D.size := by
  have := hg.nf; have := hg.fs; unfold Pub.t0; nlinarith

theorem Good.t0A {P : Pub} (hg : Good P) (i : Nat) : (P.t0 + 72 * i) % 8 = 0 := by
  have := hg.dA; have := hg.noA; unfold Pub.t0; omega

/-- A field of `TypeNode` number `i`, read at offset `off`. -/
theorem node_load {P : Pub} (hg : Good P) {i : Nat} (hi : i < P.D.nodesCount) (imm : Addr)
    (f : TypeNode → Nat) (hoff : imm.toNat ≤ 64) (h8 : imm.toNat % 8 = 0)
    (hf : u64At P.V (P.t0 + 72 * i + imm.toNat) = f (nodeRec P.D i)) :
    RdOk P (naddr P i + imm) ∧ ∀ m0 M, Ctx P m0 M → (naddr P i + imm).toNat % 8 = 0 ∧
      m0.canRead (naddr P i + imm) 8 = true ∧ M.read64 (naddr P i + imm) = BitVec.ofNat 64 (f (nodeRec P.D i)) := by
  have h1 := hg.t0 hi
  have h2 := hg.dF
  have h3 := hg.t0A i
  rw [← hf]
  exact ctx_load (Or.inl ⟨by unfold Pub.t0 at *; omega, by omega⟩) (addr_imm _ _ (by omega)) (by omega)

theorem fld_kind (P : Pub) (i : Nat) : u64At P.V (P.t0 + 72 * i + (0x0 : Addr).toNat) = (nodeRec P.D i).kind := by
  simp only [nodeRec, nodeAt, Descriptor.nodeAddr, Pub.t0, Pub.D, descriptorAt, nodeStride]
  congr 1
theorem fld_length (P : Pub) (i : Nat) : u64At P.V (P.t0 + 72 * i + (0x8 : Addr).toNat) = (nodeRec P.D i).length := by
  simp only [nodeRec, nodeAt, Descriptor.nodeAddr, Pub.t0, Pub.D, descriptorAt, nodeStride]
  congr 1
theorem fld_element (P : Pub) (i : Nat) : u64At P.V (P.t0 + 72 * i + (0x10 : Addr).toNat) = (nodeRec P.D i).element := by
  simp only [nodeRec, nodeAt, Descriptor.nodeAddr, Pub.t0, Pub.D, descriptorAt, nodeStride]
  congr 1
theorem fld_ssz (P : Pub) (i : Nat) : u64At P.V (P.t0 + 72 * i + (0x18 : Addr).toNat) = (nodeRec P.D i).sszSize := by
  simp only [nodeRec, nodeAt, Descriptor.nodeAddr, Pub.t0, Pub.D, descriptorAt, nodeStride]
  congr 1
theorem fld_chunks (P : Pub) (i : Nat) : u64At P.V (P.t0 + 72 * i + (0x38 : Addr).toNat) = (nodeRec P.D i).chunks := by
  simp only [nodeRec, nodeAt, Descriptor.nodeAddr, Pub.t0, Pub.D, descriptorAt, nodeStride]
  congr 1

theorem u64_lt (m : Crypto.Baseline.Memory) (a : Nat) : u64At m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 a

/-- From the loop head before step `k < count`: the step is in a4 at `bnez a3`. -/
theorem head_seg {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hk : k < P.cnt) :
    RunB P 0x1714 (headR P k st) 0x1720
      (vw P k [(14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node), (10, BitVec.ofNat 64 st.index),
        (13, b2 st.packed), (18, b2 st.over)]) 4 := by
  have F := hg.p0F
  have kF : k < 2 ^ 64 := by omega
  have cF : P.cnt < 2 ^ 64 := by omega
  refine RunB.of (Run.weaken ((((brF at_44 (by img) (by decide) rfl rfl (geu_false kF cF hk)).trans
    (slliR at_48 (by img) (by decide) rfl (by decide) rfl)).trans
    (addR at_4c (by img) (by decide) rfl (by decide) rfl rfl)).trans
    (load at_4e (by img) (by decide) rfl (by decide) rfl
      (ctx_load (Or.inr (Or.inr ⟨by omega, by omega⟩)) (step_addr (by omega)) (by have := hg.p0A; omega)))) ?_)
    (by omega)
  unfold vw headR; wk

/-- `bnez a3` taken: the path is inside a byte or bit leaf. -/
theorem packed_exit {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hk : k < P.cnt) (hp : st.packed = true) :
    RunB P 0x1714 (headR P k st) 0x1860 (regsOf [(10, BitVec.ofNat 64 18)]) 7 := by
  refine ((head_seg hg k st hk).trans (RunB.of (brT at_50 (by img) (by decide) rfl rfl
    (by rw [hp]; rfl) (by decide)) (le_refl _))).trans
    (exit_at P (N := 0x184a) at_17a at_17c (by decide) (by decide) (by decide) rfl)

/-- The kind of the current node. -/
def kindOf (P : Pub) (st : GState) : Nat := (nodeRec P.D st.node).kind

/-- The view after the kind check: step in a4, kind in a5, a3 zero. -/
def viewK (P : Pub) (k : Nat) (st : GState) : Regs :=
  vw P k [(15, BitVec.ofNat 64 (kindOf P st)), (14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node),
    (10, BitVec.ofNat 64 st.index), (13, 0), (18, b2 st.over)]

theorem pre_kind {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hk : k < P.cnt) (hp : st.packed = false)
    (hi : st.node < P.D.nodesCount) :
    RunB P 0x1714 (headR P k st) 0x172a
      (vw P k [(9, BitVec.ofNat 64 2), (15, BitVec.ofNat 64 (kindOf P st)), (14, BitVec.ofNat 64 (stepAt P k)),
        (7, naddr P st.node), (10, BitVec.ofNat 64 st.index), (13, 0), (18, b2 st.over)]) 7 := by
  refine (head_seg hg k st hk).trans (RunB.of (c := 3) (Run.weaken (((brF at_50 (by img) (by decide) rfl rfl
    (by rw [hp]; rfl)).trans
    (load at_54 (by img) (by decide) rfl (by decide) rfl
      (node_load hg hi _ (fun n => n.kind) (by decide) (by decide) (fld_kind P st.node)))).trans
    (addiR at_58 (by img) (by decide) rfl (by decide) rfl)) ?_) (by omega))
  unfold vw; rw [hp]; wk

/-- A basic type has no parts. -/
theorem basic_exit {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hk : k < P.cnt) (hp : st.packed = false)
    (hi : st.node < P.D.nodesCount) (hb : kindOf P st ≤ 2) :
    RunB P 0x1714 (headR P k st) 0x1860 (regsOf [(10, BitVec.ofNat 64 18)]) 10 :=
  ((pre_kind hg k st hk hp hi).trans (RunB.of (brT at_5a (by img) (by decide) rfl rfl
    (geu_true (by decide) (u64_lt _ _) hb) (by decide)) (le_refl _))).trans
    (exit_at P (N := 0x184a) at_17a at_17c (by decide) (by decide) (by decide) rfl)

theorem kind_seg {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hk : k < P.cnt) (hp : st.packed = false)
    (hi : st.node < P.D.nodesCount) (hb : ¬kindOf P st ≤ 2) :
    RunB P 0x1714 (headR P k st) 0x172e (viewK P k st) 8 :=
  (pre_kind hg k st hk hp hi).trans (RunB.of (Run.weaken (brF at_5a (by img) (by decide) rfl rfl
    (geu_false (a := 2) (b := kindOf P st) (by decide) (u64_lt _ _) (by omega))) (by unfold viewK vw; wk)) (le_refl _))

end Ssz.RISCV64.GG
