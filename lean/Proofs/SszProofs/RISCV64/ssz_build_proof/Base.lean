import SszProofs.RISCV64.ssz_build_proof.Listed
import SszProofs.RISCV64.ssz_hash_tree_root.Main
import SszProofs.RISCV64.ssz_serialize_size.Ops2
import SszProofs.Reference.BuildProofWalk
import SszReference.Contract.ssz_build_proof

/-! `ssz_build_proof` on RISC-V: the machine's arguments and stack bound, the footprint
check, the descriptor words the code reads, the entry facts in natural-number form, and
the contract result through `buildProofWalk`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

def args (a : Args) : List Nat := [a.type, a.value, a.gindex, a.scratch, a.branch]

/-- The RISC-V stack bound of the contract. -/
def bound : Nat := 4944

theorem bound_eq : bound = buildProofStack .riscv64 := rfl

abbrev Adm (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_build_proof (args a) b (readable m a) (writable m a) e m

abbrev Q (b : Nat) (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok b e (readable m a) (writable m a)

/-- Every register but ra, gp, tp, s0 and s11: the code writes no other outside its calls. -/
def Tr (x : Reg) : Bool := !([1, 3, 4, 8, 27].contains x.toNat)

theorem span_ge : 0x24c0 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "imgB" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_build_proof.span_ge; omega))

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

/-! ## Register instructions for this `Tr` -/

section
variable {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

theorem addRv {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : vx + vy = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  rw [← he]; exact addR listed hN even hd hd0 hx hy

theorem addiRv {dst src : Reg} {imm v val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst src imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hv : R src = some v) (he : v + imm = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  rw [← he]; exact addiR listed hN even hd hd0 hv

theorem subR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.base (.sub dst x y))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some (vx - vy))) [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (s.reg x - s.reg y) = _; rw [hs x vx hx, hs y vy hy]

theorem aluR {o : Alu} {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.alu o dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some (o.eval vx vy))) [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (o.eval (s.reg x) (s.reg y)) = _; rw [hs x vx hx, hs y vy hy]

theorem andiR {dst x : Reg} {imm vx : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.andi dst x imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some (vx &&& imm))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x &&& imm) = _; rw [hs x vx hx]

theorem orR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.or dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some (vx ||| vy))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x ||| s.reg y) = _; rw [hs x vx hx, hs y vy hy]

end

/-! ## Descriptor words -/

/-- `nodes_offset`. -/
def nOff (m : Bytes) (a : Args) : Nat := u64At m (a.type + 8)
/-- `fields_offset`. -/
def fOff (m : Bytes) (a : Args) : Nat := u64At m (a.type + 24)
/-- `root`. -/
def rootI (m : Bytes) (a : Args) : Nat := u64At m (a.type + 40)
/-- The scratch size. -/
def scr (m : Bytes) (a : Args) : Nat := u64At m a.scratch
/-- The root node address. -/
def nd (m : Bytes) (a : Args) : Nat := a.type + nOff m a + 72 * rootI m a
/-- The root node's `scratch`. -/
def nScr (m : Bytes) (a : Args) : Nat := u64At m (nd m a + 64)
/-- The index. -/
abbrev idx (m : Bytes) (a : Args) : Nat := index m a

/-- Descriptor facts the code needs: the root node lies inside the descriptor. -/
theorem desc_facts {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) :
    a.type % 8 = 0 ∧ a.type + u64At m a.type ≤ 2 ^ 64 ∧ 48 ≤ nOff m a ∧ nOff m a % 8 = 0 ∧
      rootI m a < u64At m (a.type + 16) ∧ nOff m a + 72 * u64At m (a.type + 16) ≤ u64At m a.type ∧
      48 ≤ u64At m a.type := by
  obtain ⟨h8, hfit, hno, hna, hnf, -, hff, hr, -⟩ := hv
  unfold nOff rootI
  simp only [descriptorAt, descFixed, nodeStride, fieldStride, Fits] at *
  refine ⟨h8, hfit, hno, hna, hr, by omega, by omega⟩

/-- The code's scratch check is the contract's. -/
theorem need_eq {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) : scratchNeed m a.type = nScr m a := by
  have hr := hv.2.2.2.2.2.2.2.1
  unfold scratchNeed rootNode; simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl

/-! ## Entry facts -/

structure Facts (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop where
  sp : 0x80000000 + b ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  spA : (e.cpu.reg 2).toNat % 16 = 0
  r10 : e.cpu.reg 10 = ofN a.type
  r11 : e.cpu.reg 11 = ofN a.value
  r12 : e.cpu.reg 12 = ofN a.gindex
  r13 : e.cpu.reg 13 = ofN a.scratch
  r14 : e.cpu.reg 14 = ofN a.branch
  vF : a.value < 2 ^ 64
  gA : a.gindex % 8 = 0
  gF : a.gindex + 8 ≤ 2 ^ 64
  sA : a.scratch % 8 = 0
  sF : a.scratch + scr m a ≤ 2 ^ 64
  s8 : 8 ≤ scr m a
  sEnd : a.scratch + scr m a < 2 ^ 64
  bA : a.branch % 8 = 0
  b24 : 24 ≤ branchSize m a.branch
  bF : a.branch + branchSize m a.branch ≤ 2 ^ 64

theorem facts {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) : Facts b e m a := by
  obtain ⟨-, ⟨gA, gF⟩, ⟨sA, s8, sF⟩, ⟨bA, b24, bF⟩, -, -, -, -, -, sE, -⟩ := ent
  have r := adm.argRegs
  unfold Fits at *
  unfold scratchSize at s8 sF sE
  exact ⟨adm.stackRAM, adm.spAligned, r 0 (by simp [args]), r 1 (by simp [args]),
    r 2 (by simp [args]), r 3 (by simp [args]), r 4 (by simp [args]), adm.argFit _ (by simp [args]),
    gA, gF, sA, sF, s8, sE, bA, b24, bF⟩

/-- The descriptor ends below 2^64 (the entry's last conjunct). -/
theorem type_end {m : Bytes} {a : Args} (ent : entry m a) : a.type + u64At m a.type < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := ent
  simpa [descriptorAt] using h

/-! ## Reads -/

/-- A u64 that the code may read: aligned, below 2^64, every byte readable. -/
structure ReadOk (m : Bytes) (a : Args) (x : Nat) : Prop where
  al : x % 8 = 0
  fit : x + 8 ≤ 2 ^ 64
  rd : ∀ i < 8, readable m a (ofN (x + i))

theorem rd_desc {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) {k : Nat} (hk : k ≤ 40) (hk8 : k % 8 = 0) :
    ReadOk m a (a.type + k) := by
  obtain ⟨tA, tF, no, -, -, -, s48⟩ := desc_facts hv
  refine ⟨by omega, by omega, fun i hi => Or.inl ?_⟩
  unfold descriptorBytes Within
  rw [toNat_of (by omega)]
  simp only [descriptorAt]
  omega

theorem rd_node {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) {k : Nat} (hk : k ≤ 64) (hk8 : k % 8 = 0) :
    ReadOk m a (nd m a + k) := by
  obtain ⟨tA, tF, no, noA, hr, hnc, s48⟩ := desc_facts hv
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  unfold nd
  refine ⟨by omega, by omega, fun i hi => Or.inl ?_⟩
  unfold descriptorBytes Within
  rw [toNat_of (by omega)]
  simp only [descriptorAt]
  omega

theorem rd_gindex {m : Bytes} {a : Args} (ent : entry m a) : ReadOk m a a.gindex := by
  obtain ⟨-, ⟨gA, gF⟩, -⟩ := ent
  unfold Fits at gF
  refine ⟨gA, gF, fun i hi => Or.inr (Or.inr (Or.inl ?_))⟩
  unfold Within; rw [toNat_of (by omega)]; omega

theorem rd_scr {m : Bytes} {a : Args} (ent : entry m a) : ReadOk m a a.scratch := by
  obtain ⟨-, -, ⟨sA, s8, sF⟩, -⟩ := ent
  unfold Fits scratchSize at sF
  unfold scratchSize at s8
  refine ⟨sA, by omega, fun i hi => Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
  unfold Within; rw [toNat_of (by omega)]; omega

theorem rd_branch {m : Bytes} {a : Args} (ent : entry m a) : ReadOk m a a.branch := by
  obtain ⟨-, -, -, ⟨bA, b24, bF⟩, -⟩ := ent
  unfold Fits at bF
  refine ⟨bA, by omega, fun i hi => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  unfold Within; rw [toNat_of (by omega)]; omega

/-- No store of `W` touches the 8 bytes at `x` when every stored byte meets `P` and no byte at
`x` does. -/
theorem away_of {W : List (Addr × Addr)} {x : Addr} (P : Address → Prop)
    (hW : ∀ w ∈ W, ∀ i < 8, P (w.1 + ofN i)) (hx : ∀ i < 8, ¬P (x + ofN i)) : Away W x := by
  intro w hw i hi
  by_contra hc
  obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
  have := hW w hw j hj
  rw [← he] at this
  exact hx i hi this

/-- Stack stores are away from a readable word. -/
theorem away_stack {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) {x : Nat} (h : ReadOk m a x)
    {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) : Away W (ofN x) := by
  apply away_of _ hW
  intro i hi hc
  rw [← BitVec.ofNat_add] at hc
  exact (adm.stackApart _ hc).2.1 (h.rd i hi)

/-- The side conditions of a load of a readable u64 after stores away from it. -/
theorem ldOk {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) {x : Nat}
    (h : ReadOk m a x) {W : List (Addr × Addr)} (hW : Away W (ofN x)) {ad : Addr} (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canRead ad 8 = true ∧
      (writes e.cpu.mem W).read64 ad = ofN (u64At m x) ∧ Q b e m a (.read ad .double) := by
  subst hd
  have fit := h.fit
  refine ⟨by rw [toNat_of (by omega)]; exact h.al, ?_, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    rw [← BitVec.ofNat_add]
    exact adm.readPerm _ (h.rd i hi)
  · rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ hW]
    exact read64_u64 adm.memory x
  · apply Footprint.ok_read
    intro i hi _ _
    left
    have hi' : i < 8 := hi
    rw [← BitVec.ofNat_add]
    exact h.rd i hi'

/-! ## The frame -/

/-- The frame's new `sp`. -/
abbrev sp1 (e : Env) : Addr := e.cpu.reg 2 + -(ofN 192)

theorem sp1_toNat {e : Env} (big : 192 ≤ (e.cpu.reg 2).toNat) : (sp1 e).toNat = (e.cpu.reg 2).toNat - 192 := by
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

/-! ## The contract result through the walk -/

open Ssz.Reference in
/-- The walk the contract result goes through (`BuildProof.result_iff_walk`). -/
def walk (m : Bytes) (a : Args) : Except Nat (List ByteArray) :=
  buildProofWalk (descriptorAt m a.type) m
    (valueLevelWalk (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlotRef m a.type a.value))
    (index m a) (decide (scratchNeed m a.type ≤ scratchSize m a.scratch)) (branchSize m a.branch)

/-- A refusal of the walk is the contract result of that status, whatever the memory. -/
theorem result_err {m : Bytes} {a : Args} (ent : entry m a) {c : Nat} (h : walk m a = .error c) (m' : Bytes) :
    result m a c m' := by
  have := (Ssz.Proofs.Reference.BuildProofWalk.BuildProof.result_iff_walk m a c m' ent).mpr
  apply this
  unfold walk at h
  rw [h]

theorem walk_zero {m : Bytes} {a : Args} (h : index m a = 0) : walk m a = .error Status.NOT_A_GINDEX := by
  unfold walk Ssz.Reference.buildProofWalk; rw [if_pos h]

theorem walk_one {m : Bytes} {a : Args} (h : index m a = 1) : walk m a = .error Status.ROOT_HAS_NO_BRANCH := by
  unfold walk Ssz.Reference.buildProofWalk; rw [if_neg (by omega), if_pos h]

theorem walk_small {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (h : scr m a < nScr m a) : walk m a = .error Status.BUFFER_TOO_SMALL := by
  unfold walk Ssz.Reference.buildProofWalk
  rw [if_neg h0, if_neg h1, need_eq hv]
  have : decide (nScr m a ≤ scratchSize m a.scratch) = false := by
    unfold scr at h; unfold scratchSize; simp only [decide_eq_false_iff_not]; omega
  rw [this]; rfl

end Ssz.RISCV64.ssz_build_proof
