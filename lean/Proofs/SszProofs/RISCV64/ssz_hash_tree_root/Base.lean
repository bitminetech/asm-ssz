import SszProofs.RISCV64.ssz_hash_tree_root.CallI
import SszProofs.RISCV64.ssz_hash_tree_root.Listed
import SszProofs.RISCV64.ssz_serialize_size.Ops2
import SszProofs.RISCV64.ssz_level_root.Pre
import SszProofs.Reference.CallSiteHashTreeRoot2
import SszReference.Contract.ssz_hash_tree_root

/-! `ssz_hash_tree_root` on RISC-V: the machine's arguments and stack bound, the footprint
check, the descriptor words the code reads, and the entry facts in natural-number form. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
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

def args (a : Args) : List Nat := [a.type, a.value, a.scratch, a.root]

/-- The RISC-V stack bound of the contract. -/
def bound : Nat := 5024

theorem bound_eq : bound = hashTreeRootStack .riscv64 := rfl

abbrev Adm (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_hash_tree_root (args a) b (readable m a) (writable m a) e m

abbrev Q (b : Nat) (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok b e (readable m a) (writable m a)

/-- x0 and the registers the code writes outside its calls. -/
def Tr (x : Reg) : Bool := [0, 2, 5, 6, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23].contains x.toNat

theorem span_ge : 0x2480 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "imgH" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_hash_tree_root.span_ge; omega))

macro "addrEqH" : tactic => `(tactic| (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.reduceToNat]; omega))

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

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
/-- The root node's `scratch` and `ssz_size`. -/
def nScr (m : Bytes) (a : Args) : Nat := u64At m (nd m a + 64)
def nSsz (m : Bytes) (a : Args) : Nat := u64At m (nd m a + 24)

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

/-- The root node's `ssz_size` as the reference reads it. -/
theorem nSsz_eq {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) :
    (((descriptorAt m a.type).node? (descriptorAt m a.type).root).getD default).sszSize = nSsz m a := by
  have hr := hv.2.2.2.2.2.2.2.1
  simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl

/-! ## Entry facts -/

structure Facts (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop where
  sp : 0x80000000 + b ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  spA : (e.cpu.reg 2).toNat % 16 = 0
  r10 : e.cpu.reg 10 = ofN a.type
  r11 : e.cpu.reg 11 = ofN a.value
  r12 : e.cpu.reg 12 = ofN a.scratch
  r13 : e.cpu.reg 13 = ofN a.root
  vF : a.value < 2 ^ 64
  sA : a.scratch % 8 = 0
  sF : a.scratch + scr m a ≤ 2 ^ 64
  s8 : 8 ≤ scr m a
  sEnd : a.scratch + scr m a < 2 ^ 64
  rA : a.root % 8 = 0
  rF : a.root + 32 ≤ 2 ^ 64

theorem facts {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) : Facts b e m a := by
  have sE : a.scratch + scratchSize m a.scratch < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h⟩ := ent
    first | exact h | exact h.1
  obtain ⟨-, ⟨sA, s8, sF⟩, ⟨rA, rF⟩, -⟩ := ent
  have r := adm.argRegs
  unfold Fits at *
  exact ⟨adm.stackRAM, adm.spAligned, r 0 (by simp [args]), r 1 (by simp [args]),
    r 2 (by simp [args]), r 3 (by simp [args]), adm.argFit _ (by simp [args]), sA, sF, s8, sE, rA, rF⟩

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

theorem rd_scr {m : Bytes} {a : Args} (ent : entry m a) : ReadOk m a a.scratch := by
  obtain ⟨-, ⟨sA, s8, sF⟩, -⟩ := ent
  unfold Fits scratchSize at sF
  unfold scratchSize at s8
  refine ⟨sA, by omega, fun i hi => Or.inr (Or.inr ?_)⟩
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

/-- A readable byte of the descriptor or the value is not writable. -/
theorem input_notW {m : Bytes} {a : Args} (ent : entry m a) {p : Address}
    (hp : descriptorBytes m a.type p ∨ valueBytes m a.type a.value p) : ¬writable m a p := by
  obtain ⟨-, -, -, -, ⟨rD, rV⟩, ⟨sD, sV⟩, -⟩ := ent
  intro hw
  rcases hp with hp | hp
  · unfold descriptorBytes Within at hp
    rcases hw with hw | hw
    · unfold Within at hw; unfold Apart at rD; omega
    · unfold scratchBytes Within at hw; unfold Apart at sD; omega
  · rcases hw with hw | hw
    · exact rV p hp hw
    · exact sV p hp hw

/-- A store of 8 stack bytes or 8 writable bytes is away from a word of the descriptor or the value. -/
theorem away_input {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a)
    {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i) ∨ writable m a (w.1 + ofN i))
    {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (hin : ∀ i < 8, descriptorBytes m a.type (ofN (x + i)) ∨ valueBytes m a.type a.value (ofN (x + i))) :
    Away W (ofN x) := by
  apply away_of (fun p => Machine.stack b e p ∨ writable m a p) hW
  intro i hi hc
  rw [← BitVec.ofNat_add] at hc
  have h := hin i hi
  rcases hc with hc | hc
  · exact (adm.stackApart _ hc).2.1 (by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
  · exact input_notW ent h hc

/-! ## Stack bytes of the frame -/

/-- The frame's new `sp`. -/
abbrev sp1 (e : Env) : Addr := e.cpu.reg 2 + -(ofN 128)

theorem sp1_toNat {e : Env} (big : 128 ≤ (e.cpu.reg 2).toNat) : (sp1 e).toNat = (e.cpu.reg 2).toNat - 128 := by
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

theorem sp1_eq {e : Env} : sp1 e = e.cpu.reg 2 - ofN 128 := by unfold sp1; bv_omega

/-- The stores of ENTER are stack stores. -/
theorem enter_stack {b : Nat} {e : Env} (hb : 128 ≤ b) (big : b ≤ (e.cpu.reg 2).toNat) :
    ∀ w ∈ enterWrites e.cpu, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  intro w hw i hi
  simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  apply ssz_level_root.stack_below (96 - 8 * k - i) (by omega) (by omega) big
  unfold slot; generalize e.cpu.reg 2 = S at big; bv_omega

theorem loc_toNat (S : Addr) (k : Nat) (big : 128 ≤ S.toNat) (hk : k ≤ 128) :
    (S + -(ofN 128) + ofN k).toNat = S.toNat - 128 + k := by bv_omega

theorem loc_eq (S : Addr) (k : Nat) (hk : k ≤ 128) : S + -(ofN 128) + ofN k = S - ofN (128 - k) := by bv_omega

theorem loc_eq2 (S : Addr) (k i : Nat) (hk : k + i ≤ 128) :
    S + -(ofN 128) + ofN k + ofN i = S - ofN (128 - k - i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, loc_eq S (k + i) hk, Nat.sub_sub]

/-- A word at `sp1 + k` (k < 32) is a stack word: aligned, writable, passing the footprint check. -/
theorem st_loc {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) (hb : 128 ≤ b) {k : Nat}
    (hk : k + 8 ≤ 32) (hkA : k % 8 = 0) {ad : Addr} (had : ad = sp1 e + ofN k) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canWrite ad 8 = true ∧ Q b e m a (.write ad .double) := by
  subst had
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have h1 := loc_toNat (e.cpu.reg 2) k (by omega) (by omega)
  refine ⟨by unfold sp1; rw [h1]; omega, ?_, ?_⟩
  · apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    exact (adm.stackPerm _ (ssz_level_root.stack_below (128 - k - i) (by omega) (by omega) big
      (loc_eq2 _ k i (by omega)))).2
  · exact ssz_level_root.ok_write_stack (128 - k) (by omega) (by omega) big (loc_eq _ k (by omega))

/-- The bytes `[sp1 + j, sp1 + j + n)` with `j + n ≤ 128` are frame bytes. -/
theorem frame_bytes {b : Nat} {e : Env} (big : 128 ≤ (e.cpu.reg 2).toNat) {j n : Nat} (hj : j + n ≤ 128)
    {p : Address} (hp : Within ((sp1 e).toNat + j) n p) : Frame e 128 p := by
  have h1 := sp1_toNat (e := e) big
  unfold Within at hp
  unfold Frame
  rw [h1] at hp
  generalize e.cpu.reg 2 = S at big hp h1
  constructor <;> bv_omega

end Ssz.RISCV64.ssz_hash_tree_root
