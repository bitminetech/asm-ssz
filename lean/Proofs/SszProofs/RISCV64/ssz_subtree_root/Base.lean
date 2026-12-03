import SszProofs.RISCV64.ssz_level_root.Main
import SszProofs.RISCV64.ssz_subtree_root.Listed
import SszProofs.Reference.CallSiteSubtree2
import SszProofs.Reference.MerkleWalkBounds

/-! `ssz_subtree_root` on RISC-V: names, entry facts in natural-number form, the register
instructions the loops use (`sub`, `sll`, `srl`, `andi`) as `VL.Run` steps, and branch tests.

Registers: s1 (x9) ctx, s2 (x18) level, s3 (x19) lo, s4 (x20) depth, s5 (x21) work,
s6 (x22) out, s7 (x23) m, s8 (x24) k or j, s9 (x25) frontier, s10 (x26) h.
Frame: ENTER 32 (128 bytes); locals at `sp1 = sp − 128`: index 0, pending 8, leaf work 16, j 24. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.Reference (subtreeOwnBytes subtreeSlotAt subtreeNodeAt subtreeLeafWorkAt subtreeLeafWorkSize subtreeLeaves)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)

local notation "ofN" => BitVec.ofNat 64

abbrev Adm (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_subtree_root (Sub.args a) b (readable m a) (writable m a) e m

abbrev Q (b : Nat) (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok b e (readable m a) (writable m a)

/-- x0 and the registers the code writes outside its calls. -/
def Tr (x : Reg) : Bool :=
  [0, 2, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28].contains x.toNat

theorem span_ge : 0x2400 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "imgS" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_subtree_root.span_ge; omega))

/-! ## Names -/

abbrev dp (m : Bytes) (a : Args) : Nat := depth m a
abbrev cnt (m : Bytes) (a : Args) : Nat := (L m a).count
abbrev mm (m : Bytes) (a : Args) : Nat := subtreeLeaves (cnt m a) (lo m a) (dp m a)
abbrev sz (m : Bytes) (a : Args) : Nat := workSize m a.work
abbrev hN (m : Bytes) (a : Args) : Nat := subtreeNodeAt a.work (dp m a)
abbrev lw (m : Bytes) (a : Args) : Nat := subtreeLeafWorkAt a.work (dp m a)
abbrev lws (m : Bytes) (a : Args) : Nat := subtreeLeafWorkSize (sz m a) a.work (dp m a)
abbrev fr (a : Args) (j : Nat) : Nat := subtreeSlotAt a.work j

/-- The frame's `sp`. -/
abbrev sp1 (e : Env) : Addr := e.cpu.reg 2 + -(ofN 128)

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 x

/-- Entry facts in natural-number form. -/
structure Facts (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop where
  sp : 0x80000000 + b ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  spA : (e.cpu.reg 2).toNat % 16 = 0
  r10 : e.cpu.reg 10 = ofN a.ctx
  r11 : e.cpu.reg 11 = ofN a.level
  r12 : e.cpu.reg 12 = ofN a.range
  r13 : e.cpu.reg 13 = ofN a.work
  r14 : e.cpu.reg 14 = ofN a.out
  lA : a.level % 8 = 0
  lF : a.level + 96 ≤ 2 ^ 64
  rA : a.range % 8 = 0
  rF : a.range + 16 ≤ 2 ^ 64
  w8 : a.work % 8 = 0
  own : 8 + 32 * (dp m a + 2) ≤ sz m a
  wend : a.work + sz m a < 2 ^ 64
  oA : a.out % 8 = 0
  oF : a.out + 32 ≤ 2 ^ 64
  d64 : dp m a ≤ 64
  cntLt : cnt m a < 2 ^ 64
  loLt : lo m a < 2 ^ 64
  dpLt : dp m a < 2 ^ 64
  cF : a.ctx + 64 ≤ 2 ^ 64

theorem depth_le64 {m : Bytes} {a : Args} (ent : entry m a) : dp m a ≤ 64 := by
  have hld := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.level_depth m a ent
  have hdep : dp m a ≤ (L m a).depth := ent.2.2.2.2.2.2.1
  rw [hld] at hdep
  have := Ssz.Proofs.Reference.MerkleWalkBounds.node_chunks_lt (D m a) a.node
  have := EthLib.Serialization.Ssz.depthFor_le_of_le_two_pow (depth := 64) (Nat.le_of_lt this)
  omega

theorem facts {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) : Facts b e m a := by
  have d64 := depth_le64 ent
  obtain ⟨w1, -⟩ := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work m a ent
  have hx := ent.1
  obtain ⟨-, -, lA, lF, rA, rF, -, -, ⟨w8, -, -⟩, ⟨oA, oF⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    wend⟩ := ent
  have r := adm.argRegs
  have cF := hx.2.2.1
  unfold Fits levelSize at *
  unfold subtreeOwnBytes at w1
  exact ⟨adm.stackRAM, adm.spAligned, r 0 (by simp [Sub.args]), r 1 (by simp [Sub.args]),
    r 2 (by simp [Sub.args]), r 3 (by simp [Sub.args]), r 4 (by simp [Sub.args]), lA, lF, rA, rF, w8, w1, wend,
    oA, oF, d64, u64_lt m _, u64_lt m _, u64_lt m _, cF⟩

/-! ## Register instructions -/

section
variable {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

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

end

/-! ## Branch tests -/

theorem tk_ltu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ltu (ofN x) (ofN y) = decide (x < y) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]

theorem tk_geu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .geu (ofN x) (ofN y) = decide (y ≤ x) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]
  by_cases h : y ≤ x <;> simp [h] <;> omega

theorem tk_eq0 {x : Nat} (hx : x < 2 ^ 64) : Branch.taken .eq (ofN x) 0 = decide (x = 0) := by
  simp only [Branch.taken, beq_iff_eq]
  by_cases h : x = 0
  · subst h; simp
  · simp only [h, decide_false]
    apply decide_eq_false
    intro e; apply h
    have := congrArg BitVec.toNat e
    rwa [toNat_of hx] at this

theorem tk_ne0 {x : Nat} (hx : x < 2 ^ 64) : Branch.taken .ne (ofN x) 0 = decide (x ≠ 0) := by
  have := tk_eq0 hx
  simp only [Branch.taken, bne, Bool.not_eq_true'] at this ⊢
  rw [this]; by_cases h : x = 0 <;> simp [h]

/-- `(x >>> j) &&& 1` is bit `j` of `x`. -/
theorem bit_and {x j : Nat} (hx : x < 2 ^ 64) (hj : j < 64) :
    Alu.eval .srl (ofN x) (ofN j) &&& 1#64 = ofN (x / 2 ^ j % 2) := by
  apply BitVec.eq_of_toNat_eq
  have hj' : (BitVec.setWidth 6 (ofN j)).toNat = j := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 6)]
  show (ofN x >>> (BitVec.setWidth 6 (ofN j)).toNat &&& 1#64).toNat = _
  rw [hj', BitVec.toNat_and, BitVec.toNat_ushiftRight, toNat_of hx]
  show x >>> j &&& (2 ^ 1 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  exact (toNat_of (by have := Nat.mod_lt (x / 2 ^ j) (show 0 < 2 by omega); omega)).symm

theorem bit_lt (x j : Nat) : x / 2 ^ j % 2 < 2 ^ 64 := by
  have := Nat.mod_lt (x / 2 ^ j) (show 0 < 2 by omega); omega

theorem testBit_iff (x j : Nat) : x.testBit j = true ↔ x / 2 ^ j % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    have := Nat.mod_two_eq_zero_or_one (x / 2 ^ j)
    rcases this with h' | h'
    · rw [Nat.one_and_eq_mod_two, h'] at h; simp at h
    · exact h'
  · intro h; rw [Nat.one_and_eq_mod_two, h]; rfl

end Ssz.RISCV64.ssz_subtree_root
