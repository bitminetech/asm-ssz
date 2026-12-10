import SszProofs.RISCV64.MerkleRecCall
import SszProofs.RISCV64.MerkleRecRun
import SszProofs.RISCV64.MerkleRecBase
import SszProofs.RISCV64.ssz_progressive_root.Listed
import SszProofs.RISCV64.ssz_hash_pair.Main
import SszProofs.Reference.CallSiteProgressiveCalls
import SszProofs.Reference.CallSiteProgressiveBounds
import SszProofs.Reference.SubtreeContract

/-! `ssz_progressive_root` on RISC-V (image offset 0x680): names, entry facts in natural-number
form, the register instructions the loops use (`sub`, `sll`) as `VL.Run` steps, and branch tests.

Registers: s1 (x9) ctx, s2 (x18) level, s3 (x19) lo, s4 (x20) depth, s5 (x21) work,
s6 (x22) out, s7 (x23) the depth of the first level (`dp`). Frame: ENTER 48 (144 bytes); locals at
`sp1 = sp − 144`: the range at 0 (16 bytes), the subtree root at 16 (32 bytes). -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)

local notation "ofN" => BitVec.ofNat 64

/-- The arguments of `ssz_progressive_root` in registers a0 to a4. -/
def args (a : Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]

/-- The general machine of `ssz_progressive_root` at stack bound `b`. -/
def machine (b : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_progressive_root args b readable writable

abbrev Adm (b : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_progressive_root (args a) b (readable m a) (writable m a) e m

abbrev Q (b : Nat) (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok b e (readable m a) (writable m a)

/-- x0 and the registers the code writes outside its calls. -/
def Tr (x : Reg) : Bool :=
  [0, 2, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 28].contains x.toNat

theorem span_ge : 0x2400 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

macro "imgP" : tactic => `(tactic| (have := Ssz.RISCV64.ssz_progressive_root.span_ge; omega))

/-! ## Names -/

abbrev dp (m : Bytes) (a : Args) : Nat := depth m a
abbrev cnt (m : Bytes) (a : Args) : Nat := (L m a).count
abbrev sz (m : Bytes) (a : Args) : Nat := workSize m a.work

/-- The frame's `sp`. -/
abbrev sp1 (e : Env) : Addr := e.cpu.reg 2 + -(ofN 144)

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 x

theorem work_ge {m : Bytes} {a : Args} (ent : entry m a) : 72 ≤ workSize m a.work := by
  obtain ⟨hv, hL, -, -, -, -, -, -, ⟨-, hneed, -⟩, -⟩ := ent
  have h := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.desc a.node hv.1 hL.1.1
  have hneed' : Ssz.Contract.L0.workNeed (descriptorAt m a.desc) a.node ≤ workSize m a.work := hneed
  unfold Ssz.Reference.subtreeOwnBytes at h
  omega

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
  szGe : 72 ≤ sz m a
  wend : a.work + sz m a < 2 ^ 64
  oA : a.out % 8 = 0
  oF : a.out + 32 ≤ 2 ^ 64
  d64 : dp m a ≤ 64
  d2 : dp m a % 2 = 0
  cntLt : cnt m a < 2 ^ 64
  loLt : lo m a < 2 ^ 64
  dpLt : dp m a < 2 ^ 64
  cF : a.ctx + 64 ≤ 2 ^ 64

theorem facts {b : Nat} {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm b e m a) : Facts b e m a := by
  have wg := work_ge ent
  have hx := ent.1
  obtain ⟨-, -, lA, lF, rA, rF, -, ⟨k, hk, hd, -⟩, ⟨w8, -, -⟩, ⟨oA, oF⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, wend⟩ := ent
  have r := adm.argRegs
  have cF := hx.2.2.1
  unfold Fits levelSize at *
  have hd' : dp m a = 2 * k := hd
  exact ⟨adm.stackRAM, adm.spAligned, r 0 (by simp [args]), r 1 (by simp [args]),
    r 2 (by simp [args]), r 3 (by simp [args]), r 4 (by simp [args]), lA, lF, rA, rF, w8, wg, wend,
    oA, oF, by omega, by omega, u64_lt m _, u64_lt m _, u64_lt m _, cF⟩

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

end

/-! ## Branch tests -/

theorem tk_ltu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ltu (ofN x) (ofN y) = decide (x < y) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]

theorem tk_geu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .geu (ofN x) (ofN y) = decide (y ≤ x) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]
  by_cases h : y ≤ x <;> simp [h] <;> omega

theorem tk_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .eq (ofN x) (ofN y) = decide (x = y) := by
  simp only [Branch.taken, beq_iff_eq]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false]
    apply decide_eq_false
    intro e; apply h
    have := congrArg BitVec.toNat e
    rwa [toNat_of hx, toNat_of hy] at this

/-- `1 << j` as a register value. -/
theorem sll_one {j : Nat} (hj : j < 64) : Alu.eval .sll (ofN 1) (ofN j) = ofN (2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  have hj' : (BitVec.setWidth 6 (ofN j)).toNat = j := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 6)]
  show (ofN 1 <<< (BitVec.setWidth 6 (ofN j)).toNat).toNat = _
  rw [hj', BitVec.toNat_shiftLeft, toNat_of (by omega : 1 < 2 ^ 64), toNat_of (by
    have : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hj
    omega)]
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hj)

end Ssz.RISCV64.ssz_progressive_root
