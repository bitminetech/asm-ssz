import SszProofs.RISCV64.ssz_verify_merkle_proof.Exit

/-! The check `beqz s3, 81f` and the bit-length loop `1:` that leaves the depth
`floor(log2 gindex)` in t1, then the check `beqz t1, 82f`. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (gindexAt)
open Ssz.RISCV64 (localAt shaBase routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc InTop)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN)

/-- One pass of the bit-length loop. -/
def depthIter (base : Addr) : List Access :=
  [.fetch (base + BitVec.ofNat 64 0x1af4) 4, .fetch (base + BitVec.ofNat 64 0x1af8) 4,
   .fetch (base + BitVec.ofNat 64 0x1afc) 2, .fetch (base + BitVec.ofNat 64 0x1afe) 2]

def depthAcc (base : Addr) : Nat → List Access
  | 0 => []
  | j + 1 => depthAcc base j ++ depthIter base

theorem shr_ne_zero {g j : Nat} (hg : g ≠ 0) (hj : j ≤ Nat.log2 g) : g >>> j ≠ 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := Nat.log2_self_le hg
  have h2 : 2 ^ j ≤ 2 ^ Nat.log2 g := Nat.pow_le_pow_right (by decide) hj
  have : 0 < 2 ^ j := Nat.two_pow_pos _
  intro h
  rw [Nat.div_eq_zero_iff_lt this] at h
  omega

theorem shr_log2 (g : Nat) : g >>> (Nat.log2 g + 1) = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr Nat.lt_log2_self

theorem shr_lt {g j : Nat} (hg : g < 2 ^ 64) : g >>> j < 2 ^ 64 := by
  rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hg

theorem srl_one {g j : Nat} (hg : g < 2 ^ 64) :
    BitVec.ofNat 64 (g >>> j) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (g >>> (j + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_of (shr_lt hg), toNat_ofNat_of (shr_lt hg)]
  rw [show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_add]

theorem addOne (x : Addr) (j : Nat) : x + BitVec.ofNat 64 j + 0x1 = x + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl

theorem beq_ofNat_zero {x : Nat} (h : x < 2 ^ 64) (h0 : x ≠ 0) : (BitVec.ofNat 64 x == 0) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro hx
  have := congrArg BitVec.toNat hx
  rw [toNat_ofNat_of h] at this
  exact h0 this

section
variable {base : Addr} {m0 : Memory}

/-- The bit-length loop from `1:` with t0 = gindex: it leaves at `2:` after
`log2 gindex + 1` passes, with that count added to t1. -/
theorem depthLoop (placed : Placed base m0) {c0 : CPU} (auth : Auth m0 c0.mem)
    (pc : c0.pc = base + BitVec.ofNat 64 0x1af4) {g : Nat} (r5 : c0.reg 5 = BitVec.ofNat 64 g)
    (hg : g < 2 ^ 64) (hg0 : g ≠ 0) :
    ∃ t, Seg base m0 c0 0 t 0 (depthAcc base (Nat.log2 g + 1) ++ [.fetch (base + BitVec.ofNat 64 0x1af4) 4])
        (4 * (Nat.log2 g + 1) + 1) [] ∧
      t.pc = base + BitVec.ofNat 64 0x1b00 ∧ t.reg 6 = c0.reg 6 + BitVec.ofNat 64 (Nat.log2 g + 1) ∧
      (∀ x, x ≠ 5 → x ≠ 6 → t.reg x = c0.reg x) ∧ t.mem = c0.mem := by
  have sp := span
  have loop : ∀ j, j ≤ Nat.log2 g + 1 → ∃ t, Seg base m0 c0 0 t 0 (depthAcc base j) (4 * j) [] ∧
      t.pc = base + BitVec.ofNat 64 0x1af4 ∧ t.reg 5 = BitVec.ofNat 64 (g >>> j) ∧
      t.reg 6 = c0.reg 6 + BitVec.ofNat 64 j ∧ (∀ x, x ≠ 5 → x ≠ 6 → t.reg x = c0.reg x) ∧ t.mem = c0.mem := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨c0, Seg.refl 0 auth, pc, by rw [r5]; rfl, by simp, fun _ _ _ => rfl,
        rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, g0, pt, t5, t6, tx, tm⟩ := ih (by omega)
      have ne := shr_ne_zero hg0 (show j ≤ Nat.log2 g by omega)
      obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_f (N := 0x1af4) 0 placed g0.auth pt (by omega) (by decide)
        Listed.at_24 (by simp only [Branch.taken]; rw [t5]; simp only [CPU.reg]; exact beq_ofNat_zero (shr_lt hg) ne)
      obtain ⟨t2, g2, p2, r2, m2⟩ := Ops2.srli (N := 0x1af8) (k := 4) 0 placed g1.auth p1 (by omega) (by decide)
        Listed.at_28
      obtain ⟨t3, g3, p3, r3, m3⟩ := Ssz.RISCV64.Ops.addi (N := 0x1afc) (k := 2) 0 placed g2.auth
        (pcN p2 (by decide)) (by omega) (by decide) Listed.at_2c
      obtain ⟨t4, g4, p4, r4, m4⟩ := Ops2.jump (N := 0x1afe) (k := 2) (M := 0x1af4) 0 placed g3.auth
        (pcN p3 (by decide)) (by omega) (by decide) Listed.at_2e (by decide)
      refine ⟨t4, (g0.trans (g1.trans g2 |>.trans g3 |>.trans g4)).cast ?_ (by omega) rfl, p4, ?_, ?_, ?_, ?_⟩
      · simp [depthAcc, depthIter]
      · rw [r4, regKeep r3 5 (by decide), regSet (by decide) r2, r1, t5, srl_one hg]
      · rw [r4, regSet (by decide) r3, regKeep r2 6 (by decide), r1, t6, addOne]
      · intro x h5 h6
        rw [r4, regKeep r3 x h6, regKeep r2 x h5, r1, tx x h5 h6]
      · rw [m4, m3, m2, m1, tm]
  obtain ⟨t, g0, pt, t5, t6, tx, tm⟩ := loop (Nat.log2 g + 1) le_rfl
  obtain ⟨t1, g1, p1, r1, m1⟩ := Ops2.br_t (N := 0x1af4) (M := 0x1b00) 0 placed g0.auth pt (by omega)
    (by decide) Listed.at_24 (by decide)
    (by simp only [Branch.taken]; rw [t5, shr_log2]; simp [CPU.reg])
  refine ⟨t1, (g0.trans g1).cast rfl (by omega) rfl, p1, by rw [r1, t6], fun x h5 h6 => by rw [r1, tx x h5 h6],
    by rw [m1, tm]⟩

end

end Ssz.RISCV64.ssz_verify_merkle_proof
