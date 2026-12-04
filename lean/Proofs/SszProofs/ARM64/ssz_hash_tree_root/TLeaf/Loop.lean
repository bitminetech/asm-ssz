import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Base

/-!
The byte copy loop of a packed leaf (5640 to 5656): while X13 ≠ 0, a byte from
[X10] to [X15], both post-incremented, X13 − 1. `copyB M S O k` is the memory after
`k` turns from `M`; `copyB_read` gives its bytes when the two ranges do not overlap.
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The memory after `k` turns of the copy loop. -/
def copyB (M : Arm64.Memory) (S O : BitVec 64) : Nat → Arm64.Memory
  | 0 => M
  | k + 1 => (copyB M S O k).write8 (O + BitVec.ofNat 64 k) ((copyB M S O k).read8 (S + BitVec.ofNat 64 k))

/-- The events of the loop. -/
def LoopEv (base Sp S O : BitVec 64) (N : Nat) (ev : Event) : Prop :=
  ev.target = none ∧ ev.low = Sp ∧ ∀ acc ∈ ev.accesses, ∃ i, i < N ∧
    (acc = ⟨false, S + BitVec.ofNat 64 i, 1⟩ ∨ acc = ⟨true, O + BitVec.ofNat 64 i, 1⟩)

theorem trunc_byte (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat_succ_sub (r : Nat) (h : r + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (r + 1) - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem copy_loop (M : Arm64.Memory) (S O : BitVec 64) (N : Nat) (hN : N < 2 ^ 63)
    (rd : ∀ i, i < N → s.mem.canRead (S + BitVec.ofNat 64 i) 1 = true)
    (wr : ∀ i, i < N → s.mem.canWrite (O + BitVec.ofNat 64 i) 1 = true)
    (inW : ∀ i, i < N → W (O + BitVec.ofNat 64 i)) :
    ∀ r k (t : State), k + r = N → Ctx base sha s F18 W t → t.pc = base + BitVec.ofNat 64 5640 →
      t.readReg64 (.gpr 10#5) = S + BitVec.ofNat 64 k → t.readReg64 (.gpr 15#5) = O + BitVec.ofNat 64 k →
      t.readReg64 (.gpr 13#5) = BitVec.ofNat 64 r → t.mem = copyB M S O k →
      ∃ fin evs, Seg base sha ret t fin evs ∧ Ctx base sha s F18 W fin ∧
        fin.pc = base + BitVec.ofNat 64 5720 ∧ fin.mem = copyB M S O N ∧ evs.length = 5 * r + 1 ∧
        ∀ ev ∈ evs, LoopEv base s.sp S O N ev := by
  intro r
  induction r with
  | zero =>
    intro k t hk c pc _ _ x13 mem
    obtain ⟨u, sg, cu, j⟩ := step_cbz_taken (ret := ret) (d := 5720) c pc (by decide) i5640 (by decide)
      (by rw [x13])
    refine ⟨u, _, sg, cu, j.pc, by rw [j.mem, mem, show k = N by omega], rfl, ?_⟩
    intro ev hev
    simp only [List.mem_singleton] at hev
    subst hev
    exact ⟨rfl, rfl, fun acc h => by simp [pev, plainEvent] at h⟩
  | succ r ih =>
    intro k t hk c pc x10 x15 x13 mem
    have nz : t.readReg64 (.gpr 13#5) ≠ 0#64 := by
      rw [x13]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c pc (by decide) i5640 nz
    have r1 : u1.readReg64 (.gpr 10#5) = S + BitVec.ofNat 64 k := by rw [j1.regs, x10]
    have rk : u1.mem.canRead (u1.readReg64 (.gpr 10#5)) 1 = true := by
      rw [r1]; exact (c1.keep _).1 (rd k (by omega))
    obtain ⟨u2, s2, c2, m2, o2⟩ := step_ldrb_post (ret := ret) c1 j1.pc (by decide) i5644 (by decide) (by decide)
      (by decide) (by decide) (by decide) rk
    have r15 : u2.readReg64 (.gpr 15#5) = O + BitVec.ofNat 64 k := by
      rw [o2.other _ (by decide) (by decide), j1.regs, x15]
    have wk : u2.mem.canWrite (u2.readReg64 (.gpr 15#5)) 1 = true := by
      rw [r15, (c2.keep _).2]; exact wr k (by omega)
    obtain ⟨u3, s3, c3, m3, pc3, v3, o3, _⟩ := step_strb_post (ret := ret) c2 o2.pc (by decide) i5648 (by decide)
      (by decide) wk (by rw [r15]; exact inW k (by omega))
    have x13' : u3.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (r + 1) := by
      rw [o3 _ (by decide), o2.other _ (by decide) (by decide), j1.regs, x13]
    obtain ⟨u4, s4, c4, r4⟩ := step_subi (ret := ret) c3 pc3 (by decide) i5652 (by decide) (by decide)
    obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := ret) (d := 5640) c4 r4.pc (by decide) i5656 (by decide)
    have e1 : S + BitVec.ofNat 64 k + 1#64 = S + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have e2 : O + BitVec.ofNat 64 k + 1#64 = O + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    obtain ⟨fin, evs, sg, cf, fpc, fmem, flen, fev⟩ := ih (k + 1) u5 (by omega) c5 j5.pc
      (by rw [j5.regs, r4.other _ (by decide), o3 _ (by decide), o2.val2, r1, e1])
      (by rw [j5.regs, r4.other _ (by decide), v3, r15, e2])
      (by rw [j5.regs, r4.val, x13', ofNat_succ_sub r (by omega)])
      (by
        rw [j5.mem, r4.mem, m3, r15, o2.val1, r1, trunc_byte, m2, j1.mem, mem]
        rfl)
    refine ⟨fin, _, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans sg)))), cf, fpc, fmem, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, flen]; omega
    · intro ev hev
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hev
      · exact ⟨rfl, rfl, fun acc h => by simp [pev, plainEvent] at h⟩
      · refine ⟨rfl, rfl, fun acc h => ?_⟩
        simp only [bev, List.mem_singleton] at h
        exact ⟨k, by omega, Or.inl (by rw [h, j1.regs, x10])⟩
      · refine ⟨rfl, rfl, fun acc h => ?_⟩
        simp only [bev, List.mem_singleton] at h
        exact ⟨k, by omega, Or.inr (by rw [h, r15])⟩
      · exact ⟨rfl, rfl, fun acc h => by simp [pev, plainEvent] at h⟩
      · exact ⟨rfl, rfl, fun acc h => by simp [pev, plainEvent] at h⟩
      · exact fev ev hev

/-- The bytes after the copy, for a target range below 2^64 that no source byte meets. -/
theorem copyB_read (M : Arm64.Memory) (Sn On : Nat) :
    ∀ k, (∀ i, i < k → Sn + i < 2 ^ 64) → On + k ≤ 2 ^ 64 → (∀ i, i < k → ¬(On ≤ Sn + i ∧ Sn + i < On + k)) →
      ∀ q : BitVec 64, (copyB M (BitVec.ofNat 64 Sn) (BitVec.ofNat 64 On) k).read8 q =
        if On ≤ q.toNat ∧ q.toNat < On + k then M.read8 (BitVec.ofNat 64 (Sn + (q.toNat - On))) else M.read8 q := by
  intro k
  induction k with
  | zero => intro _ _ _ q; simp only [copyB]; rw [if_neg (by omega)]
  | succ k ih =>
    intro hS hO ap q
    have ih' := ih (fun i hi => hS i (by omega)) (by omega) (fun i hi h => ap i (by omega) ⟨h.1, by omega⟩)
    simp only [copyB]
    rw [read8_write8]
    have eO : BitVec.ofNat 64 On + BitVec.ofNat 64 k = BitVec.ofNat 64 (On + k) := by rw [BitVec.ofNat_add]
    have eS : BitVec.ofNat 64 Sn + BitVec.ofNat 64 k = BitVec.ofNat 64 (Sn + k) := by rw [BitVec.ofNat_add]
    rw [eO, eS]
    have sk := hS k (by omega)
    have apk := ap k (by omega)
    by_cases hq : q = BitVec.ofNat 64 (On + k)
    · rw [if_pos hq]
      have qn : q.toNat = On + k := by rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos (by omega), ih', if_neg (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sk]; omega)]
      congr 2; omega
    · rw [if_neg hq, ih']
      have qn : q.toNat ≠ On + k := by
        intro h; apply hq; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases c1 : On ≤ q.toNat ∧ q.toNat < On + k
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1, if_neg (by omega)]

end Ssz.ARM64.ssz_level_leaf.T
