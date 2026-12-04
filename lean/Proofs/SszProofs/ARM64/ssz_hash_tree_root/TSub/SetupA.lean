import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Zero2

/-!
`ssz_subtree_root` when `lo < count`: the `b.lo` (1276) taken, and the leaf count
`m` := `count − lo`, capped at 2^depth when `depth < 64` (1308 to 1332), up to 1336.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem one_shl {n : Nat} (hn : n < 64) : ((1#16 : BitVec 16).zeroExtend 64) <<< n = BitVec.ofNat 64 (2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : ((1#16 : BitVec 16).zeroExtend 64).toNat = 1 := by decide
  rw [h1, Nat.one_mul]

theorem sub_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem c_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).c = decide (y ≤ x) := by
  rw [show subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) =
    (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).2 from rfl,
    Ssz.ARM64.ssz_get_generalized_index.awc_sub_c, toNat_ofNat_lt hx, toNat_ofNat_lt hy]

/-- The registers at 1336. -/
structure AOut (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (u t : State) : Prop where
  pc : t.pc = e.base + BitVec.ofNat 64 1336
  mem : t.mem = u.mem
  x25 : t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (mm m a)
  regs : ∀ j : BitVec 5, j ≠ 25#5 → j ≠ 10#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem setup_a (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {u : State}
    {W : BitVec 64 → Prop} (c : Ctx e.base e.sha (s0 e.state) F18 W u) (ho : HeadOut e.base e.state u) :
    ∃ t evs, Seg e.base e.sha (e.state.readReg64 (x 30)) u t evs ∧ Ctx e.base e.sha (s0 e.state) F18 W t ∧
      AOut e m a u t ∧ evs.length ≤ 8 ∧ (∀ ev ∈ evs, ∃ o, ev = pev e.base o (S0 e.state)) := by
  have hd := dp_le he
  have hlo := lo_lt m a
  have hc := cnt_lt m a
  have holds : ConditionHolds .CC u.pstate = true := by
    rw [ho.pstate, lo_val he A, cnt_val he A, cc_ofNat hlo hc]; simpa using hz
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1308) c ho.pc (by decide)
    i1276 (by decide) holds
  obtain ⟨u2, s2, c2, r2⟩ := step_subr (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1308 (by decide)
    (by decide)
  have x25 : u2.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (cnt m a - lo m a) := by
    rw [r2.val, j1.regs, j1.regs, ho.x9, ho.x21, lo_val he A, cnt_val he A, sub_ofNat hc (by omega)]
  have x22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a) := by
    rw [r2.other _ (by decide), j1.regs, ho.x22, dp_val he A]
  obtain ⟨u3, s3, c3, r3⟩ := step_cmpi (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1312
  rw [x22] at r3
  have e64 : ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 := by decide
  rw [e64] at r3
  by_cases h64 : 64 ≤ dp m a
  · -- depth 64: no cap
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1336) c3 r3.pc (by decide)
      i1316 (by decide) (by rw [r3.pstate, cs_ofNat (by omega) (by decide)]; simpa using h64)
    refine ⟨u4, _, s1.trans (s2.trans (s3.trans s4)), c4, ⟨j4.pc, ?_, ?_, ?_⟩, by simp, ?_⟩
    · rw [j4.mem, r3.mem, r2.mem, j1.mem]
    · rw [j4.regs, r3.regs, x25]
      unfold mm subtreeLeaves; rw [if_neg (by omega)]
    · intro j h25 _
      rw [j4.regs, r3.regs, r2.other _ h25, j1.regs]
    · intro ev hev
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · -- depth below 64: m := min(count - lo, 2^depth)
    have hdl : dp m a < 64 := by omega
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1316
      (by rw [r3.pstate, cs_ofNat (by omega) (by decide)]; simpa using hdl)
    obtain ⟨u5, s5, c5, r5⟩ := step_movz (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i1320 (by decide)
      (by decide)
    obtain ⟨u6, s6, c6, r6⟩ := step_lslv (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1324 (by decide)
      (by decide)
    have x10 : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (2 ^ dp m a) := by
      rw [r6.val, r5.val, r5.other _ (by decide), j4.regs, r3.regs, x22, toNat_ofNat_lt (by omega),
        Nat.mod_eq_of_lt hdl, one_shl hdl]
    have x25' : u6.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (cnt m a - lo m a) := by
      rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, r3.regs, x25]
    obtain ⟨u7, s7, c7, r7⟩ := step_cmp (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i1328
    obtain ⟨u8, s8, c8, r8⟩ := step_csel_rr (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i1332
      (by decide) (by decide)
    have hp2 : 2 ^ dp m a < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hdl
    refine ⟨u8, _, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8)))))), c8,
      ⟨r8.pc, ?_, ?_, ?_⟩, by simp, ?_⟩
    · rw [r8.mem, r7.mem, r6.mem, r5.mem, j4.mem, r3.mem, r2.mem, j1.mem]
    · rw [r8.val, r7.pstate, r7.regs, r7.regs, x10, x25', c_ofNat (by omega) hp2]
      unfold mm subtreeLeaves; rw [if_pos hdl]
      by_cases hle : 2 ^ dp m a ≤ cnt m a - lo m a
      · simp only [hle, decide_true, Bool.true_eq_false, ite_false]
        rw [Nat.min_eq_right hle]
      · simp only [hle, decide_false, ite_true]
        rw [Nat.min_eq_left (by omega)]
    · intro j h25 h10
      rw [r8.other _ h25, r7.regs, r6.other _ h10, r5.other _ h10, j4.regs, r3.regs, r2.other _ h25, j1.regs]
    · intro ev hev
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end

end Ssz.ARM64.ssz_subtree_root.T
