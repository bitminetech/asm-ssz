import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Loop

/-!
The packed path of `ssz_level_leaf` from 5592 to the copy loop (5640): `out` := 32
zero bytes, X10 := level.a + 32 × index, X13 := min(level.b − 32 × index, 32),
X15 := out.
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut FlagOut pc_next subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- `out` zeroed by the two STPs. -/
abbrev zeroMem (M : Arm64.Memory) (O : BitVec 64) : Arm64.Memory :=
  (((M.write64 (O + 0#64) 0#64).write64 (O + 0#64 + 8#64) 0#64).write64 (O + 16#64) 0#64).write64
    (O + 16#64 + 8#64) 0#64

/-- The events from 5592 to 5636. -/
def packTr (base S L I O : BitVec 64) : List Event :=
  [pairEv base 5592 S true (O + 0#64), pairEv base 5596 S true (O + 16#64),
   aev base 5600 S false (L + 16#64), aev base 5604 S false (L + 24#64), aev base 5608 S false (I + 0#64),
   pev base 5612 S, pev base 5616 S, pev base 5620 S, pev base 5624 S, pev base 5628 S, pev base 5632 S,
   pev base 5636 S]

/-- The copy count as the code computes it. -/
abbrev cnt (Bv Xv : BitVec 64) : BitVec 64 :=
  if (subFlags (Bv - Xv <<< 5) ((0x20#16).zeroExtend 64)).c = false then Bv - Xv <<< 5 else (0x20#16).zeroExtend 64

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem pack_setup {t : State} {L I O : BitVec 64}
    (c : Ctx base sha s F18 W t) (pc : t.pc = base + BitVec.ofNat 64 5592)
    (x20 : t.readReg64 (.gpr 20#5) = L) (x21 : t.readReg64 (.gpr 21#5) = I) (x23 : t.readReg64 (.gpr 23#5) = O)
    (wO : ∀ i, i < 32 → s.mem.canWrite (O + BitVec.ofNat 64 i) 1 = true)
    (inW : ∀ p, Within O 32 p → W p)
    (okA : RdOk s W (L + 16#64)) (okB : RdOk s W (L + 24#64)) (okI : RdOk s W (I + 0#64)) :
    ∃ u, Seg base sha ret t u (packTr base s.sp L I O) ∧ Ctx base sha s F18 W u ∧
      u.pc = base + BitVec.ofNat 64 5640 ∧ u.mem = zeroMem t.mem O ∧
      u.readReg64 (.gpr 10#5) = s.mem.read64 (L + 16#64) + s.mem.read64 (I + 0#64) <<< 5 ∧
      u.readReg64 (.gpr 15#5) = O ∧
      u.readReg64 (.gpr 13#5) = cnt (s.mem.read64 (L + 24#64)) (s.mem.read64 (I + 0#64)) := by
  have wr : ∀ c' : Nat, c' + 8 ≤ 32 → t.mem.canWrite (O + BitVec.ofNat 64 c') 8 = true := by
    intro c' hc
    have h := canWrite_range t.mem O 32 c' 8 hc (fun k hk => by rw [(c.keep _).2]; exact wO k hk)
    exact h
  have reg8 : ∀ c' : Nat, c' + 16 ≤ 32 → ∀ p, Within (O + BitVec.ofNat 64 c') 8 p ∨
      Within (O + BitVec.ofNat 64 c' + 8#64) 8 p → W p := by
    intro c' hc p hp
    apply inW
    rcases hp with hp | hp
    · unfold Within at hp ⊢
      have e : p - O = (p - (O + BitVec.ofNat 64 c')) + BitVec.ofNat 64 c' := by bv_omega
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c' < 2 ^ 64)]
      omega
    · unfold Within at hp ⊢
      have e : p - O = (p - (O + BitVec.ofNat 64 c' + 8#64)) + BitVec.ofNat 64 (c' + 8) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c' + 8 < 2 ^ 64)]
      omega
  have r0 := reg8 0 (by omega)
  have r16 := reg8 16 (by omega)
  have e0 : O + BitVec.ofNat 64 0 = O + 0#64 := rfl
  have e8 : O + BitVec.ofNat 64 8 = O + 0#64 + 8#64 := by bv_omega
  have e16 : O + BitVec.ofNat 64 16 = O + 16#64 := rfl
  have e24 : O + BitVec.ofNat 64 24 = O + 16#64 + 8#64 := by bv_omega
  rw [e0] at r0
  rw [e16] at r16
  obtain ⟨u1, s1, c1, pc1, m1, g1, _⟩ := step_stp (ret := ret) c pc (by decide) i5592 rfl
    (by rw [x23, ← e0]; exact wr 0 (by omega)) (by rw [x23, ← e8]; exact wr 8 (by omega)) (by rw [x23]; exact r0)
  have x23' : u1.readReg64 (.gpr 23#5) = O := by rw [g1, x23]
  obtain ⟨u2, s2, c2, pc2, m2, g2, _⟩ := step_stp (ret := ret) c1 pc1 (by decide) i5596 rfl
    (by rw [x23', m1, canWrite_write64, canWrite_write64, ← e16]; exact wr 16 (by omega))
    (by rw [x23', m1, canWrite_write64, canWrite_write64, ← e24]; exact wr 24 (by omega)) (by rw [x23']; exact r16)
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 pc2 (by decide) i5600 (by decide) (by decide)
    (by rw [g2, g1, x20]) okA
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i5604 (by decide) (by decide)
    (by rw [r3.other _ (by decide), g2, g1, x20]) okB
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret) c4 r4.pc (by decide) i5608 (by decide) (by decide)
    (by rw [r4.other _ (by decide), r3.other _ (by decide), g2, g1, x21]) okI
  obtain ⟨u6, s6, c6, r6⟩ := step_lsl5 (ret := ret) c5 r5.pc (by decide) i5612 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_addr (ret := ret) c6 r6.pc (by decide) i5616 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := step_subr (ret := ret) c7 r7.pc (by decide) i5620 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := step_movz (ret := ret) c8 r8.pc (by decide) i5624 (by decide) (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := step_cmp (ret := ret) c9 r9.pc (by decide) i5628
  obtain ⟨u11, s11, c11, r11⟩ := step_csel_rr (ret := ret) c10 r10.pc (by decide) i5632 (by decide) (by decide)
  obtain ⟨u12, s12, c12, r12⟩ := step_mov (ret := ret) c11 r11.pc (by decide) i5636 (by decide) (by decide)
  have x12 : u6.readReg64 (.gpr 12#5) = s.mem.read64 (I + 0#64) <<< 5 := by rw [r6.val, r5.val]
  have x13 : u9.readReg64 (.gpr 13#5) = s.mem.read64 (L + 24#64) - s.mem.read64 (I + 0#64) <<< 5 := by
    rw [r9.other _ (by decide), r8.val, r7.other 11#5 (by decide), r7.other 12#5 (by decide), x12,
      r6.other 11#5 (by decide), r5.other 11#5 (by decide), r4.val]
  refine ⟨u12, ?_, c12, r12.pc, ?_, ?_, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans s12))))))))))
    simp only [packTr, List.cons_append, List.nil_append] at h ⊢
    rw [x23, x23'] at h
    exact h
  · rw [r12.mem, r11.mem, r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, m2, m1, x23', x23]; rfl
  · rw [r12.other _ (by decide), r11.other _ (by decide), r10.regs, r9.other _ (by decide), r8.other _ (by decide),
      r7.val, x12, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val]
  · rw [r12.val, r11.other _ (by decide), r10.regs, r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide), g2, x23']
  · rw [r12.other _ (by decide), r11.val, r10.pstate, r10.regs, r10.regs, x13, r9.val]

end Ssz.ARM64.ssz_level_leaf.T
