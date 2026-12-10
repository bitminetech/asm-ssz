import SszProofs.ARM64.ssz_level_root.MixSetup

/-!
`ssz_level_root` mixin 1 and the call of `ssz_hash_pair`: `length` to SP + 112, zeros to SP + 120 to
SP + 144 (1332 to 1344) and the jump to 1368 (`len_steps`); the arguments `(ctx, out, SP + 112, out)`
from 1368 to the BL at 1384 (`prep_steps`).
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The events of the length bytes (1332 to 1348). -/
def lenTr (base S L : BitVec 64) : List Event :=
  [aev base 1332 S false (L + 56#64), aev base 1336 S true (S + 112#64), aev base 1340 S true (S + 120#64),
   pairEv base 1344 S true (S + 128#64), pev base 1348 S]

/-- The events of the arguments of the hash call (1368 to 1380). -/
def prepTr (base S : BitVec 64) : List Event :=
  [pev base 1368 S, pev base 1372 S, pev base 1376 S, pev base 1380 S]

/-- The memory at the BL from the memory `M` at 1332, with `length` `v`. -/
def mixMem (M : Arm64.Memory) (S v : BitVec 64) : Arm64.Memory :=
  (((M.write64 (S + 112#64) v).write64 (S + 120#64) 0#64).write64 (S + 128#64) 0#64).write64 (S + 128#64 + 8#64) 0#64

theorem mixMem_eq (M : Arm64.Memory) (S v : BitVec 64) :
    mixMem M S v = (((M.write64 (S + 112#64) v).write64 (S + 112#64 + 8#64) 0#64).write64 (S + 112#64 + 16#64) 0#64).write64
      (S + 112#64 + 24#64) 0#64 := by
  unfold mixMem
  have e1 : S + 120#64 = S + 112#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : S + 128#64 = S + 112#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : S + 128#64 + 8#64 = S + 112#64 + 24#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [e3, e1, e2]

structure LenOut (base : BitVec 64) (S : BitVec 64) (v : BitVec 64) (M : Arm64.Memory) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 1368
  mem : u.mem = mixMem M S v
  sp : u.sp = S
  other : ∀ j : BitVec 5, j ≠ 10#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

structure PrepOut (base : BitVec 64) (S C O : BitVec 64) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 1384
  mem : u.mem = t.mem
  sp : u.sp = S
  x0 : u.readReg64 (.gpr 0#5) = C
  x1 : u.readReg64 (.gpr 1#5) = O
  x2 : u.readReg64 (.gpr 2#5) = S + 112#64
  x3 : u.readReg64 (.gpr 3#5) = O

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem len_steps {t : State} {L : BitVec 64} (c : Ctx base sha s F18 W t)
    (pc : t.pc = base + BitVec.ofNat 64 1332)
    (h20 : t.readReg64 (.gpr 20#5) = L)
    (al : s.sp.toNat % 16 = 0) (okLen : RdOk s W (L + 56#64))
    (w : ∀ i, i < 32 → t.mem.canWrite (s.sp + 112#64 + BitVec.ofNat 64 i) 1 = true)
    (inW : ∀ p, Within (s.sp + 112#64) 32 p → W p) :
    ∃ u, Seg base sha ret t u (lenTr base s.sp L) ∧ Ctx base sha s F18 W u ∧
      LenOut base s.sp (s.mem.read64 (L + 56#64)) t.mem t u := by
  have tsp : t.sp = s.sp := c.sp
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i1332 (by decide) (by decide) h20 okLen
  have w8 : ∀ k, k + 8 ≤ 32 → u1.mem.canWrite (s.sp + 112#64 + BitVec.ofNat 64 k) 8 = true := fun k hk => by
    rw [r1.mem]; exact canWrite_range _ _ 32 k 8 hk w
  have reg : ∀ j : Nat, j + 8 ≤ 32 → ∀ p, Within (s.sp + 112#64 + BitVec.ofNat 64 j) 8 p → W p := by
    intro j hj p hp
    apply inW
    unfold Within at hp ⊢
    have e : p - (s.sp + 112#64) = (p - (s.sp + 112#64 + BitVec.ofNat 64 j)) + BitVec.ofNat 64 j := by bv_omega
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have sp1 : u1.sp = s.sp := c1.sp
  have a112 : u1.sp + 112#64 = s.sp + 112#64 + BitVec.ofNat 64 0 := by rw [sp1]; simp
  obtain ⟨u2, s2, c2, pc2, m2, g2, sp2⟩ := step_str_sp (ret := ret) c1 r1.pc (by decide) i1336 (by rw [sp1]; exact al)
    (by rw [a112]; exact w8 0 (by omega)) (fun p hp => reg 0 (by omega) p (by rw [← a112]; exact hp))
  have a120 : u2.sp + 120#64 = s.sp + 112#64 + BitVec.ofNat 64 8 := by
    rw [sp2, sp1, BitVec.add_assoc]; rfl
  obtain ⟨u3, s3, c3, pc3, m3, g3, sp3⟩ := step_str_sp (ret := ret) c2 pc2 (by decide) i1340
    (by rw [sp2, sp1]; exact al)
    (by rw [a120, m2, canWrite_write64]; exact w8 8 (by omega))
    (fun p hp => reg 8 (by omega) p (by rw [← a120]; exact hp))
  have a128 : u3.readReg64 .sp + 128#64 = s.sp + 112#64 + BitVec.ofNat 64 16 := by
    rw [readReg64_sp, sp3, sp2, sp1, BitVec.add_assoc]; rfl
  have a136 : u3.readReg64 .sp + 128#64 + 8#64 = s.sp + 112#64 + BitVec.ofNat 64 24 := by
    rw [a128, BitVec.add_assoc]; rfl
  obtain ⟨u4, s4, c4, pc4, m4, g4, sp4⟩ := step_stp (ret := ret) c3 pc3 (by decide) i1344
    (spAligned_of_toNat u3 (by rw [sp3, sp2, sp1]; exact al))
    (by rw [a128, m3, m2, canWrite_write64, canWrite_write64]; exact w8 16 (by omega))
    (by rw [a136, m3, m2, canWrite_write64, canWrite_write64]; exact w8 24 (by omega))
    (fun p hp => by
      rcases hp with hp | hp
      · exact reg 16 (by omega) p (by rw [← a128]; exact hp)
      · exact reg 24 (by omega) p (by rw [← a136]; exact hp))
  obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := ret) (d := 1368) c4 pc4 (by decide) i1348 (by decide)
  have g4' : ∀ j : BitVec 5, j ≠ 10#5 → u4.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j hj => by
    rw [g4, g3, g2, r1.other _ hj]
  refine ⟨u5, ?_, c5, ⟨j5.pc, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans s5)))
    simp only [lenTr, List.cons_append, List.nil_append] at h ⊢
    rw [sp1, sp2, sp1, readReg64_sp, sp3, sp2, sp1] at h
    exact h
  · rw [j5.mem, m4, m3, m2, r1.mem, readReg64_sp, sp3, sp2, sp1, r1.val]
    rfl
  · rw [c5.sp]
  · intro j hj
    rw [j5.regs, g4' j hj]

theorem prep_steps {t : State} {C O : BitVec 64} (c : Ctx base sha s F18 W t)
    (pc : t.pc = base + BitVec.ofNat 64 1368)
    (h19 : t.readReg64 (.gpr 19#5) = C) (h22 : t.readReg64 (.gpr 22#5) = O) :
    ∃ u, Seg base sha ret t u (prepTr base s.sp) ∧ Ctx base sha s F18 W u ∧ PrepOut base s.sp C O t u := by
  have tsp : t.sp = s.sp := c.sp
  obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := ret) c pc (by decide) i1368 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := ret) c5 r5.pc (by decide) i1372 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_addi (ret := ret) c6 r6.pc (by decide) i1376 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := ret) c7 r7.pc (by decide) i1380 (by decide) (by decide)
  refine ⟨u8, ?_, c8, ⟨r8.pc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s5.trans (s6.trans (s7.trans s8))
    simp only [prepTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r8.mem, r7.mem, r6.mem, r5.mem]
  · rw [c8.sp]
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.val, h19]
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.val, r5.other _ (by decide), h22]
  · rw [r8.other _ (by decide), r7.val, readReg64_sp, c6.sp]; rfl
  · rw [r8.val, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), h22]

end Ssz.ARM64.ssz_level_root
