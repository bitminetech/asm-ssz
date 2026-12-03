import SszProofs.ARM64.ssz_verify_merkle_proof.Final

/-!
The setup of the loop of `ssz_verify_merkle_proof`, offsets 8032 to 8096:
the first branch node address in X19, `root` and `valid` in X22 and X23, the
leaf copied into the node at `frameOf S + 184`, the `ByteList` header 88, 24,
64 at `frameOf S + 96`, and level 0 in X24. It ends in `LoopInv 0`.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State}

theorem read_out {t : State} (c : Ctx base sha s (fun _ => False) t) (a : BitVec 64)
    (h : ∀ i, i < 8 → ¬InStack s.sp (a + BitVec.ofNat 64 i)) : t.mem.read64 a = s.mem.read64 a :=
  read64_congr fun i hi => c.same _ (h i hi) id

theorem read_ok {t : State} {W : BitVec 64 → Prop} (c : Ctx base sha s W t) (a : BitVec 64)
    (h : ∀ i, i < 8 → s.mem.canRead (a + BitVec.ofNat 64 i) 1 = true) : t.mem.canRead a 8 = true :=
  caller_read_of_bytes _ _ _ fun i hi => (c.keep _).1 (h i hi)

theorem hdr_out (E : MEntry base sha s) (c : Nat) (hc : c + 8 ≤ 24) (i : Nat) (hi : i < 8) :
    ¬InStack s.sp (argB s + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  rw [add_lit]
  exact E.hdrOut _ (within_offset _ _ 24 (by omega) (by omega))

theorem hdr_region (E : MEntry base sha s) (c : Nat) (hc : c + 8 ≤ 24) (p : BitVec 64)
    (hp : Within (fpOf s + BitVec.ofNat 64 96 + BitVec.ofNat 64 c) 8 p) :
    (InStack s.sp p ∨ False) ∧ ¬Within (frameOf s.sp) 96 p := by
  rw [add_lit] at hp
  have := window_region E.frame.room (96 + c) 8 (by omega) (by omega) hp
  exact ⟨Or.inl this.1, this.2⟩

theorem setup_run {t : State} (E : MEntry base sha s) (c : Ctx base sha s (fun _ => False) t)
    (pc : t.pc = base + BitVec.ofNat 64 8032) (x20 : t.readReg64 (x 20) = cntOf s)
    (x21 : t.readReg64 (x 21) = gOf s)
    (args : ∀ j : BitVec 5, j.toNat < 5 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)) :
    ∃ u, Seg base sha (s.readReg64 (x 30)) t u (setupTrace base s.sp (argL s) (argB s)) ∧
      LoopInv base sha s 0 u := by
  have room := E.frame.room
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := setup_code
  have x1 : t.readReg64 (.gpr 1#5) = argB s := args _ (by decide)
  -- ldr x9, [x1, #8]
  obtain ⟨u1, s1, k1, r1⟩ := step_ldr (ret := s.readReg64 (x 30)) c pc (by decide) e0 (by decide) (by decide)
    (by rw [x1]; exact read_ok c _ E.offRead)
  have v1 : u1.readReg64 (.gpr 9#5) = offOf s := by
    rw [r1.val, x1, read_out c _ (hdr_out E 8 (by omega))]; rfl
  -- add x19, x1, x9 ; mov x22, x3 ; mov x23, x4 ; add x9, sp, #184
  obtain ⟨u2, s2, k2, r2⟩ := step_addr k1 r1.pc (by decide) e1 (by decide) (by decide)
  obtain ⟨u3, s3, k3, r3⟩ := step_mov k2 r2.pc (by decide) e2 (by decide) (by decide)
  obtain ⟨u4, s4, k4, r4⟩ := step_mov k3 r3.pc (by decide) e3 (by decide) (by decide)
  obtain ⟨u5, s5, k5, r5⟩ := step_addi k4 r4.pc (by decide) e4 (by decide) (by decide)
  have back : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 19#5 → j ≠ 22#5 → j ≠ 23#5 →
      u5.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j h9 h19 h22 h23
    rw [r5.other j h9, r4.other j h23, r3.other j h22, r2.other j h19, r1.other j h9]
  have x0_5 : u5.readReg64 (.gpr 0#5) = argL s := by
    rw [back _ (by decide) (by decide) (by decide) (by decide)]; exact args _ (by decide)
  have x9_5 : u5.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 184 := by
    rw [r5.val, sp_imm k4 184 (by omega)]
  have mem5 : u5.mem = t.mem := by rw [r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  -- COPY32 x9, x0
  obtain ⟨u6, s6, k6, pc6, mem6, regs6⟩ := step_copy k5 r5.pc copy_leaf
    (by intro i hi; rw [x0_5]; exact (k5.keep _).1 (E.leafRead i hi))
    (by intro i hi; rw [x9_5]; exact stack_write E.frame k5 (window_stack room 184 32 (by omega)
      (window_at room 184 32 i (by omega) hi)))
    (by
      rw [x9_5, x0_5]
      intro p ⟨a, b⟩
      exact E.leafOut p b (window_stack room 184 32 (by omega) a))
    (by intro p hp; rw [x9_5] at hp; exact window_region room 184 32 (by omega) (by omega) hp)
  -- add x9, sp, #96 ; three header stores ; mov x24, #0
  obtain ⟨u7, s7, k7, r7⟩ := step_addi k6 pc6 (by decide) e5 (by decide) (by decide)
  have x9_7 : u7.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 96 := by rw [r7.val, sp_imm k6 96 (by omega)]
  have hw : ∀ (v : State), Ctx base sha s (fun _ => False) v → v.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 96 →
      ∀ c, c + 8 ≤ 24 → v.mem.canWrite (v.readReg64 (.gpr 9#5) + BitVec.ofNat 64 c) 8 = true := by
    intro v cv h9 c hc
    rw [h9, canWrite_bytes]
    intro i hi
    rw [add_lit, add_lit]
    exact stack_write E.frame cv (window_stack room (96 + (c + i)) 1 (by omega)
      (by
        have h := within_offset (fpOf s + BitVec.ofNat 64 (96 + (c + i))) 0 1 (by omega) (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h))
  obtain ⟨u8, s8, k8, r8⟩ := step_movz k7 r7.pc (by decide) e6 (by decide) (by decide)
  have x9_8 : u8.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 96 := by rw [r8.other _ (by decide), x9_7]
  obtain ⟨u9, s9, k9, pc9, mem9, regs9⟩ := step_str (rt := 10#5) k8 r8.pc (by decide) e7
    (hw u8 k8 x9_8 0 (by omega)) (by intro p hp; rw [x9_8] at hp; exact hdr_region E 0 (by omega) p hp)
  obtain ⟨u10, s10, k10, r10⟩ := step_movz k9 pc9 (by decide) e8 (by decide) (by decide)
  have x9_10 : u10.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 96 := by
    rw [r10.other _ (by decide), regs9, x9_8]
  obtain ⟨u11, s11, k11, pc11, mem11, regs11⟩ := step_str (rt := 10#5) k10 r10.pc (by decide) e9
    (hw u10 k10 x9_10 8 (by omega)) (by intro p hp; rw [x9_10] at hp; exact hdr_region E 8 (by omega) p hp)
  obtain ⟨u12, s12, k12, r12⟩ := step_movz k11 pc11 (by decide) e10 (by decide) (by decide)
  have x9_12 : u12.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 96 := by
    rw [r12.other _ (by decide), regs11, x9_10]
  obtain ⟨u13, s13, k13, pc13, mem13, regs13⟩ := step_str (rt := 10#5) k12 r12.pc (by decide) e11
    (hw u12 k12 x9_12 16 (by omega)) (by intro p hp; rw [x9_12] at hp; exact hdr_region E 16 (by omega) p hp)
  obtain ⟨u14, s14, k14, r14⟩ := step_movz k13 pc13 (by decide) e12 (by decide) (by decide)
  -- registers at the loop head
  have keep14 : ∀ j : BitVec 5, j ≠ 24#5 → j ≠ 10#5 → j ≠ 9#5 → j ≠ 16#5 → j ≠ 17#5 →
      u14.readReg64 (.gpr j) = u5.readReg64 (.gpr j) := by
    intro j h24 h10 h9 h16 h17
    rw [r14.other j h24, regs13, r12.other j h10, regs11, r10.other j h10, regs9, r8.other j h10,
      r7.other j h9, regs6 j h16 h17]
  have notHdr : ∀ c i, c + 8 ≤ 24 → i < 32 →
      ¬Within (fpOf s + BitVec.ofNat 64 96 + BitVec.ofNat 64 c) 8 (fpOf s + BitVec.ofNat 64 184 + BitVec.ofNat 64 i) := by
    intro c i hc hi w
    rw [add_lit, add_lit, window_iff room (96 + c) 8 (by omega)] at w
    rw [frame_off_toNat room (184 + i) (by omega)] at w
    omega
  have a0 : fpOf s + BitVec.ofNat 64 96 + 0#64 = fpOf s + BitVec.ofNat 64 96 := BitVec.add_zero _
  refine ⟨u14, ?_, ⟨k14, r14.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := ((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans
      s10).trans s11).trans s12).trans s13).trans s14
    rw [x1, x0_5, x9_5, x9_8, x9_10, x9_12] at h
    simpa only [setupTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  · rw [x, keep14 _ (by decide) (by decide) (by decide) (by decide) (by decide), r5.other _ (by decide),
      r4.other _ (by decide), r3.other _ (by decide), r2.val]
    simp only [x]
    rw [r1.other _ (by decide), x1, v1, nodeAddr, Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  · rw [x, keep14 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      back _ (by decide) (by decide) (by decide) (by decide)]; exact x20
  · rw [x, keep14 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      back _ (by decide) (by decide) (by decide) (by decide)]; exact x21
  · rw [x, keep14 _ (by decide) (by decide) (by decide) (by decide) (by decide), r5.other _ (by decide),
      r4.other _ (by decide), r3.val]
    simp only [x]
    rw [r2.other _ (by decide), r1.other _ (by decide)]; exact args _ (by decide)
  · rw [x, keep14 _ (by decide) (by decide) (by decide) (by decide) (by decide), r5.other _ (by decide), r4.val]
    simp only [x]
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]; exact args _ (by decide)
  · rw [x, r14.val]; rfl
  · rw [r14.mem, mem13, x9_12, r12.mem, mem11, x9_10, r10.mem, mem9, x9_8,
      read64_write64_sep _ _ _ _ (sep8_off_base _ 16 (by omega) (by omega)),
      read64_write64_sep _ _ _ _ (sep8_off_base _ 8 (by omega) (by omega)), a0, read64_write64_same, r8.val]
    rfl
  · rw [r14.mem, mem13, x9_12, r12.mem, mem11, x9_10,
      read64_write64_sep _ _ _ _ (sep8_offsets _ 16 8 (by omega) (by omega) (by omega)), read64_write64_same,
      r10.val]
    rfl
  · rw [r14.mem, mem13, x9_12, read64_write64_same, r12.val]
    rfl
  · have keepNode : memBytes u14.mem (fpOf s + BitVec.ofNat 64 184) 32 = memBytes u6.mem (fpOf s + BitVec.ofNat 64 184) 32 := by
      apply memBytes_congr
      intro i hi
      rw [r14.mem, mem13, x9_12, r12.mem, mem11, x9_10, r10.mem, mem9, x9_8, r8.mem, r7.mem,
        read8_write64_out _ _ _ _ (notHdr 16 i (by omega) hi), read8_write64_out _ _ _ _ (notHdr 8 i (by omega) hi),
        read8_write64_out _ _ _ _ (by have := notHdr 0 i (by omega) hi; rwa [show BitVec.ofNat 64 0 = 0#64 from rfl] at this)]
    rw [keepNode, mem6, x0_5, x9_5, memBytes_copy _ _ _ (by
        intro p ⟨a, b⟩
        exact E.leafOut p b (window_stack room 184 32 (by omega) a)), mem5]
    rw [nodeOf, climbN, leafOf]
    exact memBytes_congr fun i hi => c.same _ (E.leafOut _ (within_offset _ i 32 hi (by omega))) id

end Ssz.ARM64.ssz_verify_merkle_proof
