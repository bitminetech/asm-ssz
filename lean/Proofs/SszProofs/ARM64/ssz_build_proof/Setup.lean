import SszProofs.ARM64.ssz_build_proof.Head
import SszProofs.ARM64.ssz_hash_tree_root.Setup

/-!
`ssz_build_proof` SETUP_CTX (3472 to 3544: the `Ctx` at scratch + 96, the `sha` ByteList
at scratch + 8, `ctx.zero` := the table at text 9648), `D` := 63 − clz(index) into X26
(3548 to 3556) and `pass` := 0 at SP + 152 (3560), up to label 30 (3564). Machine level;
the memory at label 30 is `memC`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next)
open Ssz.ARM64.ssz_hash_tree_root (cA_add hA_add within_sub)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The `Ctx` address. -/
abbrev cA (s : State) : BitVec 64 := rS s + (0x060#12 : BitVec 12).zeroExtend 64
/-- The `sha` ByteList address. -/
abbrev hA (s : State) : BitVec 64 := rS s + (0x008#12 : BitVec 12).zeroExtend 64
/-- `fields.offset` of the descriptor. -/
abbrev fOff (s : State) : BitVec 64 := (m0 s).read64 (rT s + 24#64)
/-- The zero table: the ADR at 3540. -/
abbrev zA (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 3540 + 0x00000000000017dc#64
/-- `D` := 63 − clz(index). -/
abbrev dW (s : State) : BitVec 64 :=
  (0x003f#16 : BitVec 16).zeroExtend 64 - BitVec.ofNat 64 (countLeadingZeros (gW s))

/-- The memory after SETUP_CTX. -/
def memS (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((((((((m0 s).write64 (cA s + 0#64) (rT s + nOff s)).write64 (cA s + 8#64) (rT s + fOff s)).write64
    (cA s + 16#64) 0#64).write64 (cA s + 24#64) 0#64).write64 (cA s + 32#64) (hA s)).write64 (hA s + 0#64)
    ((0x0058#16 : BitVec 16).zeroExtend 64)).write64 (hA s + 8#64) ((0x0018#16 : BitVec 16).zeroExtend 64)).write64
    (hA s + 16#64) ((0x0040#16 : BitVec 16).zeroExtend 64)).write64 (cA s + 40#64) (zA base))

/-- The memory at label 30 of pass 0. -/
def memC (base : BitVec 64) (s : State) : Arm64.Memory := (memS base s).write64 (S0 s + 0x98#64) 0#64

def setTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 3472 (S0 s), aev base 3476 (S0 s) false (rT s + 8#64), pev base 3480 (S0 s),
   aev base 3484 (S0 s) true (cA s + 0#64), aev base 3488 (S0 s) false (rT s + 24#64), pev base 3492 (S0 s),
   aev base 3496 (S0 s) true (cA s + 8#64), aev base 3500 (S0 s) true (cA s + 16#64),
   aev base 3504 (S0 s) true (cA s + 24#64), pev base 3508 (S0 s), aev base 3512 (S0 s) true (cA s + 32#64),
   pev base 3516 (S0 s), aev base 3520 (S0 s) true (hA s + 0#64), pev base 3524 (S0 s),
   aev base 3528 (S0 s) true (hA s + 8#64), pev base 3532 (S0 s), aev base 3536 (S0 s) true (hA s + 16#64),
   pev base 3540 (S0 s), aev base 3544 (S0 s) true (cA s + 40#64),
   pev base 3548 (S0 s), pev base 3552 (S0 s), pev base 3556 (S0 s), aev base 3560 (S0 s) true (S0 s + 0x98#64)]

/-- The state at 3472. -/
structure SetIn (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 3472
  mem : u.mem = m0 s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rT s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rV s
  x22 : u.readReg64 (.gpr 22#5) = rB s
  x23 : u.readReg64 (.gpr 23#5) = rS s
  x24 : u.readReg64 (.gpr 24#5) = gW s
  x25 : u.readReg64 (.gpr 25#5) = nodeA s

/-- The state at label 30 of pass 0 (3564). -/
structure SetOut (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 3564
  mem : u.mem = memC base s
  sp : u.sp = S0 s
  x19 : u.readReg64 (.gpr 19#5) = cA s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rV s
  x22 : u.readReg64 (.gpr 22#5) = rB s
  x23 : u.readReg64 (.gpr 23#5) = rS s
  x24 : u.readReg64 (.gpr 24#5) = gW s
  x25 : u.readReg64 (.gpr 25#5) = nodeA s
  x26 : u.readReg64 (.gpr 26#5) = dW s

theorem passOff (S : BitVec 64) : S + 0x98#64 = S + 96#64 + BitVec.ofNat 64 56 := by rw [BitVec.add_assoc]; rfl

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem cw_scr {t : State} (ct : Ctx base sha (s0 s) F18 W t)
    (wsc : ∀ k, k < 144 → (m0 s).canWrite (rS s + BitVec.ofNat 64 k) 1 = true) {c : Nat} (hc : c + 8 ≤ 144) :
    t.mem.canWrite (rS s + BitVec.ofNat 64 c) 8 = true :=
  canWrite_range _ _ 144 c 8 hc (fun k hk => by rw [(ct.keep _).2]; exact wsc k hk)

theorem cw_loc {t : State} (ct : Ctx base sha (s0 s) F18 W t)
    (wsl : ∀ k, k < 96 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true) {c : Nat} (hc : c + 8 ≤ 96) :
    t.mem.canWrite (S0 s + 96#64 + BitVec.ofNat 64 c) 8 = true :=
  canWrite_range _ _ 96 c 8 hc (fun k hk => by rw [(ct.keep _).2]; exact wsl k hk)

theorem setup_steps {u : State} (c : Ctx base sha (s0 s) F18 W u) (hin : SetIn base s u)
    (al : (S0 s).toNat % 16 = 0)
    (wsc : ∀ k, k < 144 → (m0 s).canWrite (rS s + BitVec.ofNat 64 k) 1 = true)
    (hW : ∀ p, Within (rS s) 144 p → W p)
    (wsl : ∀ k, k < 96 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true)
    (hWs : ∀ p, Within (S0 s + 96#64) 112 p → W p)
    (ok8 : RdOk (s0 s) W (rT s + 8#64)) (ok24 : RdOk (s0 s) W (rT s + 24#64)) :
    ∃ t, Seg base sha ret u t (setTr base s) ∧ Ctx base sha (s0 s) F18 W t ∧ SetOut base s t := by
  have scW : ∀ {k : Nat}, k + 8 ≤ 144 → ∀ p, Within (rS s + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hW p (within_sub hk (by norm_num) hp)
  have slW : ∀ {k : Nat}, k + 8 ≤ 96 → ∀ p, Within (S0 s + 96#64 + BitVec.ofNat 64 k) 8 p → W p :=
    fun hk p hp => hWs p (within_sub (by omega) (by norm_num) hp)
  -- 3472: x19 := scratch + 96
  obtain ⟨u1, s1, c1, r1⟩ := hstep_addi (ret := ret) c hin.pc (by decide) i3472 (by decide) (by decide)
  have x19_1 : u1.readReg64 (.gpr 19#5) = cA s := by rw [r1.val, hin.x23]
  have x0_1 : u1.readReg64 (.gpr 0#5) = rT s := by rw [r1.other 0#5 (by decide), hin.x0]
  -- 3476..1800: ctx.nodes
  obtain ⟨u2, s2, c2, r2⟩ := hstep_ld (ret := ret) c1 r1.pc (by decide) i3476 (by decide) (by decide) x0_1 ok8
  obtain ⟨u3, s3, c3, r3⟩ := hstep_addr (ret := ret) c2 r2.pc (by decide) i3480 (by decide) (by decide)
  have x9_3 : u3.readReg64 (.gpr 9#5) = rT s + nOff s := by
    rw [r3.val, r2.other 0#5 (by decide), r2.val, x0_1]
  have x19_3 : u3.readReg64 (.gpr 19#5) = cA s := by
    rw [r3.other 19#5 (by decide), r2.other 19#5 (by decide), x19_1]
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := hstep_str (ret := ret) c3 r3.pc (by decide) i3484
    (by rw [x19_3, cA_add]; exact cw_scr c3 wsc (by omega))
    (fun p hp => by rw [x19_3, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_3] at s4
  rw [x19_3, x9_3] at m4
  have x0_4 : u4.readReg64 (.gpr 0#5) = rT s := by rw [g4, r3.other 0#5 (by decide), r2.other 0#5 (by decide), x0_1]
  -- 3488..1812: ctx.fields
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ld (ret := ret) c4 pc4 (by decide) i3488 (by decide) (by decide) x0_4 ok24
  obtain ⟨u6, s6, c6, r6⟩ := hstep_addr (ret := ret) c5 r5.pc (by decide) i3492 (by decide) (by decide)
  have x9_6 : u6.readReg64 (.gpr 9#5) = rT s + fOff s := by
    rw [r6.val, r5.other 0#5 (by decide), r5.val, x0_4]
  have x19_6 : u6.readReg64 (.gpr 19#5) = cA s := by
    rw [r6.other 19#5 (by decide), r5.other 19#5 (by decide), g4, x19_3]
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := hstep_str (ret := ret) c6 r6.pc (by decide) i3496
    (by rw [x19_6, cA_add]; exact cw_scr c6 wsc (by omega))
    (fun p hp => by rw [x19_6, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_6] at s7
  rw [x19_6, x9_6] at m7
  have x19_7 : u7.readReg64 (.gpr 19#5) = cA s := by rw [g7, x19_6]
  -- 3500, 1820: ctx.write, ctx.end
  obtain ⟨u8, s8, c8, pc8, m8, g8, _⟩ := hstep_str (ret := ret) c7 pc7 (by decide) i3500
    (by rw [x19_7, cA_add]; exact cw_scr c7 wsc (by omega))
    (fun p hp => by rw [x19_7, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_7] at s8
  rw [x19_7] at m8
  have x19_8 : u8.readReg64 (.gpr 19#5) = cA s := by rw [g8, x19_7]
  obtain ⟨u9, s9, c9, pc9, m9, g9, _⟩ := hstep_str (ret := ret) c8 pc8 (by decide) i3504
    (by rw [x19_8, cA_add]; exact cw_scr c8 wsc (by omega))
    (fun p hp => by rw [x19_8, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_8] at s9
  rw [x19_8] at m9
  have x23_9 : u9.readReg64 (.gpr 23#5) = rS s := by
    rw [g9, g8, g7, r6.other 23#5 (by decide), r5.other 23#5 (by decide), g4, r3.other 23#5 (by decide),
      r2.other 23#5 (by decide), r1.other 23#5 (by decide), hin.x23]
  have x19_9 : u9.readReg64 (.gpr 19#5) = cA s := by rw [g9, x19_8]
  -- 3508, 1828: ctx.sha
  obtain ⟨u10, s10, c10, r10⟩ := hstep_addi (ret := ret) c9 pc9 (by decide) i3508 (by decide) (by decide)
  have x9_10 : u10.readReg64 (.gpr 9#5) = hA s := by rw [r10.val, x23_9]
  have x19_10 : u10.readReg64 (.gpr 19#5) = cA s := by rw [r10.other 19#5 (by decide), x19_9]
  obtain ⟨u11, s11, c11, pc11, m11, g11, _⟩ := hstep_str (ret := ret) c10 r10.pc (by decide) i3512
    (by rw [x19_10, cA_add]; exact cw_scr c10 wsc (by omega))
    (fun p hp => by rw [x19_10, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_10] at s11
  rw [x19_10, x9_10] at m11
  have x9_11 : u11.readReg64 (.gpr 9#5) = hA s := by rw [g11, x9_10]
  -- 3516..1852: the sha ByteList header
  obtain ⟨u12, s12, c12, r12⟩ := hstep_movz (ret := ret) c11 pc11 (by decide) i3516 (by decide) (by decide)
  have x9_12 : u12.readReg64 (.gpr 9#5) = hA s := by rw [r12.other 9#5 (by decide), x9_11]
  obtain ⟨u13, s13, c13, pc13, m13, g13, _⟩ := hstep_str (ret := ret) c12 r12.pc (by decide) i3520
    (by rw [x9_12, hA_add]; exact cw_scr c12 wsc (by omega))
    (fun p hp => by rw [x9_12, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_12] at s13
  rw [x9_12, r12.val] at m13
  have x9_13 : u13.readReg64 (.gpr 9#5) = hA s := by rw [g13, x9_12]
  obtain ⟨u14, s14, c14, r14⟩ := hstep_movz (ret := ret) c13 pc13 (by decide) i3524 (by decide) (by decide)
  have x9_14 : u14.readReg64 (.gpr 9#5) = hA s := by rw [r14.other 9#5 (by decide), x9_13]
  obtain ⟨u15, s15, c15, pc15, m15, g15, _⟩ := hstep_str (ret := ret) c14 r14.pc (by decide) i3528
    (by rw [x9_14, hA_add]; exact cw_scr c14 wsc (by omega))
    (fun p hp => by rw [x9_14, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_14] at s15
  rw [x9_14, r14.val] at m15
  have x9_15 : u15.readReg64 (.gpr 9#5) = hA s := by rw [g15, x9_14]
  obtain ⟨u16, s16, c16, r16⟩ := hstep_movz (ret := ret) c15 pc15 (by decide) i3532 (by decide) (by decide)
  have x9_16 : u16.readReg64 (.gpr 9#5) = hA s := by rw [r16.other 9#5 (by decide), x9_15]
  obtain ⟨u17, s17, c17, pc17, m17, g17, _⟩ := hstep_str (ret := ret) c16 r16.pc (by decide) i3536
    (by rw [x9_16, hA_add]; exact cw_scr c16 wsc (by omega))
    (fun p hp => by rw [x9_16, hA_add] at hp; exact scW (by omega) p hp)
  rw [x9_16] at s17
  rw [x9_16, r16.val] at m17
  -- 3540, 1860: ctx.zero
  obtain ⟨u18, s18, c18, r18⟩ := hstep_adr (ret := ret) c17 pc17 (by decide) i3540 (by decide) (by decide)
  have x9_18 : u18.readReg64 (.gpr 9#5) = zA base := by rw [r18.val, pc17] <;> rfl
  have x19_18 : u18.readReg64 (.gpr 19#5) = cA s := by
    rw [r18.other 19#5 (by decide), g17, r16.other 19#5 (by decide), g15, r14.other 19#5 (by decide), g13,
      r12.other 19#5 (by decide), g11, x19_10]
  obtain ⟨u19, s19, c19, pc19, m19, g19, _⟩ := hstep_str (ret := ret) c18 r18.pc (by decide) i3544
    (by rw [x19_18, cA_add]; exact cw_scr c18 wsc (by omega))
    (fun p hp => by rw [x19_18, cA_add] at hp; exact scW (by omega) p hp)
  rw [x19_18] at s19
  rw [x19_18, x9_18] at m19
  -- the kept registers from u10 to u19
  have k19 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → u19.readReg64 (.gpr j) = u9.readReg64 (.gpr j) := by
    intro j h9 h10
    rw [g19, r18.other j h9, g17, r16.other j h10, g15, r14.other j h10, g13, r12.other j h10, g11, r10.other j h9]
  have k9 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 19#5 → u9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h9 h19
    rw [g9, g8, g7, r6.other j h9, r5.other j h9, g4, r3.other j h9, r2.other j h9, r1.other j h19]
  have kk : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 19#5 → u19.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h9 h10 h19 => by rw [k19 j h9 h10, k9 j h9 h19]
  -- 3548..2676: D
  obtain ⟨u20, s20, c20, r20⟩ := hstep_clz (ret := ret) c19 pc19 (by decide) i3548 (by decide) (by decide)
  obtain ⟨u21, s21, c21, r21⟩ := hstep_movz (ret := ret) c20 r20.pc (by decide) i3552 (by decide) (by decide)
  obtain ⟨u22, s22, c22, r22⟩ := hstep_subr (ret := ret) c21 r21.pc (by decide) i3556 (by decide) (by decide)
  have x26_22 : u22.readReg64 (.gpr 26#5) = dW s := by
    rw [r22.val, r21.val, r21.other 9#5 (by decide), r20.val, kk 24#5 (by decide) (by decide) (by decide), hin.x24]
  have sp22 : u22.sp = S0 s := c22.sp
  -- 3560: pass := 0
  obtain ⟨u23, s23, c23, pc23, m23, g23, _⟩ := hstep_str_sp (ret := ret) c22 r22.pc (by decide) i3560
    (by rw [sp22]; exact al) (by rw [sp22, passOff]; exact cw_loc c22 wsl (by omega))
    (fun p hp => by rw [sp22, passOff] at hp; exact slW (by omega) p hp)
  rw [sp22] at s23
  rw [sp22] at m23
  have k23 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 19#5 → j ≠ 26#5 →
      u23.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h9 h10 h19 h26
    rw [g23, r22.other j h26, r21.other j h10, r20.other j h9, kk j h9 h10 h19]
  have x19_19 : u19.readReg64 (.gpr 19#5) = cA s := by rw [g19, x19_18]
  have mem23 : u23.mem = memC base s := by
    rw [m23, r22.mem, r21.mem, r20.mem, m19, r18.mem, m17, r16.mem, m15, r14.mem, m13, r12.mem]
    rw [m11, r10.mem, m9, m8, m7, r6.mem, r5.mem, m4, r3.mem, r2.mem, r1.mem, hin.mem]
    rfl
  refine ⟨u23, ?_, c23, ⟨pc23, mem23, c23.sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans
      (s19.trans (s20.trans (s21.trans (s22.trans s23)))))))))))))))))))))
    simp only [setTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [g23, r22.other 19#5 (by decide), r21.other 19#5 (by decide), r20.other 19#5 (by decide), x19_19]
  · rw [k23 _ (by decide) (by decide) (by decide) (by decide), hin.x20]
  · rw [k23 _ (by decide) (by decide) (by decide) (by decide), hin.x21]
  · rw [k23 _ (by decide) (by decide) (by decide) (by decide), hin.x22]
  · rw [k23 _ (by decide) (by decide) (by decide) (by decide), hin.x23]
  · rw [k23 _ (by decide) (by decide) (by decide) (by decide), hin.x24]
  · rw [k23 _ (by decide) (by decide) (by decide) (by decide), hin.x25]
  · rw [g23, x26_22]

end Ssz.ARM64.ssz_build_proof
