import SszProofs.ARM64.ssz_value_level.Mid

/-!
Label 20 of `ssz_value_level`: a `PartRef` at X9 with offsets from X10, for the
node at X1 of kind X12. A container goes to label 40; a `ByteList` writes
`length` and `mixin` and goes to label 50 with `count` bytes, a `BitList` with
`(count + 7) / 8` bytes; a `List` writes `length` and `mixin` and goes to
label 23, any other kind goes to label 23 directly.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha : BitVec 64} {s : State}

/-- `length` := `cnt` and `mixin` := 1, in the order of the stores. -/
def Gl (G : Nat → BitVec 64) (cnt : BitVec 64) : Nat → BitVec 64 := upd (upd G 7 cnt) 6 1#64

def tr20 (base S L N C R kind E esz ekd Ch FA : BitVec 64) : List Event :=
  [aev base 264 S false (R + 0#64), pev base 268 S, aev base 272 S false (R + 8#64), pev base 276 S,
    pev base 280 S, pev base 284 S, pev base 288 S] ++
  (if kind = 9#64 then tr40 base S L N C Ch FA
   else pev base 292 S :: pev base 296 S :: pev base 300 S ::
    (if kind = 4#64 then
      [aev base 304 S true (L + 56#64), aev base 308 S true (L + 48#64), pev base 312 S, pev base 316 S] ++
        tr50 base S L
     else pev base 320 S :: pev base 324 S ::
      (if kind = 6#64 then
        [aev base 328 S true (L + 56#64), aev base 332 S true (L + 48#64), pev base 336 S, pev base 340 S,
          pev base 344 S] ++ tr50 base S L
       else pev base 348 S :: pev base 352 S ::
        (if kind = 8#64 then
          [aev base 356 S true (L + 56#64), aev base 360 S true (L + 48#64)] ++ tr23 base S L N C E esz ekd
         else tr23 base S L N C E esz ekd))))

def G20 (G : Nat → BitVec 64) (N len st cnt kind E esz ekd ems Ch fl : BitVec 64) : Nat → BitVec 64 :=
  if kind = 9#64 then G40 G st N len Ch fl
  else if kind = 4#64 then G50 (Gl G cnt) st cnt
  else if kind = 6#64 then G50 (Gl G cnt) st ((cnt + 7#64) >>> 3)
  else if kind = 8#64 then G30 (Gl G cnt) st cnt E esz ekd ems
  else G30 G st cnt E esz ekd ems

/-- The reads of label 20 for the `PartRef` at `R` and kind `kind`. -/
structure Ok20 (s : State) (R kind : BitVec 64) : Prop where
  off : RdOk s (WL (Lv s)) (R + 0#64)
  cnt : RdOk s (WL (Lv s)) (R + 8#64)
  len : kind = 9#64 → Ok40 s
  el : kind ≠ 9#64 → kind ≠ 4#64 → kind ≠ 6#64 → Ok23 s

theorem cond_eq {u : State} {a v : BitVec 64} {imm : BitVec 12} (h : u.pstate = subFlags a (imm.zeroExtend 64))
    (ha : a = v) : ConditionHolds .EQ u.pstate = decide (v = imm.zeroExtend 64) := by
  rw [h, eq_iff, ha]

theorem cond_ne {u : State} {a v : BitVec 64} {imm : BitVec 12} (h : u.pstate = subFlags a (imm.zeroExtend 64))
    (ha : a = v) : ConditionHolds .NE u.pstate = !decide (v = imm.zeroExtend 64) := by
  rw [h, ne_iff, ha]

theorem b20 {t : State} {G : Nat → BitVec 64} {R BB kind : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 264) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = R) (h10 : t.readReg64 (.gpr 10#5) = BB) (h12 : t.readReg64 (.gpr 12#5) = kind)
    (ok : Ok20 s R kind) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f
        (tr20 base s.sp (Lv s) (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 0#5)) R kind (EA s)
          (s.mem.read64 (EA s + 24#64)) (s.mem.read64 (EA s + 0#64)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 56#64))
        (spineFA (s.mem.read64 (s.readReg64 (.gpr 0#5) + 8#64)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 16#64))
          (s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64)))) ∧
      VOut base sha s f (G20 G (s.readReg64 (.gpr 1#5)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64))
        (BB + s.mem.read64 (R + 0#64)) (s.mem.read64 (R + 8#64)) kind (EA s)
        (s.mem.read64 (EA s + 24#64)) (s.mem.read64 (EA s + 0#64)) (s.mem.read64 (EA s + 32#64))
        (s.mem.read64 (s.readReg64 (.gpr 1#5) + 56#64)) (spineFl s)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i264 rfl (by decide) h9 ok.off
  obtain ⟨u2, s2, c2, r2⟩ := step_addr c1 r1.pc (by decide) i268 rfl (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_ld c2 r2.pc (by decide) i272 rfl (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h9]) ok.cnt
  obtain ⟨u4, s4, c4, r4⟩ := step_mov c3 r3.pc (by decide) i276 rfl (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := step_mov c4 r4.pc (by decide) i280 rfl (by decide)
  obtain ⟨u6, s6, c6, f6⟩ := step_cmpi c5 r5.pc (by decide) i284
  have st9 : u6.readReg64 (.gpr 9#5) = BB + s.mem.read64 (R + 0#64) := by
    rw [f6.regs, r5.other _ (by decide), r4.val, r3.other _ (by decide), r2.val, r1.other _ (by decide), h10, r1.val]
  have st14 : u6.readReg64 (.gpr 14#5) = s.mem.read64 (R + 8#64) := by
    rw [f6.regs, r5.val, r4.other _ (by decide), r3.val]
  have k12 : u6.readReg64 (.gpr 12#5) = kind := by
    rw [f6.regs, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide),
      r1.other _ (by decide), h12]
  have k5 : u5.readReg64 (.gpr 12#5) = kind := by rw [← f6.regs]; exact k12
  have l6 := f6.mem ▸ r5.mem ▸ r4.mem ▸ r3.mem ▸ r2.mem ▸ r1.mem ▸ lv
  have pre := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  unfold tr20 G20
  by_cases h9k : kind = 9#64
  · rw [if_pos h9k, if_pos h9k]
    obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (d := 468) c6 f6.pc (by decide) i288 (by decide)
      (by rw [cond_eq f6.pstate k5, h9k]; rfl)
    obtain ⟨f, w, out⟩ := b40 c7 j7.pc perm (j7.mem ▸ l6) (by rw [j7.regs, st9]) (ok.len h9k)
    exact ⟨f, (pre.trans s7).walk w, out⟩
  rw [if_neg h9k, if_neg h9k]
  obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next c6 f6.pc (by decide) i288
    (by rw [cond_eq f6.pstate k5]; exact decide_eq_false h9k)
  obtain ⟨u8, s8, c8, r8⟩ := step_movz c7 j7.pc (by decide) i292 rfl (by decide)
  obtain ⟨u9, s9, c9, f9⟩ := step_cmpi c8 r8.pc (by decide) i296
  have k8 : u8.readReg64 (.gpr 12#5) = kind := by rw [r8.other _ (by decide), j7.regs, k12]
  have p9 : u9.readReg64 (.gpr 9#5) = BB + s.mem.read64 (R + 0#64) := by
    rw [f9.regs, r8.other _ (by decide), j7.regs, st9]
  have p14 : u9.readReg64 (.gpr 14#5) = s.mem.read64 (R + 8#64) := by
    rw [f9.regs, r8.other _ (by decide), j7.regs, st14]
  have p16 : u9.readReg64 (.gpr 16#5) = 1#64 := by rw [f9.regs, r8.val]; rfl
  have l9 := f9.mem ▸ r8.mem ▸ j7.mem ▸ l6
  have pre9 := pre.trans (s7.trans (s8.trans s9))
  by_cases h4k : kind = 4#64
  · rw [if_pos h4k, if_pos h4k]
    obtain ⟨u10, s10, c10, j10⟩ := step_bcond_next c9 f9.pc (by decide) i300
      (by rw [cond_ne f9.pstate k8, h4k]; rfl)
    obtain ⟨u11, s11, c11, p11, g11, -, l11⟩ := step_st (k := 7) c10 j10.pc (by decide) i304 (x3_of c10) rfl
      (by decide) perm (j10.mem ▸ l9)
    obtain ⟨u12, s12, c12, p12, g12, -, l12⟩ := step_st (k := 6) c11 p11 (by decide) i308 (x3_of c11) rfl
      (by decide) perm l11
    obtain ⟨u13, s13, c13, r13⟩ := step_mov c12 p12 (by decide) i312 rfl (by decide)
    obtain ⟨u14, s14, c14, j14⟩ := step_b (d := 576) c13 r13.pc (by decide) i316 (by decide)
    rw [j10.regs, p14, g11, j10.regs, p16] at l12
    obtain ⟨f, w, out⟩ := b50 c14 j14.pc perm (j14.mem ▸ r13.mem ▸ l12)
      (by rw [j14.regs, r13.other _ (by decide), g12, g11, j10.regs, p9])
      (by rw [j14.regs, r13.val, g12, g11, j10.regs, p14])
    exact ⟨f, (pre9.trans (s10.trans (s11.trans (s12.trans (s13.trans s14))))).walk w, out⟩
  rw [if_neg h4k, if_neg h4k]
  obtain ⟨u10, s10, c10, j10⟩ := step_bcond_taken (d := 320) c9 f9.pc (by decide) i300 (by decide)
    (by rw [cond_ne f9.pstate k8]; simp only [Bool.not_eq_true']; exact decide_eq_false h4k)
  obtain ⟨u11, s11, c11, f11⟩ := step_cmpi c10 j10.pc (by decide) i320
  have k10 : u10.readReg64 (.gpr 12#5) = kind := by rw [j10.regs, f9.regs, k8]
  have q9 : u11.readReg64 (.gpr 9#5) = BB + s.mem.read64 (R + 0#64) := by rw [f11.regs, j10.regs, p9]
  have q14 : u11.readReg64 (.gpr 14#5) = s.mem.read64 (R + 8#64) := by rw [f11.regs, j10.regs, p14]
  have q16 : u11.readReg64 (.gpr 16#5) = 1#64 := by rw [f11.regs, j10.regs, p16]
  have l11 := f11.mem ▸ j10.mem ▸ l9
  have pre11 := pre9.trans (s10.trans s11)
  by_cases h6k : kind = 6#64
  · rw [if_pos h6k, if_pos h6k]
    obtain ⟨u12, s12, c12, j12⟩ := step_bcond_next c11 f11.pc (by decide) i324
      (by rw [cond_ne f11.pstate k10, h6k]; rfl)
    obtain ⟨u13, s13, c13, p13, g13, -, l13⟩ := step_st (k := 7) c12 j12.pc (by decide) i328 (x3_of c12) rfl
      (by decide) perm (j12.mem ▸ l11)
    obtain ⟨u14, s14, c14, p14', g14, -, l14⟩ := step_st (k := 6) c13 p13 (by decide) i332 (x3_of c13) rfl
      (by decide) perm l13
    obtain ⟨u15, s15, c15, r15⟩ := step_addi c14 p14' (by decide) i336 rfl (by decide)
    obtain ⟨u16, s16, c16, r16⟩ := step_lsr c15 r15.pc (by decide) i340 (by decide) rfl (by decide)
    obtain ⟨u17, s17, c17, j17⟩ := step_b (d := 576) c16 r16.pc (by decide) i344 (by decide)
    rw [j12.regs, q14, g13, j12.regs, q16] at l14
    obtain ⟨f, w, out⟩ := b50 c17 j17.pc perm (j17.mem ▸ r16.mem ▸ r15.mem ▸ l14)
      (by rw [j17.regs, r16.other _ (by decide), r15.other _ (by decide), g14, g13, j12.regs, q9])
      (by rw [j17.regs, r16.val, r15.val, g14, g13, j12.regs, q14])
    exact ⟨f, (pre11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans s17)))))).walk w, out⟩
  rw [if_neg h6k, if_neg h6k]
  obtain ⟨u12, s12, c12, j12⟩ := step_bcond_taken (d := 348) c11 f11.pc (by decide) i324 (by decide)
    (by rw [cond_ne f11.pstate k10]; simp only [Bool.not_eq_true']; exact decide_eq_false h6k)
  obtain ⟨u13, s13, c13, f13⟩ := step_cmpi c12 j12.pc (by decide) i348
  have k12' : u12.readReg64 (.gpr 12#5) = kind := by rw [j12.regs, f11.regs, k10]
  have l13 := f13.mem ▸ j12.mem ▸ l11
  have pre13 := pre11.trans (s12.trans s13)
  by_cases h8k : kind = 8#64
  · rw [if_pos h8k, if_pos h8k]
    obtain ⟨u14, s14, c14, j14⟩ := step_bcond_next c13 f13.pc (by decide) i352
      (by rw [cond_ne f13.pstate k12', h8k]; rfl)
    obtain ⟨u15, s15, c15, p15, g15, -, l15⟩ := step_st (k := 7) c14 j14.pc (by decide) i356 (x3_of c14) rfl
      (by decide) perm (j14.mem ▸ l13)
    obtain ⟨u16, s16, c16, p16', g16, -, l16⟩ := step_st (k := 6) c15 p15 (by decide) i360 (x3_of c15) rfl
      (by decide) perm l15
    rw [j14.regs, f13.regs, j12.regs, q14, g15, j14.regs, f13.regs, j12.regs, q16] at l16
    obtain ⟨f, w, out⟩ := b23 c16 p16' perm l16
      (by rw [g16, g15, j14.regs, f13.regs, j12.regs, q9])
      (by rw [g16, g15, j14.regs, f13.regs, j12.regs, q14]) (ok.el h9k h4k h6k)
    exact ⟨f, (pre13.trans (s14.trans (s15.trans s16))).walk w, out⟩
  rw [if_neg h8k, if_neg h8k]
  obtain ⟨u14, s14, c14, j14⟩ := step_bcond_taken (d := 364) c13 f13.pc (by decide) i352 (by decide)
    (by rw [cond_ne f13.pstate k12']; simp only [Bool.not_eq_true']; exact decide_eq_false h8k)
  obtain ⟨f, w, out⟩ := b23 c14 j14.pc perm (j14.mem ▸ l13)
    (by rw [j14.regs, f13.regs, j12.regs, q9]) (by rw [j14.regs, f13.regs, j12.regs, q14]) (ok.el h9k h4k h6k)
  exact ⟨f, (pre13.trans s14).walk w, out⟩

end Ssz.ARM64.ssz_value_level
