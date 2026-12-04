import SszProofs.ARM64.ssz_value_level.Lv

/-!
The end blocks of `ssz_value_level`, each up to the RET: label 90 (status 0),
label 50 (packed bytes), label 40 (a container: its fields, or for a progressive
container the layout positions), label 32 (fixed-size elements) and label 35
(variable-size elements). Each gives the call from its
first word (`Walk`), its events in closed form, and the `Level` fields after it.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The registers `ssz_value_level` keeps up to its last two words: all but X9 to X17. -/
def frz (n : Nat) : Bool := n < 9 || 17 < n

/-- The registers `ssz_value_level` never writes: all but X0 and X9 to X17. -/
def frzR (n : Nat) : Bool := n != 0 && frz n

/-- The `Level` argument. -/
abbrev Lv (s : State) : BitVec 64 := s.readReg64 (.gpr 3#5)

abbrev VC (base sha : BitVec 64) (s t : State) : Prop := Ctx base sha s frz (WL (Lv s)) t

/-- The 80 bytes the call writes are writable. -/
def LvPerm (s : State) : Prop := ∀ p, Within (Lv s) 80 p → s.mem.canWrite p 1 = true

/-- The state at return, with the ten `Level` fields `G`. -/
structure VOut (base sha : BitVec 64) (s f : State) (G : Nat → BitVec 64) : Prop where
  ctx : Ctx base sha s frzR (WL (Lv s)) f
  pc : f.pc = s.readReg64 (.gpr 30#5)
  x0 : f.readReg64 (.gpr 0#5) = 0#64
  lv : LvHolds f.mem (Lv s) G

abbrev upd := @Function.update Nat (fun _ => BitVec 64) _

variable {base sha : BitVec 64} {s : State}

theorem x3_of {t : State} (c : VC base sha s t) : t.readReg64 (.gpr 3#5) = Lv s := c.regs 3#5 rfl

/-! ## Label 90 -/

def tr90 (base S : BitVec 64) : List Event := [pev base 604 S, pev base 608 S]

theorem b90 {t : State} {G : Nat → BitVec 64} (c : VC base sha s t) (pc : t.pc = base + BitVec.ofNat 64 604)
    (lv : LvHolds t.mem (Lv s) G) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr90 base s.sp) ∧ VOut base sha s f G := by
  have c' : Ctx base sha s frzR (WL (Lv s)) t := c.weaken (fun n h => by simp [frzR] at h; exact h.2)
  obtain ⟨u, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c' pc (by decide) i604 rfl (by decide)
  have w := walk_ret c1 r1.pc (by decide) i608 rfl
  refine ⟨_, s1.walk w, ⟨c1.regsOnly rfl rfl rfl (fun _ _ => rfl), rfl, ?_, ?_⟩⟩
  · rw [setPC_read, r1.val]; rfl
  · rw [setPC_mem, r1.mem]; exact lv

/-! ## Label 50: packed bytes at X9, length X13 -/

def tr50 (base S L : BitVec 64) : List Event :=
  [pev base 576 S, aev base 580 S true (L + 0#64), aev base 584 S true (L + 16#64),
    aev base 588 S true (L + 24#64), pev base 592 S, pev base 596 S, aev base 600 S true (L + 8#64)] ++
    tr90 base S

def G50 (G : Nat → BitVec 64) (A N : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd G 0 0#64) 2 A) 3 N) 1 ((N + 31#64) >>> 5)

theorem b50 {t : State} {G : Nat → BitVec 64} {A N : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 576) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h13 : t.readReg64 (.gpr 13#5) = N) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr50 base s.sp (Lv s)) ∧ VOut base sha s f (G50 G A N) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i576 rfl (by decide)
  obtain ⟨u2, s2, c2, p2, g2, -, l2⟩ := step_st (k := 0) c1 r1.pc (by decide) i580 (x3_of c1) rfl (by decide) perm
    (r1.mem ▸ lv)
  obtain ⟨u3, s3, c3, p3, g3, -, l3⟩ := step_st (k := 2) c2 p2 (by decide) i584 (x3_of c2) rfl (by decide) perm l2
  obtain ⟨u4, s4, c4, p4, g4, -, l4⟩ := step_st (k := 3) c3 p3 (by decide) i588 (x3_of c3) rfl (by decide) perm l3
  obtain ⟨u5, s5, c5, r5⟩ := step_addi c4 p4 (by decide) i592 rfl (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_lsr c5 r5.pc (by decide) i596 (by decide) rfl (by decide)
  obtain ⟨u7, s7, c7, p7, g7, -, l7⟩ := step_st (k := 1) c6 r6.pc (by decide) i600 (x3_of c6) rfl (by decide)
    perm (r6.mem ▸ r5.mem ▸ l4)
  obtain ⟨f, w, out⟩ := b90 c7 p7 l7
  have e16 : u1.readReg64 (.gpr 16#5) = 0#64 := by rw [r1.val]; rfl
  have e9 : u2.readReg64 (.gpr 9#5) = A := by rw [g2, r1.other _ (by decide), h9]
  have e13 : u3.readReg64 (.gpr 13#5) = N := by rw [g3, g2, r1.other _ (by decide), h13]
  have e16' : u6.readReg64 (.gpr 16#5) = (N + 31#64) >>> 5 := by
    rw [r6.val, r5.val, g4, g3, g2, r1.other _ (by decide), h13]; rfl
  rw [e16, e9, e13, e16'] at out
  exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))).walk w, out⟩

/-! ## Label 40: the container value at X9 of the node at X1 -/

/-- The all-ones `chunks` of a progressive type (`SSZ_CHUNKS_SPINE`). -/
abbrev spineCh : BitVec 64 := 0xffffffffffffffff#64

/-- The address of the last field record's `flags` of the node `N` of `C`: the fields table `fb`,
the node's `element` `el` and `length` `len`. -/
abbrev spineFA (fb el len : BitVec 64) : BitVec 64 := fb + ((el + len - (1#12).zeroExtend 64) <<< 5) + 24#64

/-- The events of label 40 for a container whose `chunks` is `Ch`. -/
def tr40 (base S L N C Ch FA : BitVec 64) : List Event :=
  aev base 468 S false (N + 56#64) :: pev base 472 S :: pev base 476 S ::
  (if Ch = spineCh then
    [pev base 508 S, aev base 512 S true (L + 0#64), aev base 516 S false (N + 16#64),
      aev base 520 S false (N + 8#64), pev base 524 S, pev base 528 S, aev base 532 S false (C + 8#64),
      pev base 536 S, aev base 540 S false FA, pev base 544 S, pev base 548 S, aev base 552 S true (L + 8#64),
      aev base 556 S true (L + 16#64), aev base 560 S true (L + 24#64), pev base 564 S,
      aev base 568 S true (L + 48#64), pev base 572 S] ++ tr90 base S
  else
    [pev base 480 S, aev base 484 S true (L + 0#64), aev base 488 S false (N + 8#64),
      aev base 492 S true (L + 8#64), aev base 496 S true (L + 16#64), aev base 500 S true (L + 24#64),
      pev base 504 S] ++ tr90 base S)

/-- The `Level` fields after label 40: `A` the value address, `N` the node, `len` its `length`,
`Ch` its `chunks` and `fl` the `flags` of its last field record. -/
def G40 (G : Nat → BitVec 64) (A N len Ch fl : BitVec 64) : Nat → BitVec 64 :=
  if Ch = spineCh then upd (upd (upd (upd (upd G 0 4#64) 1 ((fl >>> 8) + (1#12).zeroExtend 64) ) 2 N) 3 A) 6 2#64
  else upd (upd (upd (upd G 0 3#64) 1 len) 2 N) 3 A

/-- The reads of label 40. -/
structure Ok40 (s : State) : Prop where
  ch : RdOk s (WL (Lv s)) (s.readReg64 (.gpr 1#5) + 56#64)
  len : RdOk s (WL (Lv s)) (s.readReg64 (.gpr 1#5) + 8#64)
  spine : s.mem.read64 (s.readReg64 (.gpr 1#5) + 56#64) = spineCh →
    RdOk s (WL (Lv s)) (s.readReg64 (.gpr 1#5) + 16#64) ∧ RdOk s (WL (Lv s)) (s.readReg64 (.gpr 0#5) + 8#64) ∧
    RdOk s (WL (Lv s)) (spineFA (s.mem.read64 (s.readReg64 (.gpr 0#5) + 8#64))
      (s.mem.read64 (s.readReg64 (.gpr 1#5) + 16#64)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64)))

/-- The `flags` of the last field record of the node. -/
abbrev spineFl (s : State) : BitVec 64 :=
  s.mem.read64 (spineFA (s.mem.read64 (s.readReg64 (.gpr 0#5) + 8#64))
    (s.mem.read64 (s.readReg64 (.gpr 1#5) + 16#64)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64)))

theorem b40 {t : State} {G : Nat → BitVec 64} {A : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 468) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (ok : Ok40 s) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f
        (tr40 base s.sp (Lv s) (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 0#5))
          (s.mem.read64 (s.readReg64 (.gpr 1#5) + 56#64))
          (spineFA (s.mem.read64 (s.readReg64 (.gpr 0#5) + 8#64)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 16#64))
            (s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64)))) ∧
      VOut base sha s f (G40 G A (s.readReg64 (.gpr 1#5)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64))
        (s.mem.read64 (s.readReg64 (.gpr 1#5) + 56#64)) (spineFl s)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i468 rfl (by decide)
    (c.regs 1#5 rfl) ok.ch
  obtain ⟨u2, s2, c2, f2⟩ := step_cmni c1 r1.pc (by decide) i472
  have l2 := f2.mem ▸ r1.mem ▸ lv
  have e9 : u2.readReg64 (.gpr 9#5) = A := by rw [f2.regs, r1.other _ (by decide), h9]
  have eq2 : ConditionHolds .EQ u2.pstate = decide (s.mem.read64 (s.readReg64 (.gpr 1#5) + 56#64) = spineCh) := by
    rw [f2.pstate, r1.val, eq_cmn1]
  unfold tr40 G40
  by_cases hs : s.mem.read64 (s.readReg64 (.gpr 1#5) + 56#64) = spineCh
  · rw [if_pos hs, if_pos hs]
    obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (d := 508) c2 f2.pc (by decide) i476 (by decide)
      (by rw [eq2]; exact decide_eq_true hs)
    obtain ⟨hn16, hc8, hfl⟩ := ok.spine hs
    obtain ⟨u4, s4, c4, r4⟩ := step_movz c3 j3.pc (by decide) i508 rfl (by decide)
    obtain ⟨u5, s5, c5, p5, g5, -, l5⟩ := step_st (k := 0) c4 r4.pc (by decide) i512 (x3_of c4) rfl (by decide) perm
      (r4.mem ▸ j3.mem ▸ l2)
    obtain ⟨u6, s6, c6, r6⟩ := step_ld c5 p5 (by decide) i516 rfl (by decide) (c5.regs 1#5 rfl) hn16
    obtain ⟨u7, s7, c7, r7⟩ := step_ld c6 r6.pc (by decide) i520 rfl (by decide) (c6.regs 1#5 rfl) ok.len
    obtain ⟨u8, s8, c8, r8⟩ := step_addr c7 r7.pc (by decide) i524 rfl (by decide)
    obtain ⟨u9, s9, c9, r9⟩ := step_subi c8 r8.pc (by decide) i528 rfl (by decide)
    obtain ⟨u10, s10, c10, r10⟩ := step_ld c9 r9.pc (by decide) i532 rfl (by decide) (c9.regs 0#5 rfl) hc8
    obtain ⟨u11, s11, c11, r11⟩ := step_addl c10 r10.pc (by decide) i536 (by decide) rfl (by decide)
    have a11 : u11.readReg64 (.gpr 16#5) = s.mem.read64 (s.readReg64 (.gpr 0#5) + 8#64) +
        ((s.mem.read64 (s.readReg64 (.gpr 1#5) + 16#64) + s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64) -
          (1#12).zeroExtend 64) <<< 5) := by
      rw [r11.val, r10.val, r10.other _ (by decide), r9.val, r8.val, r7.val, r7.other _ (by decide), r6.val]
    obtain ⟨u12, s12, c12, r12⟩ := step_ld c11 r11.pc (by decide) i540 rfl (by decide) a11 hfl
    obtain ⟨u13, s13, c13, r13⟩ := step_lsr c12 r12.pc (by decide) i544 (by decide) rfl (by decide)
    obtain ⟨u14, s14, c14, r14⟩ := step_addi c13 r13.pc (by decide) i548 rfl (by decide)
    have l14 : LvHolds u14.mem (Lv s) (Function.update G 0 (u4.readReg64 (.gpr 16#5))) := by
      rw [r14.mem, r13.mem, r12.mem, r11.mem, r10.mem, r9.mem, r8.mem, r7.mem, r6.mem]; exact l5
    obtain ⟨u15, s15, c15, p15, g15, -, l15⟩ := step_st (k := 1) c14 r14.pc (by decide) i552 (x3_of c14) rfl
      (by decide) perm l14
    obtain ⟨u16, s16, c16, p16, g16, -, l16⟩ := step_st (k := 2) c15 p15 (by decide) i556 (x3_of c15) rfl
      (by decide) perm l15
    obtain ⟨u17, s17, c17, p17, g17, -, l17⟩ := step_st (k := 3) c16 p16 (by decide) i560 (x3_of c16) rfl
      (by decide) perm l16
    obtain ⟨u18, s18, c18, r18⟩ := step_movz c17 p17 (by decide) i564 rfl (by decide)
    obtain ⟨u19, s19, c19, p19, g19, -, l19⟩ := step_st (k := 6) c18 r18.pc (by decide) i568 (x3_of c18) rfl
      (by decide) perm (r18.mem ▸ l17)
    obtain ⟨u20, s20, c20, j20⟩ := step_b (d := 604) c19 p19 (by decide) i572 (by decide)
    obtain ⟨f, w, out⟩ := b90 c20 j20.pc (j20.mem ▸ l19)
    have v_a : u4.readReg64 (.gpr 16#5) = 4#64 := by rw [r4.val]; rfl
    have v_b : u14.readReg64 (.gpr 16#5) = (spineFl s >>> 8) + (1#12).zeroExtend 64 := by
      rw [r14.val, r13.val, r12.val]
    have v_c : u15.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := c15.regs 1#5 rfl
    have v_d : u16.readReg64 (.gpr 9#5) = A := by
      rw [g16, g15, r14.other _ (by decide), r13.other _ (by decide), r12.other _ (by decide),
        r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
        r7.other _ (by decide), r6.other _ (by decide), g5, r4.other _ (by decide), j3.regs, e9]
    have v_e : u18.readReg64 (.gpr 16#5) = 2#64 := by rw [r18.val]; rfl
    rw [v_a, v_b, v_c, v_d, v_e] at out
    exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans
      (s19.trans s20))))))))))))))))))).walk w, out⟩
  · rw [if_neg hs, if_neg hs]
    obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next c2 f2.pc (by decide) i476
      (by rw [eq2]; exact decide_eq_false hs)
    obtain ⟨u4, s4, c4, r4⟩ := step_movz c3 j3.pc (by decide) i480 rfl (by decide)
    obtain ⟨u5, s5, c5, p5, g5, -, l5⟩ := step_st (k := 0) c4 r4.pc (by decide) i484 (x3_of c4) rfl (by decide) perm
      (r4.mem ▸ j3.mem ▸ l2)
    obtain ⟨u6, s6, c6, r6⟩ := step_ld c5 p5 (by decide) i488 rfl (by decide) (c5.regs 1#5 rfl) ok.len
    obtain ⟨u7, s7, c7, p7, g7, -, l7⟩ := step_st (k := 1) c6 r6.pc (by decide) i492 (x3_of c6) rfl (by decide) perm
      (r6.mem ▸ l5)
    obtain ⟨u8, s8, c8, p8, g8, -, l8⟩ := step_st (k := 2) c7 p7 (by decide) i496 (x3_of c7) rfl (by decide) perm l7
    obtain ⟨u9, s9, c9, p9, g9, -, l9⟩ := step_st (k := 3) c8 p8 (by decide) i500 (x3_of c8) rfl (by decide) perm l8
    obtain ⟨u10, s10, c10, j10⟩ := step_b (d := 604) c9 p9 (by decide) i504 (by decide)
    obtain ⟨f, w, out⟩ := b90 c10 j10.pc (j10.mem ▸ l9)
    have v_a : u4.readReg64 (.gpr 16#5) = 3#64 := by rw [r4.val]; rfl
    have v_c : u7.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := c7.regs 1#5 rfl
    have v_d : u8.readReg64 (.gpr 9#5) = A := by
      rw [g8, g7, r6.other _ (by decide), g5, r4.other _ (by decide), j3.regs, e9]
    rw [v_a, r6.val, v_c, v_d] at out
    exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      s10))))))))).walk w, out⟩

/-! ## Label 32: fixed-size elements of the node at X15 from X9, count X14 -/

def tr32 (base S L E : BitVec 64) : List Event :=
  [pev base 408 S, aev base 412 S true (L + 0#64), aev base 416 S true (L + 8#64),
    aev base 420 S true (L + 16#64), aev base 424 S true (L + 24#64), aev base 428 S false (E + 32#64),
    aev base 432 S true (L + 32#64), pev base 436 S] ++ tr90 base S

def G32 (G : Nat → BitVec 64) (A Cn E ms : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd (upd G 0 1#64) 1 Cn) 2 E) 3 A) 4 ms

theorem b32 {t : State} {G : Nat → BitVec 64} {A Cn E : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 408) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h14 : t.readReg64 (.gpr 14#5) = Cn) (h15 : t.readReg64 (.gpr 15#5) = E)
    (ok : RdOk s (WL (Lv s)) (E + 32#64)) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr32 base s.sp (Lv s) E) ∧
      VOut base sha s f (G32 G A Cn E (s.mem.read64 (E + 32#64))) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i408 rfl (by decide)
  obtain ⟨u2, s2, c2, p2, g2, -, l2⟩ := step_st (k := 0) c1 r1.pc (by decide) i412 (x3_of c1) rfl (by decide) perm
    (r1.mem ▸ lv)
  obtain ⟨u3, s3, c3, p3, g3, -, l3⟩ := step_st (k := 1) c2 p2 (by decide) i416 (x3_of c2) rfl (by decide) perm l2
  obtain ⟨u4, s4, c4, p4, g4, -, l4⟩ := step_st (k := 2) c3 p3 (by decide) i420 (x3_of c3) rfl (by decide) perm l3
  obtain ⟨u5, s5, c5, p5, g5, -, l5⟩ := step_st (k := 3) c4 p4 (by decide) i424 (x3_of c4) rfl (by decide) perm l4
  have e15 : u5.readReg64 (.gpr 15#5) = E := by rw [g5, g4, g3, g2, r1.other _ (by decide), h15]
  obtain ⟨u6, s6, c6, r6⟩ := step_ld c5 p5 (by decide) i428 rfl (by decide) e15 ok
  obtain ⟨u7, s7, c7, p7, g7, -, l7⟩ := step_st (k := 4) c6 r6.pc (by decide) i432 (x3_of c6) rfl (by decide) perm
    (r6.mem ▸ l5)
  obtain ⟨u8, s8, c8, j8⟩ := step_b (d := 604) c7 p7 (by decide) i436 (by decide)
  obtain ⟨f, w, out⟩ := b90 c8 j8.pc (j8.mem ▸ l7)
  have e16 : u1.readReg64 (.gpr 16#5) = 1#64 := by rw [r1.val]; rfl
  have e14 : u2.readReg64 (.gpr 14#5) = Cn := by rw [g2, r1.other _ (by decide), h14]
  have e15' : u3.readReg64 (.gpr 15#5) = E := by rw [g3, g2, r1.other _ (by decide), h15]
  have e9 : u4.readReg64 (.gpr 9#5) = A := by rw [g4, g3, g2, r1.other _ (by decide), h9]
  rw [e16, e14, e15', e9, r6.val] at out
  exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))).walk w, out⟩

/-! ## Label 35: variable-size elements of the node at X15 from X9, count X14 -/

def tr35 (base S L : BitVec 64) : List Event :=
  [pev base 440 S, aev base 444 S true (L + 0#64), aev base 448 S true (L + 8#64),
    aev base 452 S true (L + 16#64), aev base 456 S true (L + 24#64), aev base 460 S true (L + 72#64),
    pev base 464 S] ++ tr90 base S

def G35 (G : Nat → BitVec 64) (A Cn E : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd (upd G 0 2#64) 1 Cn) 2 E) 3 A) 9 A

theorem b35 {t : State} {G : Nat → BitVec 64} {A Cn E : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 440) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h14 : t.readReg64 (.gpr 14#5) = Cn) (h15 : t.readReg64 (.gpr 15#5) = E) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr35 base s.sp (Lv s)) ∧ VOut base sha s f (G35 G A Cn E) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i440 rfl (by decide)
  obtain ⟨u2, s2, c2, p2, g2, -, l2⟩ := step_st (k := 0) c1 r1.pc (by decide) i444 (x3_of c1) rfl (by decide) perm
    (r1.mem ▸ lv)
  obtain ⟨u3, s3, c3, p3, g3, -, l3⟩ := step_st (k := 1) c2 p2 (by decide) i448 (x3_of c2) rfl (by decide) perm l2
  obtain ⟨u4, s4, c4, p4, g4, -, l4⟩ := step_st (k := 2) c3 p3 (by decide) i452 (x3_of c3) rfl (by decide) perm l3
  obtain ⟨u5, s5, c5, p5, g5, -, l5⟩ := step_st (k := 3) c4 p4 (by decide) i456 (x3_of c4) rfl (by decide) perm l4
  obtain ⟨u6, s6, c6, p6, g6, -, l6⟩ := step_st (k := 9) c5 p5 (by decide) i460 (x3_of c5) rfl (by decide) perm l5
  obtain ⟨u7, s7, c7, j7⟩ := step_b (d := 604) c6 p6 (by decide) i464 (by decide)
  obtain ⟨f, w, out⟩ := b90 c7 j7.pc (j7.mem ▸ l6)
  have e16 : u1.readReg64 (.gpr 16#5) = 2#64 := by rw [r1.val]; rfl
  have e14 : u2.readReg64 (.gpr 14#5) = Cn := by rw [g2, r1.other _ (by decide), h14]
  have e15 : u3.readReg64 (.gpr 15#5) = E := by rw [g3, g2, r1.other _ (by decide), h15]
  have e9 : u4.readReg64 (.gpr 9#5) = A := by rw [g4, g3, g2, r1.other _ (by decide), h9]
  have e9' : u5.readReg64 (.gpr 9#5) = A := by rw [g5, e9]
  rw [e16, e14, e15, e9, e9'] at out
  exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))).walk w, out⟩

end Ssz.ARM64.ssz_value_level
