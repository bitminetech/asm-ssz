import SszProofs.ARM64.ssz_value_level.Ends

/-!
Labels 30 and 23 of `ssz_value_level`: the elements of the node at X15 from X9
with count X14 (label 30 goes to label 35, 50 or 32 by the element's
`ssz_size` and kind), and label 23, which finds that node with `NODE` from the
`element` field of the node at X1 and falls into label 30.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut subFlags flags_z flags_c)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem hi_iff (a b : BitVec 64) : ConditionHolds .HI (subFlags a b) = decide (b.toNat < a.toNat) := by
  have hz := flags_z a b
  have hc := flags_c a b
  simp only [ConditionHolds, hz, hc]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : b.toNat ≤ a.toNat
    · simp [h, h2]; omega
    · simp [h, h2]; omega

theorem eq_iff (a b : BitVec 64) : ConditionHolds .EQ (subFlags a b) = decide (a = b) := by
  simp only [ConditionHolds, flags_z]

theorem ne_iff (a b : BitVec 64) : ConditionHolds .NE (subFlags a b) = !decide (a = b) := by
  simp only [ConditionHolds, flags_z]

variable {base sha : BitVec 64} {s : State}

/-! ## Label 30 -/

def tr30 (base S L E esz ekd : BitVec 64) : List Event :=
  aev base 5084 S false (E + 24#64) :: pev base 5088 S ::
  (if esz = 0#64 then tr35 base S L
   else aev base 5092 S false (E + 0#64) :: pev base 5096 S :: pev base 5100 S ::
     (if ekd.toNat ≤ 2 then [pev base 5104 S, pev base 5108 S] ++ tr50 base S L else tr32 base S L E))

def G30 (G : Nat → BitVec 64) (A Cn E esz ekd ems : BitVec 64) : Nat → BitVec 64 :=
  if esz = 0#64 then G35 G A Cn E else if ekd.toNat ≤ 2 then G50 G A (Cn * esz) else G32 G A Cn E ems

/-- The reads of label 30 for the element node at `E`. -/
structure Ok30 (s : State) (E : BitVec 64) : Prop where
  sz : RdOk s (WL (Lv s)) (E + 24#64)
  kd : s.mem.read64 (E + 24#64) ≠ 0#64 → RdOk s (WL (Lv s)) (E + 0#64)
  ms : s.mem.read64 (E + 24#64) ≠ 0#64 → 2 < (s.mem.read64 (E + 0#64)).toNat → RdOk s (WL (Lv s)) (E + 32#64)

theorem b30 {t : State} {G : Nat → BitVec 64} {A Cn E : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 5084) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h14 : t.readReg64 (.gpr 14#5) = Cn) (h15 : t.readReg64 (.gpr 15#5) = E)
    (ok : Ok30 s E) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f
        (tr30 base s.sp (Lv s) E (s.mem.read64 (E + 24#64)) (s.mem.read64 (E + 0#64))) ∧
      VOut base sha s f (G30 G A Cn E (s.mem.read64 (E + 24#64)) (s.mem.read64 (E + 0#64))
        (s.mem.read64 (E + 32#64))) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i5084 rfl (by decide) h15 ok.sz
  have l1 := r1.mem ▸ lv
  have a9 : u1.readReg64 (.gpr 9#5) = A := by rw [r1.other _ (by decide), h9]
  have a14 : u1.readReg64 (.gpr 14#5) = Cn := by rw [r1.other _ (by decide), h14]
  have a15 : u1.readReg64 (.gpr 15#5) = E := by rw [r1.other _ (by decide), h15]
  unfold tr30 G30
  by_cases hz : s.mem.read64 (E + 24#64) = 0#64
  · rw [if_pos hz, if_pos hz]
    obtain ⟨u2, s2, c2, j2⟩ := step_cbz_taken (d := 5144) c1 r1.pc (by decide) i5088 (by decide)
      (by rw [r1.val]; exact hz)
    obtain ⟨f, w, out⟩ := b35 c2 j2.pc perm (j2.mem ▸ l1) (by rw [j2.regs, a9]) (by rw [j2.regs, a14])
      (by rw [j2.regs, a15])
    exact ⟨f, (s1.trans s2).walk w, out⟩
  · rw [if_neg hz, if_neg hz]
    obtain ⟨u2, s2, c2, j2⟩ := step_cbz_next c1 r1.pc (by decide) i5088 (by rw [r1.val]; exact hz)
    obtain ⟨u3, s3, c3, r3⟩ := step_ld c2 j2.pc (by decide) i5092 rfl (by decide)
      (by rw [j2.regs, a15]) (ok.kd hz)
    obtain ⟨u4, s4, c4, f4⟩ := step_cmpi c3 r3.pc (by decide) i5096
    have k4 : ConditionHolds .HI u4.pstate = decide (2 < (s.mem.read64 (E + 0#64)).toNat) := by
      rw [f4.pstate, hi_iff, r3.val]; rfl
    have b9 : u4.readReg64 (.gpr 9#5) = A := by rw [f4.regs, r3.other _ (by decide), j2.regs, a9]
    have b14 : u4.readReg64 (.gpr 14#5) = Cn := by rw [f4.regs, r3.other _ (by decide), j2.regs, a14]
    have b15 : u4.readReg64 (.gpr 15#5) = E := by rw [f4.regs, r3.other _ (by decide), j2.regs, a15]
    have b13 : u4.readReg64 (.gpr 13#5) = s.mem.read64 (E + 24#64) := by
      rw [f4.regs, r3.other _ (by decide), j2.regs, r1.val]
    have l4 := f4.mem ▸ r3.mem ▸ j2.mem ▸ l1
    by_cases hk : (s.mem.read64 (E + 0#64)).toNat ≤ 2
    · rw [if_pos hk, if_pos hk]
      obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next c4 f4.pc (by decide) i5100
        (by rw [k4]; simp only [decide_eq_false_iff_not]; omega)
      obtain ⟨u6, s6, c6, r6⟩ := step_madd c5 j5.pc (by decide) i5104 rfl (by decide)
      obtain ⟨u7, s7, c7, j7⟩ := step_b (d := 5200) c6 r6.pc (by decide) i5108 (by decide)
      obtain ⟨f, w, out⟩ := b50 c7 j7.pc perm (j7.mem ▸ r6.mem ▸ j5.mem ▸ l4)
        (by rw [j7.regs, r6.other _ (by decide), j5.regs, b9])
        (by rw [j7.regs, r6.val, j5.regs, j5.regs, b14, b13, read_xzr, BitVec.zero_add])
      exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))).walk w, out⟩
    · rw [if_neg hk, if_neg hk]
      obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (d := 5112) c4 f4.pc (by decide) i5100 (by decide)
        (by rw [k4]; simp only [decide_eq_true_eq]; omega)
      obtain ⟨f, w, out⟩ := b32 c5 j5.pc perm (j5.mem ▸ l4) (by rw [j5.regs, b9]) (by rw [j5.regs, b14])
        (by rw [j5.regs, b15]) (ok.ms hz (by omega))
      exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans s5)))).walk w, out⟩

/-! ## Label 23 -/

/-- The address `NODE` computes for the `element` of the node at X1: `ctx.nodes + 72 × element`. -/
def EA (s : State) : BitVec 64 :=
  s.mem.read64 (s.readReg64 (.gpr 0#5) + 0#64) + s.mem.read64 (s.readReg64 (.gpr 1#5) + 16#64) * 72#64

def tr23 (base S L N C E esz ekd : BitVec 64) : List Event :=
  [aev base 5068 S false (N + 16#64), aev base 5072 S false (C + 0#64), pev base 5076 S, pev base 5080 S] ++
    tr30 base S L E esz ekd

/-- The reads of label 23. -/
structure Ok23 (s : State) : Prop where
  el : RdOk s (WL (Lv s)) (s.readReg64 (.gpr 1#5) + 16#64)
  nd : RdOk s (WL (Lv s)) (s.readReg64 (.gpr 0#5) + 0#64)
  e : Ok30 s (EA s)

theorem b23 {t : State} {G : Nat → BitVec 64} {A Cn : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 5068) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h14 : t.readReg64 (.gpr 14#5) = Cn) (ok : Ok23 s) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f
        (tr23 base s.sp (Lv s) (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 0#5)) (EA s)
          (s.mem.read64 (EA s + 24#64)) (s.mem.read64 (EA s + 0#64))) ∧
      VOut base sha s f (G30 G A Cn (EA s) (s.mem.read64 (EA s + 24#64)) (s.mem.read64 (EA s + 0#64))
        (s.mem.read64 (EA s + 32#64))) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i5068 rfl (by decide)
    (c.regs 1#5 rfl) ok.el
  obtain ⟨u2, s2, c2, r2⟩ := step_ld c1 r1.pc (by decide) i5072 rfl (by decide) (c1.regs 0#5 rfl) ok.nd
  obtain ⟨u3, s3, c3, r3⟩ := step_movz c2 r2.pc (by decide) i5076 rfl (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_madd c3 r3.pc (by decide) i5080 rfl (by decide)
  have e15 : u4.readReg64 (.gpr 15#5) = EA s := by
    rw [r4.val, r3.val, r3.other _ (by decide), r3.other _ (by decide), r2.val, r2.other _ (by decide), r1.val]
    rfl
  obtain ⟨f, w, out⟩ := b30 c4 r4.pc perm (r4.mem ▸ r3.mem ▸ r2.mem ▸ r1.mem ▸ lv)
    (by rw [r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), h9])
    (by rw [r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), h14])
    e15 ok.e
  exact ⟨f, (s1.trans (s2.trans (s3.trans s4))).walk w, out⟩

end Ssz.ARM64.ssz_value_level
