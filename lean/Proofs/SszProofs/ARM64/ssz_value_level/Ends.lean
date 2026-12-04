import SszProofs.ARM64.ssz_value_level.Lv

/-!
The end blocks of `ssz_value_level`, each up to the RET: label 90 (status 0),
label 50 (packed bytes), label 40 (container fields), label 32 (fixed-size
elements) and label 35 (variable-size elements). Each gives the call from its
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

def tr90 (base S : BitVec 64) : List Event := [pev base 5228 S, pev base 5232 S]

theorem b90 {t : State} {G : Nat → BitVec 64} (c : VC base sha s t) (pc : t.pc = base + BitVec.ofNat 64 5228)
    (lv : LvHolds t.mem (Lv s) G) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr90 base s.sp) ∧ VOut base sha s f G := by
  have c' : Ctx base sha s frzR (WL (Lv s)) t := c.weaken (fun n h => by simp [frzR] at h; exact h.2)
  obtain ⟨u, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c' pc (by decide) i5228 rfl (by decide)
  have w := walk_ret c1 r1.pc (by decide) i5232 rfl
  refine ⟨_, s1.walk w, ⟨c1.regsOnly rfl rfl rfl (fun _ _ => rfl), rfl, ?_, ?_⟩⟩
  · rw [setPC_read, r1.val]; rfl
  · rw [setPC_mem, r1.mem]; exact lv

/-! ## Label 50: packed bytes at X9, length X13 -/

def tr50 (base S L : BitVec 64) : List Event :=
  [pev base 5200 S, aev base 5204 S true (L + 0#64), aev base 5208 S true (L + 16#64),
    aev base 5212 S true (L + 24#64), pev base 5216 S, pev base 5220 S, aev base 5224 S true (L + 8#64)] ++
    tr90 base S

def G50 (G : Nat → BitVec 64) (A N : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd G 0 0#64) 2 A) 3 N) 1 ((N + 31#64) >>> 5)

theorem b50 {t : State} {G : Nat → BitVec 64} {A N : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 5200) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h13 : t.readReg64 (.gpr 13#5) = N) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr50 base s.sp (Lv s)) ∧ VOut base sha s f (G50 G A N) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i5200 rfl (by decide)
  obtain ⟨u2, s2, c2, p2, g2, -, l2⟩ := step_st (k := 0) c1 r1.pc (by decide) i5204 (x3_of c1) rfl (by decide) perm
    (r1.mem ▸ lv)
  obtain ⟨u3, s3, c3, p3, g3, -, l3⟩ := step_st (k := 2) c2 p2 (by decide) i5208 (x3_of c2) rfl (by decide) perm l2
  obtain ⟨u4, s4, c4, p4, g4, -, l4⟩ := step_st (k := 3) c3 p3 (by decide) i5212 (x3_of c3) rfl (by decide) perm l3
  obtain ⟨u5, s5, c5, r5⟩ := step_addi c4 p4 (by decide) i5216 rfl (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_lsr c5 r5.pc (by decide) i5220 (by decide) rfl (by decide)
  obtain ⟨u7, s7, c7, p7, g7, -, l7⟩ := step_st (k := 1) c6 r6.pc (by decide) i5224 (x3_of c6) rfl (by decide)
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

def tr40 (base S L N : BitVec 64) : List Event :=
  [pev base 5172 S, aev base 5176 S true (L + 0#64), aev base 5180 S false (N + 8#64),
    aev base 5184 S true (L + 8#64), aev base 5188 S true (L + 16#64), aev base 5192 S true (L + 24#64),
    pev base 5196 S] ++ tr90 base S

def G40 (G : Nat → BitVec 64) (A N len : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd G 0 3#64) 1 len) 2 N) 3 A

theorem b40 {t : State} {G : Nat → BitVec 64} {A : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 5172) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (ok : RdOk s (WL (Lv s)) (s.readReg64 (.gpr 1#5) + 8#64)) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr40 base s.sp (Lv s) (s.readReg64 (.gpr 1#5))) ∧
      VOut base sha s f (G40 G A (s.readReg64 (.gpr 1#5)) (s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64))) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i5172 rfl (by decide)
  obtain ⟨u2, s2, c2, p2, g2, -, l2⟩ := step_st (k := 0) c1 r1.pc (by decide) i5176 (x3_of c1) rfl (by decide) perm
    (r1.mem ▸ lv)
  obtain ⟨u3, s3, c3, r3⟩ := step_ld c2 p2 (by decide) i5180 rfl (by decide) (c2.regs 1#5 rfl) ok
  obtain ⟨u4, s4, c4, p4, g4, -, l4⟩ := step_st (k := 1) c3 r3.pc (by decide) i5184 (x3_of c3) rfl (by decide) perm
    (r3.mem ▸ l2)
  obtain ⟨u5, s5, c5, p5, g5, -, l5⟩ := step_st (k := 2) c4 p4 (by decide) i5188 (x3_of c4) rfl (by decide) perm l4
  obtain ⟨u6, s6, c6, p6, g6, -, l6⟩ := step_st (k := 3) c5 p5 (by decide) i5192 (x3_of c5) rfl (by decide) perm l5
  obtain ⟨u7, s7, c7, j7⟩ := step_b (d := 5228) c6 p6 (by decide) i5196 (by decide)
  obtain ⟨f, w, out⟩ := b90 c7 j7.pc (j7.mem ▸ l6)
  have e16 : u1.readReg64 (.gpr 16#5) = 3#64 := by rw [r1.val]; rfl
  have e1 : u4.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := c4.regs 1#5 rfl
  have e9 : u5.readReg64 (.gpr 9#5) = A := by rw [g5, g4, r3.other _ (by decide), g2, r1.other _ (by decide), h9]
  rw [e16, r3.val, e1, e9] at out
  exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))).walk w, out⟩

/-! ## Label 32: fixed-size elements of the node at X15 from X9, count X14 -/

def tr32 (base S L E : BitVec 64) : List Event :=
  [pev base 5112 S, aev base 5116 S true (L + 0#64), aev base 5120 S true (L + 8#64),
    aev base 5124 S true (L + 16#64), aev base 5128 S true (L + 24#64), aev base 5132 S false (E + 32#64),
    aev base 5136 S true (L + 32#64), pev base 5140 S] ++ tr90 base S

def G32 (G : Nat → BitVec 64) (A Cn E ms : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd (upd G 0 1#64) 1 Cn) 2 E) 3 A) 4 ms

theorem b32 {t : State} {G : Nat → BitVec 64} {A Cn E : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 5112) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h14 : t.readReg64 (.gpr 14#5) = Cn) (h15 : t.readReg64 (.gpr 15#5) = E)
    (ok : RdOk s (WL (Lv s)) (E + 32#64)) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr32 base s.sp (Lv s) E) ∧
      VOut base sha s f (G32 G A Cn E (s.mem.read64 (E + 32#64))) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i5112 rfl (by decide)
  obtain ⟨u2, s2, c2, p2, g2, -, l2⟩ := step_st (k := 0) c1 r1.pc (by decide) i5116 (x3_of c1) rfl (by decide) perm
    (r1.mem ▸ lv)
  obtain ⟨u3, s3, c3, p3, g3, -, l3⟩ := step_st (k := 1) c2 p2 (by decide) i5120 (x3_of c2) rfl (by decide) perm l2
  obtain ⟨u4, s4, c4, p4, g4, -, l4⟩ := step_st (k := 2) c3 p3 (by decide) i5124 (x3_of c3) rfl (by decide) perm l3
  obtain ⟨u5, s5, c5, p5, g5, -, l5⟩ := step_st (k := 3) c4 p4 (by decide) i5128 (x3_of c4) rfl (by decide) perm l4
  have e15 : u5.readReg64 (.gpr 15#5) = E := by rw [g5, g4, g3, g2, r1.other _ (by decide), h15]
  obtain ⟨u6, s6, c6, r6⟩ := step_ld c5 p5 (by decide) i5132 rfl (by decide) e15 ok
  obtain ⟨u7, s7, c7, p7, g7, -, l7⟩ := step_st (k := 4) c6 r6.pc (by decide) i5136 (x3_of c6) rfl (by decide) perm
    (r6.mem ▸ l5)
  obtain ⟨u8, s8, c8, j8⟩ := step_b (d := 5228) c7 p7 (by decide) i5140 (by decide)
  obtain ⟨f, w, out⟩ := b90 c8 j8.pc (j8.mem ▸ l7)
  have e16 : u1.readReg64 (.gpr 16#5) = 1#64 := by rw [r1.val]; rfl
  have e14 : u2.readReg64 (.gpr 14#5) = Cn := by rw [g2, r1.other _ (by decide), h14]
  have e15' : u3.readReg64 (.gpr 15#5) = E := by rw [g3, g2, r1.other _ (by decide), h15]
  have e9 : u4.readReg64 (.gpr 9#5) = A := by rw [g4, g3, g2, r1.other _ (by decide), h9]
  rw [e16, e14, e15', e9, r6.val] at out
  exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))).walk w, out⟩

/-! ## Label 35: variable-size elements of the node at X15 from X9, count X14 -/

def tr35 (base S L : BitVec 64) : List Event :=
  [pev base 5144 S, aev base 5148 S true (L + 0#64), aev base 5152 S true (L + 8#64),
    aev base 5156 S true (L + 16#64), aev base 5160 S true (L + 24#64), aev base 5164 S true (L + 72#64),
    pev base 5168 S] ++ tr90 base S

def G35 (G : Nat → BitVec 64) (A Cn E : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd (upd G 0 2#64) 1 Cn) 2 E) 3 A) 9 A

theorem b35 {t : State} {G : Nat → BitVec 64} {A Cn E : BitVec 64} (c : VC base sha s t)
    (pc : t.pc = base + BitVec.ofNat 64 5144) (perm : LvPerm s) (lv : LvHolds t.mem (Lv s) G)
    (h9 : t.readReg64 (.gpr 9#5) = A) (h14 : t.readReg64 (.gpr 14#5) = Cn) (h15 : t.readReg64 (.gpr 15#5) = E) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) t f (tr35 base s.sp (Lv s)) ∧ VOut base sha s f (G35 G A Cn E) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i5144 rfl (by decide)
  obtain ⟨u2, s2, c2, p2, g2, -, l2⟩ := step_st (k := 0) c1 r1.pc (by decide) i5148 (x3_of c1) rfl (by decide) perm
    (r1.mem ▸ lv)
  obtain ⟨u3, s3, c3, p3, g3, -, l3⟩ := step_st (k := 1) c2 p2 (by decide) i5152 (x3_of c2) rfl (by decide) perm l2
  obtain ⟨u4, s4, c4, p4, g4, -, l4⟩ := step_st (k := 2) c3 p3 (by decide) i5156 (x3_of c3) rfl (by decide) perm l3
  obtain ⟨u5, s5, c5, p5, g5, -, l5⟩ := step_st (k := 3) c4 p4 (by decide) i5160 (x3_of c4) rfl (by decide) perm l4
  obtain ⟨u6, s6, c6, p6, g6, -, l6⟩ := step_st (k := 9) c5 p5 (by decide) i5164 (x3_of c5) rfl (by decide) perm l5
  obtain ⟨u7, s7, c7, j7⟩ := step_b (d := 5228) c6 p6 (by decide) i5168 (by decide)
  obtain ⟨f, w, out⟩ := b90 c7 j7.pc (j7.mem ▸ l6)
  have e16 : u1.readReg64 (.gpr 16#5) = 2#64 := by rw [r1.val]; rfl
  have e14 : u2.readReg64 (.gpr 14#5) = Cn := by rw [g2, r1.other _ (by decide), h14]
  have e15 : u3.readReg64 (.gpr 15#5) = E := by rw [g3, g2, r1.other _ (by decide), h15]
  have e9 : u4.readReg64 (.gpr 9#5) = A := by rw [g4, g3, g2, r1.other _ (by decide), h9]
  have e9' : u5.readReg64 (.gpr 9#5) = A := by rw [g5, e9]
  rw [e16, e14, e15, e9, e9'] at out
  exact ⟨f, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))).walk w, out⟩

end Ssz.ARM64.ssz_value_level
