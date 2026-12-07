import SszProofs.ARM64.ssz_encode_value.Cont

/-!
The field steps of label 40 in `ssz_encode_value`:
- `next28`: `add x28, x28, #1` and the jump back (540, 544 to 444; 656, 660 to 552);
- `p1_hole`: 464 to 476: a variable field in pass 1: `cursor.out` += 4, to 540;
- `field_child`: 480 to 536 or 596 to 652: X10 = X22 + `mem_offset`, X12 = the field's
  node, the `SER_CHILD` words and the BL with the callee (the oracle `call`);
- `p2_off`: 572 to 592: in write mode the offset `cursor.out - X27` as 4 bytes at
  X27 + `ssz_offset`, to 596.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem next28 {t : State} {o d : Nat} {off : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (ho4 : Plain (o + 4))
    (c1 : instrAt o = some (.addSubImm .W64 .ADD (.gpr 28#5) (.gpr 28#5) 0x001#12 false))
    (c2 : instrAt (o + 4) = some (.b off)) (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 d)
    (f28 : F 28 = false) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 d ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 28#5) = t.readReg64 (.gpr 28#5) + 1#64 ∧
      (∀ j : BitVec 5, j ≠ 28#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1', r1⟩ := step_addi (ret := ret) c pc ho c1 f28 (by decide)
  obtain ⟨u2, s2, c2', j2⟩ := step_b (ret := ret) c1' r1.pc ho4 c2 hd
  exact ⟨u2, s1.trans s2, c2', j2.pc, by rw [j2.mem, r1.mem], by rw [j2.regs, r1.val, one12],
    fun j h => by rw [j2.regs, r1.other _ h]⟩

theorem next540 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 4184) (f28 : F 28 = false) :
    ∃ u, Seg base sha ret t u [pev base 4184 s.sp, pev base 4188 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 4084 ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 28#5) = t.readReg64 (.gpr 28#5) + 1#64 ∧
      (∀ j : BitVec 5, j ≠ 28#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) :=
  next28 c pc (by decide) (by decide) i4184 i4188 (by decide) f28

theorem next656 {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 4312) (f28 : F 28 = false) :
    ∃ u, Seg base sha ret t u [pev base 4312 s.sp, pev base 4316 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 4196 ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 28#5) = t.readReg64 (.gpr 28#5) + 1#64 ∧
      (∀ j : BitVec 5, j ≠ 28#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) :=
  next28 c pc (by decide) (by decide) i4312 i4316 (by decide) f28

/-- 464 to 476: a hole of 4 bytes in pass 1. -/
theorem p1_hole {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 4104)
    (f11 : F 11 = false) {K X C : BitVec 64} (h21 : t.readReg64 (.gpr 21#5) = K) (cs : CurS s W K X)
    (hC : t.mem.read64 (K + 0#64) = C) :
    ∃ u, Seg base sha ret t u [aev base 4104 s.sp false (K + 0#64), pev base 4108 s.sp,
        aev base 4112 s.sp true (K + 0#64), pev base 4116 s.sp] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 4184 ∧ u.mem = t.mem.write64 (K + 0#64) (C + 4#64) ∧
      (∀ j : BitVec 5, j ≠ 11#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have cur := cs.cur c
  obtain ⟨u1, s1, c1, r1⟩ := step_ldr (ret := ret) c pc (by decide) i4104 f11 (by decide) (by rw [h21]; exact cur.1)
  rw [h21] at s1 r1
  rw [hC] at r1
  obtain ⟨u2, s2, c2, r2⟩ := step_addi (ret := ret) c1 r1.pc (by decide) i4108 f11 (by decide)
  have e21 : u2.readReg64 (.gpr 21#5) = K := by rw [r2.other _ (by decide), r1.other _ (by decide), h21]
  obtain ⟨u3, s3, c3, pc3, m3, g3, _⟩ := step_str (ret := ret) c2 r2.pc (by decide) i4112
    (by rw [e21, r2.mem, r1.mem]; exact cur.2.1) (by rw [e21]; exact cur.2.2.1)
  rw [e21] at s3 m3
  obtain ⟨u4, s4, c4, j4⟩ := step_b (d := 4184) (ret := ret) c3 pc3 (by decide) i4116 (by decide)
  refine ⟨u4, s1.trans (s2.trans (s3.trans s4)), c4, j4.pc, ?_, fun j h => ?_⟩
  · rw [j4.mem, m3, r2.mem, r1.mem, r2.val, r1.val, four]
  · rw [j4.regs, g3, r2.other _ h, r1.other _ h]

/-- The `NODE` words, the `SER_CHILD` words and the BL of one field (from 480 or 596). -/
structure FieldCode (o : Nat) (blOff : BitVec 64) : Prop where
  w0 : instrAt o = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 24#5) 0x08#64))
  w1 : instrAt (o + 4) = some (.addSubShift .W64 .ADD (.gpr 10#5) (.gpr 22#5) (.gpr 10#5) .LSL 0)
  w2 : instrAt (o + 8) = some (.ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 24#5) 0x00#64))
  w3 : instrAt (o + 12) = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 19#5) 0x00#64))
  w4 : instrAt (o + 16) = some (.moveWide .W64 .MOVZ (.gpr 17#5) 0x0048#16 0)
  w5 : instrAt (o + 20) = some (.dataProc3 .W64 .MADD (.gpr 12#5) (.gpr 11#5) (.gpr 17#5) (.gpr 16#5))
  ser : SerCode (o + 24) 10#5 22#5 12#5 0#16
  bl : instrAt (o + 56) = some (.bl blOff)
  cb : ∃ off, instrAt (o + 60) = some (.cbz .W64 true (.gpr 0#5) off)
  room : 3632 ≤ o ∧ o + 64 < 4608
  al : o % 4 = 0

theorem fieldCode480 : FieldCode 4120 bl544 := ⟨i4120, i4124, i4128, i4132, i4136, i4140, serCode504, i4176, ⟨_, i4180⟩, by decide, by decide⟩
theorem fieldCode596 : FieldCode 4248 bl672 := ⟨i4248, i4252, i4256, i4260, i4264, i4268, serCode620, i4304, ⟨_, i4308⟩, by decide, by decide⟩

/-- The events of the `NODE` words of one field. -/
def nodeTr (base : BitVec 64) (o : Nat) (S R X : BitVec 64) : List Event :=
  [aev base o S false (R + 0x08#64), pev base (o + 4) S, aev base (o + 8) S false (R + 0x00#64),
    aev base (o + 12) S false (X + 0x00#64), pev base (o + 16) S, pev base (o + 20) S]

/-- The field's slot `p` and node from the record at `R`. -/
def fieldP (s : State) (V R : BitVec 64) : BitVec 64 := V + s.mem.read64 (R + 0x08#64)
def fieldN (s : State) (R X : BitVec 64) : BitVec 64 :=
  s.mem.read64 (X + 0x00#64) + s.mem.read64 (R + 0x00#64) * 0x48#64

/-- The state at the BL of a field: as `AtSer`, with the kept registers as at `t`. -/
structure AtSerK (base : BitVec 64) (o : Nat) (S : BitVec 64) (t u : State) (P B N form : BitVec 64) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o + 32)
  mem : u.mem = ((t.mem.write64 (S + 0x60#64) P).write64 (S + 0x68#64) B).write64 (S + 0x70#64) form
  x0 : u.readReg64 (.gpr 0#5) = t.readReg64 (.gpr 19#5)
  x1 : u.readReg64 (.gpr 1#5) = N
  x2 : u.readReg64 (.gpr 2#5) = S + 0x60#64
  x3 : u.readReg64 (.gpr 3#5) = t.readReg64 (.gpr 21#5)
  kept : ∀ j, KeptR j → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

theorem not_kept {j : BitVec 5} (hj : KeptR j) (k : BitVec 5) (hk : k.toNat < 18) : j ≠ k := by
  intro h; subst h; unfold KeptR at hj; omega

/-- The fixed instruction prefix through the child's BL argument setup. -/
theorem field_child_entry {o : Nat} {blOff : BitVec 64} (fc : FieldCode o blOff) {t : State}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (sw : SlotW s W)
    (f0 : F 0 = false) (f1 : F 1 = false) (f2 : F 2 = false) (f3 : F 3 = false) (f10 : F 10 = false)
    (f11 : F 11 = false) (f12 : F 12 = false) (f16 : F 16 = false) (f17 : F 17 = false)
    {R X V : BitVec 64} (h24 : t.readReg64 (.gpr 24#5) = R) (h19 : t.readReg64 (.gpr 19#5) = X)
    (h22 : t.readReg64 (.gpr 22#5) = V)
    (okM : RdOk s W (R + 0x08#64)) (okN : RdOk s W (R + 0x00#64)) (okD : RdOk s W (X + 0x00#64))
    : ∃ u, Seg base sha ret t u (nodeTr base o s.sp R X ++ serTr base (o + 24) s.sp) ∧
      Ctx base sha s F W u ∧ AtSerK base (o + 24) s.sp t u (fieldP s V R) V (fieldN s R X) 0#64 := by
  have pl : ∀ d, d ≤ 60 → d % 4 = 0 → Plain (o + d) := fun d h1 h2 => ⟨by have := fc.room; omega, by have := fc.room; omega, by
    have := fc.al; omega⟩
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by simpa using pl 0 (by omega) rfl) fc.w0 f10 (by decide)
    h24 okM
  obtain ⟨u2, s2, c2, r2⟩ := step_addr (ret := ret) c1 r1.pc (pl 4 (by omega) rfl) fc.w1 f10 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 r2.pc (pl 8 (by omega) rfl) fc.w2 f11 (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h24]) okN
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (pl 12 (by omega) rfl) fc.w3 f16 (by decide)
    (by rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), h19]) okD
  obtain ⟨u5, s5, c5, r5⟩ := step_movz (ret := ret) c4 r4.pc (pl 16 (by omega) rfl) fc.w4 f17 (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_madd (ret := ret) c5 r5.pc (pl 20 (by omega) rfl) fc.w5 f12 (by decide)
  obtain ⟨u, s7, c7, at7⟩ := ser_args (ret := ret) fc.ser c6 (by rw [r6.pc]) sw f0 f1 f2 f3 f17 (by decide)
    (by decide) (by decide)
  have g6 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 16#5 → j ≠ 17#5 →
      u6.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b d e f => by
    rw [r6.other _ d, r5.other _ f, r4.other _ e, r3.other _ b, r2.other _ a, r1.other _ a]
  have e10 : u6.readReg64 (.gpr 10#5) = fieldP s V R := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.val,
      r1.val, r1.other _ (by decide), h22]; rfl
  have e12 : u6.readReg64 (.gpr 12#5) = fieldN s R X := by
    rw [r6.val, r5.other _ (by decide), r4.val, r5.val, r5.other _ (by decide), r4.other _ (by decide), r3.val]
    unfold fieldN; rfl
  have at' : AtSerK base (o + 24) s.sp t u (fieldP s V R) V (fieldN s R X) 0#64 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := at7
    refine ⟨a1, ?_, by rw [a3, g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)], by rw [a4, e12], a5,
      by rw [a6, g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)], fun j hj => ?_⟩
    · rw [a2, e10, g6 _ (by decide) (by decide) (by decide) (by decide) (by decide), h22, r6.mem, r5.mem, r4.mem,
        r3.mem, r2.mem, r1.mem]; rfl
    · have n := not_kept hj
      rw [a7 j (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide)),
        g6 j (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))]
  refine ⟨u, ?_, c7, at'⟩
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

/-- One field child: the `NODE` and `SER_CHILD` words and the BL with the callee. -/
theorem field_child {o : Nat} {blOff : BitVec 64} (fc : FieldCode o blOff) {t : State}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (sw : SlotW s W)
    (f0 : F 0 = false) (f1 : F 1 = false) (f2 : F 2 = false) (f3 : F 3 = false) (f10 : F 10 = false)
    (f11 : F 11 = false) (f12 : F 12 = false) (f16 : F 16 = false) (f17 : F 17 = false)
    {R X V : BitVec 64} (h24 : t.readReg64 (.gpr 24#5) = R) (h19 : t.readReg64 (.gpr 19#5) = X)
    (h22 : t.readReg64 (.gpr 22#5) = V)
    (okM : RdOk s W (R + 0x08#64)) (okN : RdOk s W (R + 0x00#64)) (okD : RdOk s W (X + 0x00#64))
    {Q : State → State → List Event → Prop}
    (call : ∀ u, Ctx base sha s F W u → AtSerK base (o + 24) s.sp t u (fieldP s V R) V (fieldN s R X) 0#64 →
      ∃ f evs, Seg base sha ret u f (mkEvent sha (.bl blOff) u :: evs) ∧ Ctx base sha s F W f ∧
        CallRes base (o + 56) u f ∧ Q u f evs) :
    ∃ u f evs f', Seg base sha ret t f' (nodeTr base o s.sp R X ++ serTr base (o + 24) s.sp ++
        (mkEvent sha (.bl blOff) u :: evs) ++ [pev base (o + 60) s.sp]) ∧ Ctx base sha s F W f' ∧ Q u f evs ∧
      AtSerK base (o + 24) s.sp t u (fieldP s V R) V (fieldN s R X) 0#64 ∧ f'.mem = f.mem ∧
      f'.pc = base + BitVec.ofNat 64 (o + 64) ∧
      (∀ j, KeptR j → f'.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u, prepared, c7, at'⟩ := field_child_entry (ret := ret) fc c pc sw f0 f1 f2 f3 f10 f11 f12 f16 f17
    h24 h19 h22 okM okN okD
  have next : Plain (o + 60) := by
    have room := fc.room
    exact ⟨by omega, by omega, by have := fc.al; omega⟩
  obtain ⟨f, evs, s8, c8, cr, q⟩ := call u c7 at'
  obtain ⟨off, hoff⟩ := fc.cb
  obtain ⟨f', s9, c9, j9⟩ := step_cbnz_next (ret := ret) c8 cr.pc next hoff cr.x0
  refine ⟨u, f, evs, f', ?_, c9, q, at', j9.mem, by rw [j9.pc], fun j hj => by
    rw [j9.regs, cr.kept j hj, at'.kept j hj]⟩
  have h := (prepared.trans s8).trans s9
  simpa only [List.append_assoc] using h

end Ssz.ARM64.ssz_encode_value
