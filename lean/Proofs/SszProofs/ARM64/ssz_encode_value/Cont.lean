import SszProofs.ARM64.ssz_encode_value.Loop70

/-!
Label 40 of `ssz_encode_value` (420 to 660): a container at X22, its field records from
X25 = `ctx.fields` + 32 × `node.element`, X26 = `node.length` fields, X27 = the start
(`cursor.out`), X28 = the field number.

- `cont_head`: 420 to 440, then label 41 (444).
- `p1_test`: 444 and 448: X28 ≥ X26 goes to label 45 (548), else 452.
- `p1_var`: 452 to 476 and 540, 544: a variable field (flag bit 0 set): `cursor.out` += 4.
- `p1_fix`: 452 to 544: a fixed field: `SER_CHILD` of the field node at X22 + `mem_offset`
  (BL at 536, the oracle `call`).
- `p2_init`: 548; `p2_test`: 552 and 556: X28 ≥ X26 goes to label 90 (888), else 560.
- `p2_fix`: 560 to 568 and 656, 660: a fixed field is skipped.
- `p2_var`: 560 to 660: a variable field: in write mode its offset `cursor.out - X27` as
  4 bytes at X27 + `ssz_offset`, then `SER_CHILD` (BL at 652, the oracle `call`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem cont_head {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5308)
    (f10 : F 10 = false) (f11 : F 11 = false) (f25 : F 25 = false) (f26 : F 26 = false) (f27 : F 27 = false)
    (f28 : F 28 = false) {N X K S : BitVec 64}
    (h20 : t.readReg64 (.gpr 20#5) = N) (h19 : t.readReg64 (.gpr 19#5) = X) (h21 : t.readReg64 (.gpr 21#5) = K)
    (okE : RdOk s W (N + 16#64)) (okF : RdOk s W (X + 8#64)) (okL : RdOk s W (N + 8#64)) (cs : CurS s W K X)
    (hS : t.mem.read64 (K + 0#64) = S) :
    ∃ u, Seg base sha ret t u [aev base 5308 s.sp false (N + 16#64), aev base 5312 s.sp false (X + 8#64),
        pev base 5316 s.sp, aev base 5320 s.sp false (N + 8#64), aev base 5324 s.sp false (K + 0#64),
        pev base 5328 s.sp] ∧ Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 5332 ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr 25#5) = s.mem.read64 (X + 8#64) + (s.mem.read64 (N + 16#64) <<< 5) ∧
      u.readReg64 (.gpr 26#5) = s.mem.read64 (N + 8#64) ∧ u.readReg64 (.gpr 27#5) = S ∧
      u.readReg64 (.gpr 28#5) = 0#64 ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 25#5 → j ≠ 26#5 → j ≠ 27#5 → j ≠ 28#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have cur := cs.cur c
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret) c pc (by decide) i5308 f10 (by decide) h20 okE
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret) c1 r1.pc (by decide) i5312 f11 (by decide)
    (by rw [r1.other _ (by decide), h19]) okF
  obtain ⟨u3, s3, c3, r3⟩ := step_addl (ret := ret) c2 r2.pc (by decide) i5316 (by decide) f25 (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i5320 f26 (by decide)
    (by rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), h20]) okL
  have e21 : u4.readReg64 (.gpr 21#5) = K := by
    rw [r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), h21]
  have m4 : u4.mem = t.mem := by rw [r4.mem, r3.mem, r2.mem, r1.mem]
  obtain ⟨u5, s5, c5, r5⟩ := step_ldr (ret := ret) c4 r4.pc (by decide) i5324 f27 (by decide)
    (by rw [e21, m4]; exact cur.1)
  rw [e21] at s5 r5
  rw [m4, hS] at r5
  obtain ⟨u6, s6, c6, r6⟩ := step_movz (ret := ret) c5 r5.pc (by decide) i5328 f28 (by decide)
  refine ⟨u6, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))), c6, r6.pc,
    by rw [r6.mem, r5.mem, m4], ?_, ?_, ?_, by rw [r6.val]; rfl, ?_⟩
  · rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val, r2.val,
      r2.other _ (by decide), r1.val]
  · rw [r6.other _ (by decide), r5.other _ (by decide), r4.val]
  · rw [r6.other _ (by decide), r5.val]
  · intro j a b d e f h
    rw [r6.other _ h, r5.other _ f, r4.other _ e, r3.other _ d, r2.other _ b, r1.other _ a]

/-- `cmp x28, x26` at `o`, then `b.hs d`. -/
theorem test28 {t : State} {o d : Nat} {off : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (ho4 : Plain (o + 4))
    (c1 : instrAt o = some (.addSubShift .W64 .SUBS .xzr (.gpr 28#5) (.gpr 26#5) .LSL 0))
    (c2 : instrAt (o + 4) = some (.bCond .CS off)) (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 d) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, pev base (o + 4) s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if (t.readReg64 (.gpr 26#5)).toNat ≤ (t.readReg64 (.gpr 28#5)).toNat then d else o + 8) t u := by
  obtain ⟨u1, s1, c1', f1⟩ := step_cmp (ret := ret) c pc ho c1
  by_cases h : (t.readReg64 (.gpr 26#5)).toNat ≤ (t.readReg64 (.gpr 28#5)).toNat
  · obtain ⟨u2, s2, c2', j2⟩ := step_bcond_taken (d := d) (ret := ret) c1' f1.pc ho4 c2 hd
      (by rw [f1.pstate, cs_iff]; simp [h])
    exact ⟨u2, s1.trans s2, c2', ⟨by rw [j2.pc, if_pos h], by rw [j2.mem, f1.mem], fun j => by rw [j2.regs, f1.regs]⟩⟩
  · obtain ⟨u2, s2, c2', j2⟩ := step_bcond_next (ret := ret) c1' f1.pc ho4 c2 (by rw [f1.pstate, cs_iff]; simp [h])
    exact ⟨u2, s1.trans s2, c2', ⟨by rw [j2.pc, if_neg h, show o + 4 + 4 = o + 8 by omega], by rw [j2.mem, f1.mem],
      fun j => by rw [j2.regs, f1.regs]⟩⟩

theorem p1_test {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5332) :
    ∃ u, Seg base sha ret t u [pev base 5332 s.sp, pev base 5336 s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if (t.readReg64 (.gpr 26#5)).toNat ≤ (t.readReg64 (.gpr 28#5)).toNat then 5440 else 5340) t u :=
  test28 c pc (by decide) (by decide) i5332 i5336 (by decide)

theorem p2_test {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5444) :
    ∃ u, Seg base sha ret t u [pev base 5444 s.sp, pev base 5448 s.sp] ∧ Ctx base sha s F W u ∧
      TestOut base (if (t.readReg64 (.gpr 26#5)).toNat ≤ (t.readReg64 (.gpr 28#5)).toNat then 5808 else 5452) t u :=
  test28 c pc (by decide) (by decide) i5444 i5448 (by decide)

theorem p2_init {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5440) (f28 : F 28 = false) :
    ∃ u, Seg base sha ret t u [pev base 5440 s.sp] ∧ Ctx base sha s F W u ∧ RegOut base 5440 t u 28#5 0#64 := by
  obtain ⟨u, s1, c1, r1⟩ := step_movz (ret := ret) c pc (by decide) i5440 f28 (by decide)
  exact ⟨u, s1, c1, r1⟩

/-- The field record of field X28: X25 + 32 × X28. -/
def recAt (t : State) : BitVec 64 := t.readReg64 (.gpr 25#5) + (t.readReg64 (.gpr 28#5) <<< 5)

/-- 452 or 560 (`add x24, x25, x28, lsl #5`), the flags load and the TBZ. -/
theorem flag_test {t : State} {o d : Nat} {off : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o) (ho4 : Plain (o + 4)) (ho8 : Plain (o + 8))
    (c1 : instrAt o = some (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 25#5) (.gpr 28#5) .LSL 5))
    (c2 : instrAt (o + 4) = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 24#5) 0x18#64)))
    (c3 : instrAt (o + 8) = some (.tbz .W32 false (.gpr 10#5) 0 off))
    (hd : BitVec.ofNat 64 (o + 8) + off = BitVec.ofNat 64 d)
    (f10 : F 10 = false) (f24 : F 24 = false) (okG : RdOk s W (recAt t + 0x18#64)) :
    ∃ u, Seg base sha ret t u [pev base o s.sp, aev base (o + 4) s.sp false (recAt t + 0x18#64),
        pev base (o + 8) s.sp] ∧ Ctx base sha s F W u ∧ u.mem = t.mem ∧
      u.pc = base + BitVec.ofNat 64 (if (s.mem.read64 (recAt t + 0x18#64)).getLsbD 0 then o + 12 else d) ∧
      u.readReg64 (.gpr 24#5) = recAt t ∧ u.readReg64 (.gpr 10#5) = s.mem.read64 (recAt t + 0x18#64) ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1', r1⟩ := step_addl (ret := ret) c pc ho c1 (by decide) f24 (by decide)
  obtain ⟨u2, s2, c2', r2⟩ := step_ld (ret := ret) c1' r1.pc ho4 c2 f10 (by decide) r1.val okG
  have e10 : u2.readReg64 (.gpr 10#5) = s.mem.read64 (recAt t + 0x18#64) := r2.val
  have e24 : u2.readReg64 (.gpr 24#5) = recAt t := by rw [r2.other _ (by decide), r1.val]; rfl
  by_cases hb : (s.mem.read64 (recAt t + 0x18#64)).getLsbD 0 = true
  · obtain ⟨u3, s3, c3', j3⟩ := step_tbz_next (ret := ret) c2' r2.pc ho8 c3 (by rw [e10]; exact hb)
    refine ⟨u3, s1.trans (s2.trans s3), c3', by rw [j3.mem, r2.mem, r1.mem], by rw [j3.pc, if_pos hb], by
      rw [j3.regs, e24], by rw [j3.regs, e10], fun j a b => by rw [j3.regs, r2.other _ a, r1.other _ b]⟩
  · obtain ⟨u3, s3, c3', j3⟩ := step_tbz_taken (ret := ret) c2' r2.pc ho8 c3 hd (by rw [e10]; simpa using hb)
    refine ⟨u3, s1.trans (s2.trans s3), c3', by rw [j3.mem, r2.mem, r1.mem], by rw [j3.pc, if_neg hb], by
      rw [j3.regs, e24], by rw [j3.regs, e10], fun j a b => by rw [j3.regs, r2.other _ a, r1.other _ b]⟩

end Ssz.ARM64.ssz_encode_value
