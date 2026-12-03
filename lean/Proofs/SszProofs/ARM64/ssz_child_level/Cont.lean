import SszProofs.ARM64.ssz_child_level.Fields

/-!
`SSZ_MODE_FIELDS` of `ssz_child_level` (5336, 5340, then 5424 to 5480): the
mode test (not variable), the field record `R = ctx.fields + 32 × (node.element
+ index)` of the container node `level.a`, the child slot `p = level.b +
mem_offset`, `b = level.b`, `form = 0` at SP + 96, and X1 = the field node's
address `ctx.nodes + 72 × node`. It falls through to the call (5484).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The container node, the field record and the values the path reads. -/
abbrev cN (m : Memory) (L : BitVec 64) : BitVec 64 := m.read64 (L + 16#64)
abbrev cR (m : Memory) (L C I : BitVec 64) : BitVec 64 :=
  m.read64 (C + 8#64) + ((m.read64 (cN m L + 16#64) + I) <<< 5)
abbrev cB (m : Memory) (L : BitVec 64) : BitVec 64 := m.read64 (L + 24#64)
abbrev cP (m : Memory) (L C I : BitVec 64) : BitVec 64 := cB m L + m.read64 (cR m L C I + 8#64)
abbrev cA (m : Memory) (L C I : BitVec 64) : BitVec 64 :=
  m.read64 (C + 0#64) + m.read64 (cR m L C I + 0#64) * (0x48#16 : BitVec 16).zeroExtend 64

/-- The events of the fields path. -/
def contTr (base S L C I : BitVec 64) (m : Memory) : List Event :=
  [pev base 5336 S, pev base 5340 S, aev base 5424 S false (L + 16#64), aev base 5428 S false (cN m L + 16#64),
    pev base 5432 S, aev base 5436 S false (C + 8#64), pev base 5440 S, aev base 5444 S false (L + 24#64),
    aev base 5448 S false (cR m L C I + 8#64), pev base 5452 S, aev base 5456 S true (S + 96#64),
    aev base 5460 S true (S + 104#64), aev base 5464 S true (S + 112#64),
    aev base 5468 S false (cR m L C I + 0#64), aev base 5472 S false (C + 0#64), pev base 5476 S,
    pev base 5480 S]

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The registers the fields path writes are free. -/
structure ContFree (F : Nat → Bool) : Prop where
  f1 : F 1 = false
  f10 : F 10 = false
  f11 : F 11 = false
  f12 : F 12 = false
  f13 : F 13 = false
  f14 : F 14 = false
  f16 : F 16 = false
  f17 : F 17 = false

/-- The reads of the fields path. -/
structure ContOk (s : State) (W : BitVec 64 → Prop) (L C I : BitVec 64) : Prop where
  n : RdOk s W (L + 16#64)
  el : RdOk s W (cN s.mem L + 16#64)
  fb : RdOk s W (C + 8#64)
  b : RdOk s W (L + 24#64)
  mo : RdOk s W (cR s.mem L C I + 8#64)
  fn : RdOk s W (cR s.mem L C I + 0#64)
  nb : RdOk s W (C + 0#64)

theorem cont {t : State} {L C I M : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 5336) (fr : ContFree F) (room : SlotRoom s W)
    (h9 : t.readReg64 (.gpr 9#5) = M) (hM : M ≠ 2#64) (h19 : t.readReg64 (.gpr 19#5) = C)
    (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I) (ok : ContOk s W L C I) :
    ∃ u, Seg base sha ret t u (contTr base s.sp L C I s.mem) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 5484 ∧
      u.readReg64 (.gpr 1#5) = cA s.mem L C I ∧
      u.mem = ((t.mem.write64 (s.sp + 96#64) (cP s.mem L C I)).write64 (s.sp + 104#64) (cB s.mem L)).write64
        (s.sp + 112#64) 0#64 ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 16#5 → j ≠ 17#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, f1'⟩ := step_cmpi (ret := ret) c pc (by decide) i5336
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret) (d := 5424) c1 f1'.pc (by decide) i5340 (by decide)
    (by rw [cond_ne f1'.pstate h9]; simp only [Bool.not_eq_true']; exact decide_eq_false hM)
  have g2 : ∀ j, u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1'.regs]
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 j2.pc (by decide) i5424 fr.f13 (by decide)
    (by rw [g2]; exact h20) ok.n
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i5428 fr.f10 (by decide) r3.val ok.el
  obtain ⟨u5, s5, c5, r5⟩ := step_addr (ret := ret) c4 r4.pc (by decide) i5432 fr.f10 (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret) c5 r5.pc (by decide) i5436 fr.f11 (by decide)
    (by rw [r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), g2]; exact h19) ok.fb
  obtain ⟨u7, s7, c7, r7⟩ := step_addl (ret := ret) c6 r6.pc (by decide) i5440 (by decide) fr.f10 (by decide)
  have e10 : u7.readReg64 (.gpr 10#5) = cR s.mem L C I := by
    rw [r7.val, r6.val, r6.other _ (by decide), r5.val, r4.val, r4.other _ (by decide), r3.other _ (by decide), g2,
      h21]
  have x20_7 : u7.readReg64 (.gpr 20#5) = L := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide), g2]; exact h20
  obtain ⟨u8, s8, c8, r8⟩ := step_ld (ret := ret) c7 r7.pc (by decide) i5444 fr.f12 (by decide) x20_7 ok.b
  obtain ⟨u9, s9, c9, r9⟩ := step_ld (ret := ret) c8 r8.pc (by decide) i5448 fr.f14 (by decide)
    (by rw [r8.other _ (by decide)]; exact e10) ok.mo
  obtain ⟨u10, s10, c10, r10⟩ := step_addr (ret := ret) c9 r9.pc (by decide) i5452 fr.f14 (by decide)
  have v10 : u10.readReg64 (.gpr 14#5) = cP s.mem L C I := by
    rw [r10.val, r9.val, r9.other _ (by decide), r8.val]
  have b10 : u10.readReg64 (.gpr 12#5) = cB s.mem L := by
    rw [r10.other _ (by decide), r9.other _ (by decide), r8.val]
  have w96 := room.store c10 0 (by omega)
  rw [BitVec.add_zero] at w96
  obtain ⟨u11, s11, c11, pc11, m11, g11, _⟩ := step_str_sp (ret := ret) c10 r10.pc (by decide) i5456
    (by rw [c10.sp]; exact room.aligned) w96.1 w96.2
  have w104 := room.store c11 8 (by omega)
  obtain ⟨u12, s12, c12, pc12, m12, g12, _⟩ := step_str_sp (ret := ret) c11 pc11 (by decide) i5460
    (by rw [c11.sp]; exact room.aligned) w104.1 w104.2
  have w112 := room.store c12 16 (by omega)
  obtain ⟨u13, s13, c13, pc13, m13, g13, _⟩ := step_str_sp (ret := ret) c12 pc12 (by decide) i5464
    (by rw [c12.sp]; exact room.aligned) w112.1 w112.2
  have x10_13 : u13.readReg64 (.gpr 10#5) = cR s.mem L C I := by
    rw [g13, g12, g11, r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide)]; exact e10
  obtain ⟨u14, s14, c14, r14⟩ := step_ld (ret := ret) c13 pc13 (by decide) i5468 fr.f13 (by decide) x10_13 ok.fn
  have x19_14 : u14.readReg64 (.gpr 19#5) = C := by
    rw [r14.other _ (by decide), g13, g12, g11, r10.other _ (by decide), r9.other _ (by decide),
      r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      r4.other _ (by decide), r3.other _ (by decide), g2]; exact h19
  obtain ⟨u15, s15, c15, r15⟩ := step_ld (ret := ret) c14 r14.pc (by decide) i5472 fr.f16 (by decide) x19_14 ok.nb
  obtain ⟨u16, s16, c16, r16⟩ := step_movz (ret := ret) c15 r15.pc (by decide) i5476 fr.f17 (by decide)
  obtain ⟨u17, s17, c17, r17⟩ := step_madd (ret := ret) c16 r16.pc (by decide) i5480 fr.f1 (by decide)
  refine ⟨u17, ?_, c17, r17.pc, ?_, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans s17)))))))))))))))
    rw [c10.sp, c11.sp, c12.sp] at h
    unfold contTr
    simpa only [List.cons_append, List.nil_append] using h
  · rw [r17.val, r16.other 16#5 (by decide), r16.other 13#5 (by decide), r16.val, r15.val,
      r15.other 13#5 (by decide), r14.val]
  · rw [r17.mem, r16.mem, r15.mem, r14.mem, m13, m12, m11, c10.sp, c11.sp, c12.sp, g11, v10, b10,
      r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1'.mem]
    rfl
  · intro j a1 a10 a11 a12 a13 a14 a16 a17
    rw [r17.other _ a1, r16.other _ a17, r15.other _ a16, r14.other _ a13, g13, g12, g11, r10.other _ a14,
      r9.other _ a14, r8.other _ a12, r7.other _ a10, r6.other _ a11, r5.other _ a10, r4.other _ a10,
      r3.other _ a13, g2]

end Ssz.ARM64.ssz_child_level
