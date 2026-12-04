import SszProofs.ARM64.ssz_child_level.Fields

/-!
The container modes of `ssz_child_level`: `SSZ_MODE_FIELDS` (field number
`index`) and `SSZ_MODE_POSITIONS` (the field whose layout position is `index`),
from the test for the variable mode (712, 716) to the call (912), or, in
POSITIONS mode with no such field, to `mov x0, #SSZ_PATH_INTO_GAP` (936).

- `chead` (712 to 812): both modes load the container node `level.a`, its
  `element` and `ctx.fields`, and form the first field record `R0`.
- `cont` (816 to 912): FIELDS mode adds `index × 32` and falls into the tail.
- `scan` (840): POSITIONS mode walks the `length` field records from `R0`;
  the first record whose `flags >> 8` is `index` is the field (`scanK`).
- `ctail` (872 to 908): the tail of both modes forms the child slot
  `p = level.b + mem_offset`, `b = level.b`, `form = 0` at SP + 96 and X1 =
  `ctx.nodes + 72 × node` of the record `R`.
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
/-- The child slot `p` and the child node address of the field record at `R`. -/
abbrev rP (m : Memory) (L R : BitVec 64) : BitVec 64 := cB m L + m.read64 (R + 8#64)
abbrev rA (m : Memory) (C R : BitVec 64) : BitVec 64 :=
  m.read64 (C + 0#64) + m.read64 (R + 0#64) * (0x48#16 : BitVec 16).zeroExtend 64
abbrev cP (m : Memory) (L C I : BitVec 64) : BitVec 64 := rP m L (cR m L C I)
abbrev cA (m : Memory) (L C I : BitVec 64) : BitVec 64 := rA m C (cR m L C I)

/-- The first field record: `ctx.fields + 32 × node.element`. -/
abbrev r0Of (m : Memory) (L C : BitVec 64) : BitVec 64 :=
  m.read64 (C + 8#64) + (m.read64 (cN m L + 16#64) <<< 5)

theorem shl5_add (a b : BitVec 64) : (a + b) <<< 5 = (a <<< 5) + (b <<< 5) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  omega

theorem r0_add (m : Memory) (L C I : BitVec 64) : r0Of m L C + (I <<< 5) = cR m L C I := by
  show m.read64 (C + 8#64) + (m.read64 (cN m L + 16#64) <<< 5) + (I <<< 5) =
    m.read64 (C + 8#64) + ((m.read64 (cN m L + 16#64) + I) <<< 5)
  rw [BitVec.add_assoc, shl5_add]

/-- The events of 712 to 812, shared by both container modes. -/
def contHead (base S L C : BitVec 64) (m : Memory) : List Event :=
  [pev base 712 S, pev base 716 S, aev base 800 S false (L + 16#64), aev base 804 S false (cN m L + 16#64),
    aev base 808 S false (C + 8#64), pev base 812 S]

/-- The events of the tail, 872 to 908, for the field record at `R`. -/
def contTail (base S L C R : BitVec 64) : List Event :=
  [aev base 872 S false (L + 24#64), aev base 876 S false (R + 8#64), pev base 880 S,
    aev base 884 S true (S + 96#64), aev base 888 S true (S + 104#64), aev base 892 S true (S + 112#64),
    aev base 896 S false (R + 0#64), aev base 900 S false (C + 0#64), pev base 904 S, pev base 908 S]

/-- The events of the FIELDS path, 712 to 908. -/
def contTr (base S L C I : BitVec 64) (m : Memory) : List Event :=
  contHead base S L C m ++ [pev base 816 S, pev base 820 S, pev base 824 S, pev base 828 S] ++
    contTail base S L C (cR m L C I)

/-- The first index below `n`, from the record at `P`, of a field record whose position is `I`. -/
def scanK (m : Memory) (I : BitVec 64) : Nat → BitVec 64 → Option Nat
  | 0, _ => none
  | n + 1, P => if m.read64 (P + 24#64) >>> 8 = I then some 0 else (scanK m I n (P + 32#64)).map (· + 1)

/-- The events of the scan loop, 840 to 868, over `n` records from `P`. -/
def scanTr (base S : BitVec 64) (m : Memory) (I : BitVec 64) : Nat → BitVec 64 → List Event
  | 0, _ => [pev base 840 S]
  | n + 1, P => pev base 840 S :: aev base 844 S false (P + 24#64) :: pev base 848 S :: pev base 852 S ::
      pev base 856 S :: (if m.read64 (P + 24#64) >>> 8 = I then [] else
        pev base 860 S :: pev base 864 S :: pev base 868 S :: scanTr base S m I n (P + 32#64))

theorem scanTr_length (base S : BitVec 64) (m : Memory) (I : BitVec 64) :
    ∀ n P, (scanTr base S m I n P).length ≤ 8 * n + 1
  | 0, _ => by simp [scanTr]
  | n + 1, P => by
    have := scanTr_length base S m I n (P + 32#64)
    unfold scanTr
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- The loads of the scan: the `flags` of each of `n` records from `P`. -/
def ScanOk (s : State) (W : BitVec 64 → Prop) : Nat → BitVec 64 → Prop
  | 0, _ => True
  | n + 1, P => RdOk s W (P + 24#64) ∧ ScanOk s W n (P + 32#64)

/-- The field found in POSITIONS mode, from the memory, the level, the context and the index. -/
abbrev posIdxOf (m : Memory) (L C I : BitVec 64) : Option Nat :=
  scanK m I (m.read64 (cN m L + 8#64)).toNat (r0Of m L C)

/-- The events of POSITIONS mode before the scan, 712 to 836. -/
def posPre (base S L C : BitVec 64) (m : Memory) : List Event :=
  contHead base S L C m ++ [pev base 816 S, pev base 820 S, aev base 832 S false (cN m L + 8#64),
    pev base 836 S]

/-- The events of POSITIONS mode: the scan and, when a field is found, the tail. -/
def posTr (base S L C I : BitVec 64) (m : Memory) : List Event :=
  posPre base S L C m ++ scanTr base S m I (m.read64 (cN m L + 8#64)).toNat (r0Of m L C) ++
    (match scanK m I (m.read64 (cN m L + 8#64)).toNat (r0Of m L C) with
      | some k => contTail base S L C (r0Of m L C + BitVec.ofNat 64 (32 * k))
      | none => [])

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The registers the container paths write are free. -/
structure ContFree (F : Nat → Bool) : Prop where
  f1 : F 1 = false
  f10 : F 10 = false
  f11 : F 11 = false
  f12 : F 12 = false
  f13 : F 13 = false
  f14 : F 14 = false
  f15 : F 15 = false
  f16 : F 16 = false
  f17 : F 17 = false

/-- The reads of the FIELDS path. -/
structure ContOk (s : State) (W : BitVec 64 → Prop) (L C I : BitVec 64) : Prop where
  n : RdOk s W (L + 16#64)
  el : RdOk s W (cN s.mem L + 16#64)
  fb : RdOk s W (C + 8#64)
  b : RdOk s W (L + 24#64)
  mo : RdOk s W (cR s.mem L C I + 8#64)
  fn : RdOk s W (cR s.mem L C I + 0#64)
  nb : RdOk s W (C + 0#64)

/-- The reads of the tail for the record at `R`. -/
structure TailOk (s : State) (W : BitVec 64 → Prop) (L C R : BitVec 64) : Prop where
  b : RdOk s W (L + 24#64)
  mo : RdOk s W (R + 8#64)
  fn : RdOk s W (R + 0#64)
  nb : RdOk s W (C + 0#64)

/-- The reads of POSITIONS mode. -/
structure PosOk (s : State) (W : BitVec 64 → Prop) (L C I : BitVec 64) : Prop where
  n : RdOk s W (L + 16#64)
  el : RdOk s W (cN s.mem L + 16#64)
  fb : RdOk s W (C + 8#64)
  ln : RdOk s W (cN s.mem L + 8#64)
  scan : ScanOk s W (s.mem.read64 (cN s.mem L + 8#64)).toNat (r0Of s.mem L C)
  tail : ∀ k, scanK s.mem I (s.mem.read64 (cN s.mem L + 8#64)).toNat (r0Of s.mem L C) = some k →
    TailOk s W L C (r0Of s.mem L C + BitVec.ofNat 64 (32 * k))

/-- 712 to 812: the container node, its `element`, the fields table, and the first record. -/
theorem chead {t : State} {L C M : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 712) (f10 : F 10 = false) (f11 : F 11 = false) (f13 : F 13 = false)
    (h9 : t.readReg64 (.gpr 9#5) = M) (hM : M ≠ 2#64) (h19 : t.readReg64 (.gpr 19#5) = C)
    (h20 : t.readReg64 (.gpr 20#5) = L) (okN : RdOk s W (L + 16#64)) (okE : RdOk s W (cN s.mem L + 16#64))
    (okF : RdOk s W (C + 8#64)) :
    ∃ u, Seg base sha ret t u (contHead base s.sp L C s.mem) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 816 ∧ u.mem = t.mem ∧ u.readReg64 (.gpr 10#5) = r0Of s.mem L C ∧
      u.readReg64 (.gpr 13#5) = cN s.mem L ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 13#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, f1'⟩ := step_cmpi (ret := ret) c pc (by decide) i712
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret) (d := 800) c1 f1'.pc (by decide) i716 (by decide)
    (by rw [cond_ne f1'.pstate h9]; simp only [Bool.not_eq_true']; exact decide_eq_false hM)
  have g2 : ∀ j, u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1'.regs]
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 j2.pc (by decide) i800 f13 (by decide)
    (by rw [g2]; exact h20) okN
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i804 f10 (by decide) r3.val okE
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret) c4 r4.pc (by decide) i808 f11 (by decide)
    (by rw [r4.other _ (by decide), r3.other _ (by decide), g2]; exact h19) okF
  obtain ⟨u6, s6, c6, r6⟩ := step_addl (ret := ret) c5 r5.pc (by decide) i812 (by decide) f10 (by decide)
  refine ⟨u6, ?_, c6, r6.pc, ?_, ?_, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    simp only [contHead, List.cons_append, List.nil_append]
    exact h
  · rw [r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1'.mem]
  · rw [r6.val, r5.val, r5.other _ (by decide), r4.val]
  · rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val]
  · intro j a10 a11 a13
    rw [r6.other _ a10, r5.other _ a11, r4.other _ a10, r3.other _ a13, g2]

/-- 872 to 908: the tail of the container modes, from the record at `R`. -/
theorem ctail {t : State} {L C R : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 872) (fr : ContFree F) (room : SlotRoom s W)
    (h10 : t.readReg64 (.gpr 10#5) = R) (h19 : t.readReg64 (.gpr 19#5) = C)
    (h20 : t.readReg64 (.gpr 20#5) = L) (ok : TailOk s W L C R) :
    ∃ u, Seg base sha ret t u (contTail base s.sp L C R) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 912 ∧ u.readReg64 (.gpr 1#5) = rA s.mem C R ∧
      u.mem = ((t.mem.write64 (s.sp + 96#64) (rP s.mem L R)).write64 (s.sp + 104#64) (cB s.mem L)).write64
        (s.sp + 112#64) 0#64 ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 16#5 → j ≠ 17#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u8, s8, c8, r8⟩ := step_ld (ret := ret) c pc (by decide) i872 fr.f12 (by decide) h20 ok.b
  obtain ⟨u9, s9, c9, r9⟩ := step_ld (ret := ret) c8 r8.pc (by decide) i876 fr.f14 (by decide)
    (by rw [r8.other _ (by decide)]; exact h10) ok.mo
  obtain ⟨u10, s10, c10, r10⟩ := step_addr (ret := ret) c9 r9.pc (by decide) i880 fr.f14 (by decide)
  have v10 : u10.readReg64 (.gpr 14#5) = rP s.mem L R := by
    rw [r10.val, r9.val, r9.other _ (by decide), r8.val]
  have b10 : u10.readReg64 (.gpr 12#5) = cB s.mem L := by
    rw [r10.other _ (by decide), r9.other _ (by decide), r8.val]
  have w96 := room.store c10 0 (by omega)
  rw [BitVec.add_zero] at w96
  obtain ⟨u11, s11, c11, pc11, m11, g11, _⟩ := step_str_sp (ret := ret) c10 r10.pc (by decide) i884
    (by rw [c10.sp]; exact room.aligned) w96.1 w96.2
  have w104 := room.store c11 8 (by omega)
  obtain ⟨u12, s12, c12, pc12, m12, g12, _⟩ := step_str_sp (ret := ret) c11 pc11 (by decide) i888
    (by rw [c11.sp]; exact room.aligned) w104.1 w104.2
  have w112 := room.store c12 16 (by omega)
  obtain ⟨u13, s13, c13, pc13, m13, g13, _⟩ := step_str_sp (ret := ret) c12 pc12 (by decide) i892
    (by rw [c12.sp]; exact room.aligned) w112.1 w112.2
  have x10_13 : u13.readReg64 (.gpr 10#5) = R := by
    rw [g13, g12, g11, r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide)]; exact h10
  obtain ⟨u14, s14, c14, r14⟩ := step_ld (ret := ret) c13 pc13 (by decide) i896 fr.f13 (by decide) x10_13 ok.fn
  have x19_14 : u14.readReg64 (.gpr 19#5) = C := by
    rw [r14.other _ (by decide), g13, g12, g11, r10.other _ (by decide), r9.other _ (by decide),
      r8.other _ (by decide)]; exact h19
  obtain ⟨u15, s15, c15, r15⟩ := step_ld (ret := ret) c14 r14.pc (by decide) i900 fr.f16 (by decide) x19_14 ok.nb
  obtain ⟨u16, s16, c16, r16⟩ := step_movz (ret := ret) c15 r15.pc (by decide) i904 fr.f17 (by decide)
  obtain ⟨u17, s17, c17, r17⟩ := step_madd (ret := ret) c16 r16.pc (by decide) i908 fr.f1 (by decide)
  refine ⟨u17, ?_, c17, r17.pc, ?_, ?_, ?_⟩
  · have h := s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans
      (s16.trans s17))))))))
    rw [c10.sp, c11.sp, c12.sp] at h
    unfold contTail
    simpa only [List.cons_append, List.nil_append] using h
  · rw [r17.val, r16.other 16#5 (by decide), r16.other 13#5 (by decide), r16.val, r15.val,
      r15.other 13#5 (by decide), r14.val]
  · rw [r17.mem, r16.mem, r15.mem, r14.mem, m13, m12, m11, c10.sp, c11.sp, c12.sp, g11, v10, b10,
      r10.mem, r9.mem, r8.mem]
    rfl
  · intro j a1 a12 a13 a14 a16 a17
    rw [r17.other _ a1, r16.other _ a17, r15.other _ a16, r14.other _ a13, g13, g12, g11, r10.other _ a14,
      r9.other _ a14, r8.other _ a12]

/-- The FIELDS path, 712 to 912. -/
theorem cont {t : State} {L C I M : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 712) (fr : ContFree F) (room : SlotRoom s W)
    (h9 : t.readReg64 (.gpr 9#5) = M) (hM : M ≠ 2#64) (hM4 : M ≠ 4#64) (h19 : t.readReg64 (.gpr 19#5) = C)
    (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I) (ok : ContOk s W L C I) :
    ∃ u, Seg base sha ret t u (contTr base s.sp L C I s.mem) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 912 ∧
      u.readReg64 (.gpr 1#5) = cA s.mem L C I ∧
      u.mem = ((t.mem.write64 (s.sp + 96#64) (cP s.mem L C I)).write64 (s.sp + 104#64) (cB s.mem L)).write64
        (s.sp + 112#64) 0#64 ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 16#5 → j ≠ 17#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, pc1, m1, x10, x13, o1⟩ := chead (ret := ret) c pc fr.f10 fr.f11 fr.f13 h9 hM h19 h20
    ok.n ok.el ok.fb
  have g1 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 13#5 → u1.readReg64 (.gpr j) = t.readReg64 (.gpr j) := o1
  obtain ⟨u2, s2, c2, f2⟩ := step_cmpi (ret := ret) c1 pc1 (by decide) i816
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret) c2 f2.pc (by decide) i820
    (by rw [cond_eq f2.pstate (g1 9#5 (by decide) (by decide) (by decide) |>.trans h9)]
        exact decide_eq_false (by intro h; exact hM4 (by rw [h]; decide)))
  obtain ⟨u4, s4, c4, r4⟩ := step_addl (ret := ret) c3 j3.pc (by decide) i824 (by decide) fr.f10 (by decide)
  obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := ret) (d := 872) c4 r4.pc (by decide) i828 (by decide)
  have x21 : u1.readReg64 (.gpr 21#5) = I := by rw [g1 _ (by decide) (by decide) (by decide)]; exact h21
  have x10_5 : u5.readReg64 (.gpr 10#5) = cR s.mem L C I := by
    simp only [j5.regs, r4.val, j3.regs, f2.regs, x10, x21]
    exact r0_add s.mem L C I
  have h19' : u5.readReg64 (.gpr 19#5) = C := by
    rw [j5.regs, r4.other _ (by decide), j3.regs, f2.regs, g1 _ (by decide) (by decide) (by decide)]; exact h19
  have h20' : u5.readReg64 (.gpr 20#5) = L := by
    rw [j5.regs, r4.other _ (by decide), j3.regs, f2.regs, g1 _ (by decide) (by decide) (by decide)]; exact h20
  obtain ⟨u6, s6, c6, pc6, x1, m6, o6⟩ := ctail (ret := ret) c5 j5.pc fr room x10_5 h19' h20'
    ⟨ok.b, ok.mo, ok.fn, ok.nb⟩
  refine ⟨u6, ?_, c6, pc6, x1, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    unfold contTr
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  · rw [m6, j5.mem, r4.mem, j3.mem, f2.mem, m1]
  · intro j a1 a10 a11 a12 a13 a14 a16 a17
    rw [o6 j a1 a12 a13 a14 a16 a17, j5.regs, r4.other _ a10, j3.regs, f2.regs, g1 j a10 a11 a13]

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem ofNat64_ne_zero {x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact h0 (by simpa using this)

/-- The scan loop of POSITIONS mode, 840 to 868. -/
theorem scan {I : BitVec 64} (f10 : F 10 = false) (f12 : F 12 = false) (f14 : F 14 = false) :
    ∀ n (t : State) (P : BitVec 64), Ctx base sha s F W t → t.pc = base + BitVec.ofNat 64 840 →
      t.readReg64 (.gpr 10#5) = P → t.readReg64 (.gpr 12#5) = BitVec.ofNat 64 n →
      t.readReg64 (.gpr 15#5) = I → n < 2 ^ 64 → ScanOk s W n P →
      ∃ u, Seg base sha ret t u (scanTr base s.sp s.mem I n P) ∧ Ctx base sha s F W u ∧ u.mem = t.mem ∧
        (∀ k, scanK s.mem I n P = some k →
          u.pc = base + BitVec.ofNat 64 872 ∧ u.readReg64 (.gpr 10#5) = P + BitVec.ofNat 64 (32 * k)) ∧
        (scanK s.mem I n P = none → u.pc = base + BitVec.ofNat 64 936) ∧
        (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 12#5 → j ≠ 14#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  intro n
  induction n with
  | zero =>
    intro t P c pc h10 h12 h15 hn _
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret) (d := 936) c pc (by decide) i840 (by decide)
      (by rw [h12])
    refine ⟨u1, s1, c1, j1.mem, ?_, ?_, ?_⟩
    · intro k hk; simp [scanK] at hk
    · intro _; exact j1.pc
    · intro j _ _ _; exact j1.regs j
  | succ n ih =>
    intro t P c pc h10 h12 h15 hn ok
    have hnz : t.readReg64 (.gpr 12#5) ≠ 0#64 := by
      rw [h12]; exact ofNat64_ne_zero (by omega) hn
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret) c pc (by decide) i840 hnz
    obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret) c1 j1.pc (by decide) i844 f14 (by decide)
      (by rw [j1.regs, h10]) ok.1
    obtain ⟨u3, s3, c3, r3⟩ := step_lsr (ret := ret) c2 r2.pc (by decide) i848 (by decide) f14 (by decide)
    obtain ⟨u4, s4, c4, f4⟩ := step_cmp (ret := ret) c3 r3.pc (by decide) i852
    have a14 : u3.readReg64 (.gpr 14#5) = s.mem.read64 (P + 24#64) >>> 8 := by rw [r3.val, r2.val]
    have a15 : u3.readReg64 (.gpr 15#5) = I := by
      rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs, h15]
    have a10 : u3.readReg64 (.gpr 10#5) = P := by
      rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs, h10]
    by_cases hq : s.mem.read64 (P + 24#64) >>> 8 = I
    · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret) (d := 872) c4 f4.pc (by decide) i856 (by decide)
        (by rw [f4.pstate, eq_iff, a14, a15]; exact decide_eq_true hq)
      refine ⟨u5, ?_, c5, by rw [j5.mem, f4.mem, r3.mem, r2.mem, j1.mem], ?_, ?_, ?_⟩
      · have h := s1.trans (s2.trans (s3.trans (s4.trans s5)))
        simp only [scanTr, if_pos hq]
        simpa only [List.cons_append, List.nil_append] using h
      · intro k hk
        have : k = 0 := by
          simp only [scanK, if_pos hq] at hk; exact (Option.some.inj hk).symm
        subst this
        refine ⟨j5.pc, ?_⟩
        have e0 : BitVec.ofNat 64 (32 * 0) = 0#64 := rfl
        rw [j5.regs, f4.regs, a10, e0, BitVec.add_zero]
      · intro hk; simp only [scanK, if_pos hq] at hk; cases hk
      · intro j a b d
        rw [j5.regs, f4.regs, r3.other _ d, r2.other _ d, j1.regs]
    · obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret) c4 f4.pc (by decide) i856
        (by rw [f4.pstate, eq_iff, a14, a15]; exact decide_eq_false hq)
      obtain ⟨u6, s6, c6, r6⟩ := step_addi (ret := ret) c5 j5.pc (by decide) i860 f10 (by decide)
      obtain ⟨u7, s7, c7, r7⟩ := step_subi (ret := ret) c6 r6.pc (by decide) i864 f12 (by decide)
      obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret) (d := 840) c7 r7.pc (by decide) i868 (by decide)
      have x10_8 : u8.readReg64 (.gpr 10#5) = P + 32#64 := by
        rw [j8.regs, r7.other _ (by decide), r6.val, j5.regs, f4.regs, a10]; rfl
      have x12_8 : u8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 n := by
        rw [j8.regs, r7.val, r6.other _ (by decide), j5.regs, f4.regs, r3.other _ (by decide),
          r2.other _ (by decide), j1.regs, h12]
        have e1 : ((1#12 : BitVec 12).zeroExtend 64) = 1#64 := by decide
        rw [e1, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have x15_8 : u8.readReg64 (.gpr 15#5) = I := by
        rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), j5.regs, f4.regs, a15]
      obtain ⟨u, s9, c9, m9, found, gap, rest⟩ := ih u8 (P + 32#64) c8 j8.pc x10_8 x12_8 x15_8 (by omega) ok.2
      refine ⟨u, ?_, c9, ?_, ?_, ?_, ?_⟩
      · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9)))))))
        simp only [scanTr, if_neg hq]
        simpa only [List.cons_append, List.nil_append] using h
      · rw [m9, j8.mem, r7.mem, r6.mem, j5.mem, f4.mem, r3.mem, r2.mem, j1.mem]
      · intro k' hk'
        simp only [scanK, if_neg hq] at hk'
        cases hsc : scanK s.mem I n (P + 32#64) with
        | none => rw [hsc] at hk'; simp at hk'
        | some k =>
          rw [hsc] at hk'
          simp only [Option.map_some, Option.some.injEq] at hk'
          subst hk'
          obtain ⟨pcu, x10u⟩ := found k hsc
          refine ⟨pcu, ?_⟩
          rw [x10u, BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2
          omega
      · intro hk
        simp only [scanK, if_neg hq] at hk
        cases hsc : scanK s.mem I n (P + 32#64) with
        | none => exact gap hsc
        | some k => rw [hsc] at hk; simp at hk
      · intro j a b d
        rw [rest j a b d, j8.regs, r7.other _ b, r6.other _ a, j5.regs, f4.regs, r3.other _ d, r2.other _ d,
          j1.regs]

/-- POSITIONS mode up to the scan: 712 to 840. -/
theorem pos_pre {t : State} {L C I M : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 712) (fr : ContFree F)
    (h9 : t.readReg64 (.gpr 9#5) = M) (hM : M ≠ 2#64) (hM4 : M = 4#64) (h19 : t.readReg64 (.gpr 19#5) = C)
    (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I) (ok : PosOk s W L C I) :
    ∃ u, Seg base sha ret t u (posPre base s.sp L C s.mem) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 840 ∧ u.mem = t.mem ∧ u.readReg64 (.gpr 10#5) = r0Of s.mem L C ∧
      u.readReg64 (.gpr 12#5) = s.mem.read64 (cN s.mem L + 8#64) ∧ u.readReg64 (.gpr 15#5) = I ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 15#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, pc1, m1, x10, x13, o1⟩ := chead (ret := ret) c pc fr.f10 fr.f11 fr.f13 h9 hM h19 h20
    ok.n ok.el ok.fb
  have g1 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 13#5 → u1.readReg64 (.gpr j) = t.readReg64 (.gpr j) := o1
  obtain ⟨u2, s2, c2, f2⟩ := step_cmpi (ret := ret) c1 pc1 (by decide) i816
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret) (d := 832) c2 f2.pc (by decide) i820 (by decide)
    (by rw [cond_eq f2.pstate (g1 9#5 (by decide) (by decide) (by decide) |>.trans h9), hM4]; decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 j3.pc (by decide) i832 fr.f12 (by decide)
    (by rw [j3.regs, f2.regs]; exact x13) ok.ln
  obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := ret) c4 r4.pc (by decide) i836 fr.f15 (by decide)
  have x21 : u1.readReg64 (.gpr 21#5) = I := by rw [g1 _ (by decide) (by decide) (by decide)]; exact h21
  refine ⟨u5, ?_, c5, r5.pc, ?_, ?_, ?_, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans s5)))
    unfold posPre
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  · rw [r5.mem, r4.mem, j3.mem, f2.mem, m1]
  · rw [r5.other _ (by decide), r4.other _ (by decide), j3.regs, f2.regs, x10]
  · rw [r5.other _ (by decide), r4.val]
  · rw [r5.val, r4.other _ (by decide), j3.regs, f2.regs, x21]
  · intro j a10 a11 a12 a13 a15
    rw [r5.other _ a15, r4.other _ a12, j3.regs, f2.regs, g1 j a10 a11 a13]

/-- POSITIONS mode with a field at position `index`: 712 to 912. -/
theorem pos_found {t : State} {L C I M : BitVec 64} {k : Nat} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 712) (fr : ContFree F) (room : SlotRoom s W)
    (h9 : t.readReg64 (.gpr 9#5) = M) (hM : M ≠ 2#64) (hM4 : M = 4#64) (h19 : t.readReg64 (.gpr 19#5) = C)
    (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I) (ok : PosOk s W L C I)
    (hk : scanK s.mem I (s.mem.read64 (cN s.mem L + 8#64)).toNat (r0Of s.mem L C) = some k) :
    ∃ u, Seg base sha ret t u (posTr base s.sp L C I s.mem) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 912 ∧
      u.readReg64 (.gpr 1#5) = rA s.mem C (r0Of s.mem L C + BitVec.ofNat 64 (32 * k)) ∧
      u.mem = ((t.mem.write64 (s.sp + 96#64) (rP s.mem L (r0Of s.mem L C + BitVec.ofNat 64 (32 * k)))).write64
        (s.sp + 104#64) (cB s.mem L)).write64 (s.sp + 112#64) 0#64 ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 →
        j ≠ 16#5 → j ≠ 17#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, pc1, m1, x10, x12, x15, o1⟩ := pos_pre (ret := ret) c pc fr h9 hM hM4 h19 h20 h21 ok
  obtain ⟨u2, s2, c2, m2, found, -, o2⟩ := scan (ret := ret) fr.f10 fr.f12 fr.f14
    (s.mem.read64 (cN s.mem L + 8#64)).toNat u1 (r0Of s.mem L C) c1 pc1 x10
    (by rw [x12, ofNat_toNat64]) x15 (BitVec.isLt _) ok.scan
  obtain ⟨pc2, x10_2⟩ := found k hk
  have h19' : u2.readReg64 (.gpr 19#5) = C := by
    rw [o2 _ (by decide) (by decide) (by decide), o1 _ (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h19
  have h20' : u2.readReg64 (.gpr 20#5) = L := by
    rw [o2 _ (by decide) (by decide) (by decide), o1 _ (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h20
  obtain ⟨u3, s3, c3, pc3, x1, m3, o3⟩ := ctail (ret := ret) c2 pc2 fr room x10_2 h19' h20' (ok.tail k hk)
  refine ⟨u3, ?_, c3, pc3, x1, ?_, ?_⟩
  · have h := s1.trans (s2.trans s3)
    unfold posTr
    rw [hk]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  · rw [m3, m2, m1]
  · intro j a1 a10 a11 a12 a13 a14 a15 a16 a17
    rw [o3 j a1 a12 a13 a14 a16 a17, o2 j a10 a12 a14, o1 j a10 a11 a12 a13 a15]

/-- POSITIONS mode with no field at position `index`: 712 to 936. -/
theorem pos_gap {t : State} {L C I M : BitVec 64} (c : Ctx base sha s F W t)
    (pc : t.pc = base + BitVec.ofNat 64 712) (fr : ContFree F)
    (h9 : t.readReg64 (.gpr 9#5) = M) (hM : M ≠ 2#64) (hM4 : M = 4#64) (h19 : t.readReg64 (.gpr 19#5) = C)
    (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I) (ok : PosOk s W L C I)
    (hk : scanK s.mem I (s.mem.read64 (cN s.mem L + 8#64)).toNat (r0Of s.mem L C) = none) :
    ∃ u, Seg base sha ret t u (posTr base s.sp L C I s.mem) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 936 ∧ u.mem = t.mem ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, pc1, m1, x10, x12, x15, o1⟩ := pos_pre (ret := ret) c pc fr h9 hM hM4 h19 h20 h21 ok
  obtain ⟨u2, s2, c2, m2, -, gap, o2⟩ := scan (ret := ret) fr.f10 fr.f12 fr.f14
    (s.mem.read64 (cN s.mem L + 8#64)).toNat u1 (r0Of s.mem L C) c1 pc1 x10
    (by rw [x12, ofNat_toNat64]) x15 (BitVec.isLt _) ok.scan
  refine ⟨u2, ?_, c2, gap hk, by rw [m2, m1], ?_⟩
  · have h := s1.trans s2
    unfold posTr
    rw [hk]
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using h
  · intro j a10 a11 a12 a13 a14 a15
    rw [o2 j a10 a12 a14, o1 j a10 a11 a12 a13 a15]

end Ssz.ARM64.ssz_child_level
