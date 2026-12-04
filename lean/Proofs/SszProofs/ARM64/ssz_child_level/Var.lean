import SszProofs.ARM64.ssz_child_level.Loop

/-!
`SSZ_MODE_VARIABLE` of `ssz_child_level` (5336 to 5420): the mode test, the
walk start (`walk_i`, `walk_v` of `level`, or 0 and `level.b` when the index
is below `walk_i`), the scan loop (`loop`), the walk fields written back, the
child slot `p = b = v`, `form = SSZ_FORM_NESTED` at SP + 96, X1 = `level.a`,
and the jump to the call (5484).

The loads before 5392 read bytes outside the write set `W0`; the stores of the
walk fields widen it to `W`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk fields of the `Level` at `L`. -/
abbrev wiOf (m : Memory) (L : BitVec 64) : BitVec 64 := m.read64 (L + 64#64)
abbrev wvOf (m : Memory) (L : BitVec 64) : BitVec 64 := m.read64 (L + 72#64)
abbrev bbOf (m : Memory) (L : BitVec 64) : BitVec 64 := m.read64 (L + 24#64)

/-- The walk restarts from the first element when the index is below `walk_i`. -/
abbrev restartOf (m : Memory) (L I : BitVec 64) : Prop := I.toNat < (wiOf m L).toNat

/-- The start of the scan: index and value address. -/
def i0Of (m : Memory) (L I : BitVec 64) : BitVec 64 := if restartOf m L I then 0#64 else wiOf m L
def v0Of (m : Memory) (L I : BitVec 64) : BitVec 64 := if restartOf m L I then bbOf m L else wvOf m L

/-- The number of loop iterations. -/
def nOf (m : Memory) (L I : BitVec 64) : Nat := I.toNat - (i0Of m L I).toNat

/-- The child value address. -/
def varV (m : Memory) (L I : BitVec 64) : BitVec 64 := vAt m (nOf m L I) (v0Of m L I)

/-- The events from 5392 to 5420. -/
def varEnd (base S L : BitVec 64) : List Event :=
  [aev base 5392 S true (L + 64#64), aev base 5396 S true (L + 72#64), aev base 5400 S true (S + 96#64),
    aev base 5404 S true (S + 104#64), pev base 5408 S, aev base 5412 S true (S + 112#64),
    aev base 5416 S false (L + 16#64), pev base 5420 S]

/-- The events of the variable path, 5336 to 5420. -/
def varTr (base S L I : BitVec 64) (m : Memory) : List Event :=
  [pev base 5336 S, pev base 5340 S, aev base 5344 S false (L + 64#64), aev base 5348 S false (L + 72#64),
    pev base 5352 S, pev base 5356 S] ++
  (if restartOf m L I then [pev base 5360 S, aev base 5364 S false (L + 24#64)] else []) ++
  loopTr base S m (nOf m L I) (v0Of m L I) ++ varEnd base S L

/-- The walk fields `[L + 64, L + 80)`: writable at `s` and inside `W`. -/
structure WalkRoom (s : State) (W : BitVec 64 → Prop) (L : BitVec 64) : Prop where
  perm : ∀ i, i < 16 → s.mem.canWrite (L + 64#64 + BitVec.ofNat 64 i) 1 = true
  region : ∀ p, Within (L + 64#64) 16 p → W p

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W W0 : BitVec 64 → Prop}

theorem WalkRoom.store {t : State} {L : BitVec 64} (room : WalkRoom s W L) (c : Ctx base sha s F W t) (k : Nat)
    (hk : k ≤ 8) :
    t.mem.canWrite (L + 64#64 + BitVec.ofNat 64 k) 8 = true ∧
      ∀ p, Within (L + 64#64 + BitVec.ofNat 64 k) 8 p → W p := by
  refine ⟨?_, fun p hp => room.region p (within_shift_n (c := k) (n := 16) (hc := by omega) (hn := by norm_num) (h := hp))⟩
  apply caller_write_of_bytes
  intro i hi
  rw [(c.keep _).2, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact room.perm (k + i) (by omega)

/-- The loop and 5392 to 5420. -/
theorem var_tail {t : State} {L I i v : BitVec 64} {n : Nat} (c : Ctx base sha s F W0 t)
    (pc : t.pc = base + BitVec.ofNat 64 5368) (f1 : F 1 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (f12 : F 12 = false) (hW : ∀ p, W0 p → W p) (room : SlotRoom s W) (walk : WalkRoom s W L)
    (h10 : t.readReg64 (.gpr 10#5) = i) (h11 : t.readReg64 (.gpr 11#5) = v)
    (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I) (hn : i.toNat + n = I.toNat)
    (okL : ∀ k, k < n → RdOk s W0 (vAt s.mem k v + 0#64)) (okA : RdOk s W (L + 16#64)) :
    ∃ u, Seg base sha ret t u (loopTr base s.sp s.mem n v ++ varEnd base s.sp L) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 5484 ∧
      u.readReg64 (.gpr 1#5) = s.mem.read64 (L + 16#64) ∧
      u.mem = ((((t.mem.write64 (L + 64#64) I).write64 (L + 72#64) (vAt s.mem n v)).write64 (s.sp + 96#64)
        (vAt s.mem n v)).write64 (s.sp + 104#64) (vAt s.mem n v)).write64 (s.sp + 112#64) 1#64 ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u0, s0, c0', pc0, m0, x10, x11, r0⟩ := loop (ret := ret) f10 f11 f12 n t i v c pc h10 h11 h21 hn okL
  have c0 := c0'.widen hW
  have x20 : u0.readReg64 (.gpr 20#5) = L := by rw [r0 _ (by decide) (by decide) (by decide)]; exact h20
  have w64 := walk.store c0 0 (by omega)
  rw [BitVec.add_zero, ← x20] at w64
  obtain ⟨u1, s1, c1, pc1, m1, g1, _⟩ := step_str (ret := ret) c0 pc0 (by decide) i5392 w64.1 w64.2
  have w72 := walk.store c1 8 (by omega)
  have e72 : L + 64#64 + BitVec.ofNat 64 8 = u1.readReg64 (.gpr 20#5) + 72#64 := by
    rw [g1, x20, BitVec.add_assoc]; rfl
  rw [e72] at w72
  obtain ⟨u2, s2, c2, pc2, m2, g2, _⟩ := step_str (ret := ret) c1 pc1 (by decide) i5396 w72.1 w72.2
  have w96 := room.store c2 0 (by omega)
  rw [BitVec.add_zero] at w96
  obtain ⟨u3, s3, c3, pc3, m3, g3, _⟩ := step_str_sp (ret := ret) c2 pc2 (by decide) i5400
    (by rw [c2.sp]; exact room.aligned) w96.1 w96.2
  have w104 := room.store c3 8 (by omega)
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := step_str_sp (ret := ret) c3 pc3 (by decide) i5404
    (by rw [c3.sp]; exact room.aligned) w104.1 w104.2
  obtain ⟨u5, s5, c5, r5⟩ := step_movz (ret := ret) c4 pc4 (by decide) i5408 f12 (by decide)
  have w112 := room.store c5 16 (by omega)
  obtain ⟨u6, s6, c6, pc6, m6, g6, _⟩ := step_str_sp (ret := ret) c5 r5.pc (by decide) i5412
    (by rw [c5.sp]; exact room.aligned) w112.1 w112.2
  have x20_6 : u6.readReg64 (.gpr 20#5) = L := by
    rw [g6, r5.other _ (by decide), g4, g3, g2, g1]; exact x20
  obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret) c6 pc6 (by decide) i5416 f1 (by decide) x20_6 okA
  obtain ⟨u8, s8, c8, j8⟩ := step_b (ret := ret) (d := 5484) c7 r7.pc (by decide) i5420 (by decide)
  refine ⟨u8, ?_, c8, j8.pc, by rw [j8.regs, r7.val], ?_, ?_⟩
  · have h := s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8)))))))
    simp only [g1, x20, c2.sp, c3.sp, c5.sp] at h
    simpa only [varEnd, List.cons_append, List.nil_append, List.append_assoc] using h
  · have one : ((1#16 : BitVec 16).zeroExtend 64) = 1#64 := by decide
    rw [j8.mem, r7.mem, m6, r5.mem, m4, m3, m2, m1, m0]
    simp only [g1, g2, g3, x20, x10, x11, c2.sp, c3.sp, c5.sp, r5.val, one]
  · intro j h1 h10' h11' h12'
    rw [j8.regs, r7.other _ h1, g6, r5.other _ h12', g4, g3, g2, g1, r0 j h10' h11' h12']

theorem var {t : State} {L I : BitVec 64} (c : Ctx base sha s F W0 t)
    (pc : t.pc = base + BitVec.ofNat 64 5336) (f1 : F 1 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (f12 : F 12 = false) (hW : ∀ p, W0 p → W p) (room : SlotRoom s W) (walk : WalkRoom s W L)
    (h9 : t.readReg64 (.gpr 9#5) = 2#64) (h20 : t.readReg64 (.gpr 20#5) = L) (h21 : t.readReg64 (.gpr 21#5) = I)
    (okI : RdOk s W0 (L + 64#64)) (okV : RdOk s W0 (L + 72#64)) (okB : RdOk s W0 (L + 24#64))
    (okL : ∀ k, k < nOf s.mem L I → RdOk s W0 (vAt s.mem k (v0Of s.mem L I) + 0#64)) (okA : RdOk s W (L + 16#64)) :
    ∃ u, Seg base sha ret t u (varTr base s.sp L I s.mem) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 5484 ∧
      u.readReg64 (.gpr 1#5) = s.mem.read64 (L + 16#64) ∧
      u.mem = ((((t.mem.write64 (L + 64#64) I).write64 (L + 72#64) (varV s.mem L I)).write64 (s.sp + 96#64)
        (varV s.mem L I)).write64 (s.sp + 104#64) (varV s.mem L I)).write64 (s.sp + 112#64) 1#64 ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have hv : ConditionHolds .NE (subFlags (2#64) ((2#12 : BitVec 12).zeroExtend 64)) = false := by decide
  obtain ⟨u1, s1, c1, f1'⟩ := step_cmpi (ret := ret) c pc (by decide) i5336
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret) c1 f1'.pc (by decide) i5340
    (by rw [f1'.pstate, h9]; exact hv)
  have x20_2 : u2.readReg64 (.gpr 20#5) = L := by rw [j2.regs, f1'.regs]; exact h20
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret) c2 j2.pc (by decide) i5344 f10 (by decide) x20_2 okI
  have x20_3 : u3.readReg64 (.gpr 20#5) = L := by rw [r3.other _ (by decide)]; exact x20_2
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret) c3 r3.pc (by decide) i5348 f11 (by decide) x20_3 okV
  obtain ⟨u5, s5, c5, f5⟩ := step_cmp (ret := ret) c4 r4.pc (by decide) i5352
  have x21_5 : u5.readReg64 (.gpr 21#5) = I := by
    rw [f5.regs, r4.other _ (by decide), r3.other _ (by decide), j2.regs, f1'.regs]; exact h21
  have x20_5 : u5.readReg64 (.gpr 20#5) = L := by rw [f5.regs, r4.other _ (by decide)]; exact x20_3
  have x10_5 : u5.readReg64 (.gpr 10#5) = wiOf s.mem L := by rw [f5.regs, r4.other _ (by decide), r3.val]
  have x11_5 : u5.readReg64 (.gpr 11#5) = wvOf s.mem L := by rw [f5.regs, r4.val]
  have mem5 : u5.mem = t.mem := by rw [f5.mem, r4.mem, r3.mem, j2.mem, f1'.mem]
  have oth5 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → u5.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j a b; rw [f5.regs, r4.other _ b, r3.other _ a, j2.regs, f1'.regs]
  have pre := s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have hp : ConditionHolds .CS u5.pstate = decide ((wiOf s.mem L).toNat ≤ I.toNat) := by
    rw [f5.pstate, cs_sub, r4.other 10#5 (by decide), r3.val, r4.other 21#5 (by decide), r3.other 21#5 (by decide),
      j2.regs, f1'.regs, h21]
  by_cases hr : restartOf s.mem L I
  · obtain ⟨u6, s6, c6, j6⟩ := step_bcond_next (ret := ret) c5 f5.pc (by decide) i5356
      (by rw [hp]; simp only [decide_eq_false_iff_not, Nat.not_le]; exact hr)
    obtain ⟨u7, s7, c7, r7⟩ := step_movz (ret := ret) c6 j6.pc (by decide) i5360 f10 (by decide)
    obtain ⟨u8, s8, c8, r8⟩ := step_ld (ret := ret) c7 r7.pc (by decide) i5364 f11 (by decide)
      (by rw [r7.other _ (by decide), j6.regs]; exact x20_5) okB
    have i0 : i0Of s.mem L I = 0#64 := if_pos hr
    have v0 : v0Of s.mem L I = bbOf s.mem L := if_pos hr
    obtain ⟨u, st, cu, pcu, x1u, mu, ou⟩ := var_tail (ret := ret) (n := nOf s.mem L I) c8 r8.pc f1 f10 f11 f12 hW room walk
      (i := 0#64) (v := bbOf s.mem L) (I := I) (L := L)
      (by rw [r8.other _ (by decide), r7.val]; rfl) r8.val
      (by rw [r8.other _ (by decide), r7.other _ (by decide), j6.regs]; exact x20_5)
      (by rw [r8.other _ (by decide), r7.other _ (by decide), j6.regs]; exact x21_5)
      (by unfold nOf; rw [i0]; simp)
      (by rw [← v0]; exact okL) okA
    refine ⟨u, ?_, cu, pcu, x1u, ?_, ?_⟩
    · have h := pre.trans (s6.trans (s7.trans (s8.trans st)))
      unfold varTr
      rw [if_pos hr, v0]
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
    · rw [mu, r8.mem, r7.mem, j6.mem, mem5]; unfold varV; rw [v0]
    · intro j a b d e
      rw [ou j a b d e, r8.other _ d, r7.other _ b, j6.regs, oth5 j b d]
  · obtain ⟨u6, s6, c6, j6⟩ := step_bcond_taken (ret := ret) (d := 5368) c5 f5.pc (by decide) i5356 (by decide)
      (by rw [hp]; simp only [decide_eq_true_eq]; exact Nat.le_of_not_lt hr)
    have i0 : i0Of s.mem L I = wiOf s.mem L := if_neg hr
    have v0 : v0Of s.mem L I = wvOf s.mem L := if_neg hr
    obtain ⟨u, st, cu, pcu, x1u, mu, ou⟩ := var_tail (ret := ret) (n := nOf s.mem L I) c6 j6.pc f1 f10 f11 f12 hW room walk
      (i := wiOf s.mem L) (v := wvOf s.mem L) (I := I) (L := L)
      (by rw [j6.regs]; exact x10_5) (by rw [j6.regs]; exact x11_5)
      (by rw [j6.regs]; exact x20_5) (by rw [j6.regs]; exact x21_5)
      (by unfold nOf; rw [i0]; omega)
      (by rw [← v0]; exact okL) okA
    refine ⟨u, ?_, cu, pcu, x1u, ?_, ?_⟩
    · have h := pre.trans (s6.trans st)
      unfold varTr
      rw [if_neg hr, v0]
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
    · rw [mu, j6.mem, mem5]; unfold varV; rw [v0]
    · intro j a b d e
      rw [ou j a b d e, j6.regs, oth5 j b d]

end Ssz.ARM64.ssz_child_level
