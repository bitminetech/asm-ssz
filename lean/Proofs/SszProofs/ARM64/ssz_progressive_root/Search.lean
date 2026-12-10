import SszProofs.ARM64.ssz_progressive_root.Tail

/-!
The first loop of `ssz_progressive_root` (labels 1 to 2, 1988 to 2024) against `spineLast`:
`search_loop` runs from `(lo, d)` to the last level with data, with the events `srchEv`.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state at the head of the first loop (1988), after the `b.hs` fell through. -/
structure SOut (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) (s : State) : Prop where
  pc : s.pc = e.base + BitVec.ofNat 64 1988
  mem : s.mem = (s0 e.state).mem
  sp : s.sp = S0 e.state
  x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.level
  x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (lo m a)
  x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a)
  x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.work
  x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out
  x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (dp m a)
  x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (cnt m a)

/-- The registers the loops hold fixed. -/
structure Regs (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) (t : State) : Prop where
  x19 : t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.level
  x23 : t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.work
  x24 : t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out
  x25 : t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (dp m a)
  x26 : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (cnt m a)

theorem regs_of {e : Env} {m : Bytes} {a : ProgressiveRoot.Args} {s1 t : State} {W : BitVec 64 → Prop}
    (so : SOut e m a s1) (c : Ctx e.base e.sha s1 FL W t) : Regs e m a t :=
  ⟨(c.regs 19#5 rfl).trans so.x19, (c.regs 20#5 rfl).trans so.x20, (c.regs 23#5 rfl).trans so.x23,
    (c.regs 24#5 rfl).trans so.x24, (c.regs 25#5 rfl).trans so.x25, (c.regs 26#5 rfl).trans so.x26⟩

/-- A state of the first loop. -/
structure SS (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) (s1 t : State) (pcv lo' d' : Nat) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 pcv
  mem : t.mem = s1.mem
  x21 : t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 lo'
  x22 : t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d'

/-- The events of the first loop from `(lo, d)`. -/
def srchEv (base S : BitVec 64) (count lo d : Nat) : List Event :=
  if h : d < 64 ∧ 2 ^ d < count - lo then
    [pev base 1988 S, pev base 1992 S, pev base 1996 S, pev base 2000 S, pev base 2004 S, pev base 2008 S,
      pev base 2012 S, pev base 2016 S, pev base 2020 S, pev base 2024 S] ++ srchEv base S count (lo + 2 ^ d) (d + 2)
  else if d < 64 then
    [pev base 1988 S, pev base 1992 S, pev base 1996 S, pev base 2000 S, pev base 2004 S, pev base 2008 S,
      pev base 2012 S]
  else [pev base 1988 S, pev base 1992 S]
termination_by count - lo
decreasing_by
  have := Nat.two_pow_pos d
  have := h.2
  omega

theorem srchEv_pev (base S : BitVec 64) (count : Nat) :
    ∀ n lo d, count - lo = n → ∀ ev ∈ srchEv base S count lo d, ∃ o, ev = pev base o S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo d hn ev hev
    rw [srchEv] at hev
    by_cases h : d < 64 ∧ 2 ^ d < count - lo
    · rw [dif_pos h] at hev
      have := Nat.two_pow_pos d
      have h2 := h.2
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with hev | hev
      · rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      · exact ih (count - (lo + 2 ^ d)) (by omega) _ _ rfl ev hev
    · rw [dif_neg h] at hev
      by_cases h2 : d < 64
      · rw [if_pos h2] at hev
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      · rw [if_neg h2] at hev
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl <;> exact ⟨_, rfl⟩

theorem spineLast_ge (count : Nat) : ∀ n lo d, count - lo = n → d ≤ (spineLast count lo d).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo d hn
    rw [spineLast]
    by_cases h : d < 64 ∧ 2 ^ d < count - lo
    · rw [dif_pos h]
      have := Nat.two_pow_pos d
      have h2 := h.2
      have := ih (count - (lo + 2 ^ d)) (by omega) (lo + 2 ^ d) (d + 2) rfl
      omega
    · rw [dif_neg h]

theorem srchEv_length (base S : BitVec 64) (count : Nat) :
    ∀ n lo d, count - lo = n → (srchEv base S count lo d).length ≤ 5 * ((spineLast count lo d).2 - d) + 7 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo d hn
    rw [srchEv, spineLast]
    by_cases h : d < 64 ∧ 2 ^ d < count - lo
    · rw [dif_pos h, dif_pos h]
      have := Nat.two_pow_pos d
      have h2 := h.2
      have i1 := ih (count - (lo + 2 ^ d)) (by omega) (lo + 2 ^ d) (d + 2) rfl
      have i2 := spineLast_ge count (count - (lo + 2 ^ d)) (lo + 2 ^ d) (d + 2) rfl
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [dif_neg h, dif_neg h]
      by_cases h2 : d < 64
      · rw [if_pos h2]; simp
      · rw [if_neg h2]; simp

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem search_loop (he : ProgressiveRoot.entry m a) {s1 : State} (so : SOut e m a s1) :
    ∀ n lo' d' t, cnt m a - lo' = n → lo' < cnt m a → d' ≤ 64 → d' % 2 = 0 → SS e m a s1 t 1988 lo' d' →
      ∃ u, Seg e.base e.sha (e.state.readReg64 (x 30)) t u (srchEv e.base s1.sp (cnt m a) lo' d') ∧
        SS e m a s1 u 2028 (spineLast (cnt m a) lo' d').1 (spineLast (cnt m a) lo' d').2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo' d' t hn hlt hd hev S
  have hc := cnt_lt m a
  have R := regs_of so S.ctx
  obtain ⟨u1, g1, c1, f1⟩ := step_cmpi (ret := e.state.readReg64 (x 30)) S.ctx S.pc (by decide) i1988
  rw [S.x22, e64] at f1
  by_cases h64 : 64 ≤ d'
  · obtain ⟨u2, g2, c2, j2⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 2028) c1 f1.pc
      (by decide) i1992 (by decide) (by rw [f1.pstate, cs_ofNat (by omega) (by decide)]; simpa using h64)
    refine ⟨u2, ?_, ⟨c2, j2.pc, ?_, ?_, ?_⟩⟩
    · rw [srchEv, dif_neg (by omega), if_neg (by omega)]
      exact g1.trans g2
    · rw [j2.mem, f1.mem, S.mem]
    · rw [spineLast, dif_neg (by omega), j2.regs, f1.regs, S.x21]
    · rw [spineLast, dif_neg (by omega), j2.regs, f1.regs, S.x22]
  · have hdl : d' < 64 := by omega
    have hp2 : 2 ^ d' < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hdl
    obtain ⟨u2, g2, c2, j2⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c1 f1.pc (by decide) i1992
      (by rw [f1.pstate, cs_ofNat (by omega) (by decide)]; simpa using hdl)
    have x26 : u2.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (cnt m a) := by rw [j2.regs, f1.regs, R.x26]
    have x21 : u2.readReg64 (.gpr 21#5) = BitVec.ofNat 64 lo' := by rw [j2.regs, f1.regs, S.x21]
    have x22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d' := by rw [j2.regs, f1.regs, S.x22]
    obtain ⟨u3, g3, c3, r3⟩ := step_subr (ret := e.state.readReg64 (x 30)) c2 j2.pc (by decide) i1996 (by decide)
      (by decide)
    have x9 : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (cnt m a - lo') := by
      rw [r3.val, x26, x21, sub_ofNat hc (by omega)]
    obtain ⟨u4, g4, c4, r4⟩ := step_movz (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i2000 (by decide)
      (by decide)
    obtain ⟨u5, g5, c5, r5⟩ := step_lslv (ret := e.state.readReg64 (x 30)) c4 r4.pc (by decide) i2004 (by decide)
      (by decide)
    have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (2 ^ d') := by
      rw [r5.val, r4.val, r4.other _ (by decide), r3.other _ (by decide), x22, toNat_ofNat_lt (by omega),
        Nat.mod_eq_of_lt hdl, one_shl hdl]
    have x9' : u5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (cnt m a - lo') := by
      rw [r5.other _ (by decide), r4.other _ (by decide), x9]
    obtain ⟨u6, g6, c6, f6⟩ := step_cmp (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i2008
    rw [x9', x10] at f6
    have hsub : cnt m a - lo' < 2 ^ 64 := by omega
    by_cases hg : 2 ^ d' < cnt m a - lo'
    · obtain ⟨u7, g7, c7, j7⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c6 f6.pc (by decide) i2012
        (by rw [f6.pstate, ls_ofNat hsub hp2]; simp only [decide_eq_false_iff_not]; omega)
      obtain ⟨u8, g8, c8, r8⟩ := step_addr (ret := e.state.readReg64 (x 30)) c7 j7.pc (by decide) i2016 (by decide)
        (by decide)
      obtain ⟨u9, g9, c9, r9⟩ := step_addi (ret := e.state.readReg64 (x 30)) c8 r8.pc (by decide) i2020 (by decide)
        (by decide)
      obtain ⟨u10, g10, c10, j10⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1988) c9 r9.pc (by decide) i2024
        (by decide)
      have x21' : u7.readReg64 (.gpr 21#5) = BitVec.ofNat 64 lo' := by
        rw [j7.regs, f6.regs, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), x21]
      have x10' : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (2 ^ d') := by rw [j7.regs, f6.regs, x10]
      have hlo2 : lo' + 2 ^ d' < cnt m a := by omega
      have y21 : u10.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (lo' + 2 ^ d') := by
        rw [j10.regs, r9.other _ (by decide), r8.val, x21', x10', add_ofNat (by omega) hp2]
      have y22 : u10.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (d' + 2) := by
        rw [j10.regs, r9.val, r8.other _ (by decide), j7.regs, f6.regs, r5.other _ (by decide), r4.other _ (by decide),
          r3.other _ (by decide), x22, e2, add_ofNat (by omega) (by decide)]
      have S' : SS e m a s1 u10 1988 (lo' + 2 ^ d') (d' + 2) :=
        ⟨c10, j10.pc, by rw [j10.mem, r9.mem, r8.mem, j7.mem, f6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1.mem, S.mem],
          y21, y22⟩
      have hn2 : cnt m a - (lo' + 2 ^ d') < n := by have := Nat.two_pow_pos d'; omega
      obtain ⟨u, g, S''⟩ := ih _ hn2 (lo' + 2 ^ d') (d' + 2) u10 rfl hlo2 (by omega) (by omega) S'
      have hgo : d' < 64 ∧ 2 ^ d' < cnt m a - lo' := ⟨hdl, hg⟩
      refine ⟨u, ?_, ?_⟩
      · rw [srchEv, dif_pos hgo]
        exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans
          (g10.trans g)))))))))
      · rw [spineLast, dif_pos hgo]; exact S''
    · obtain ⟨u7, g7, c7, j7⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 2028) c6 f6.pc (by decide)
        i2012 (by decide) (by rw [f6.pstate, ls_ofNat hsub hp2]; simpa using hg)
      have hng : ¬(d' < 64 ∧ 2 ^ d' < cnt m a - lo') := fun h => hg h.2
      refine ⟨u7, ?_, ⟨c7, j7.pc, ?_, ?_, ?_⟩⟩
      · rw [srchEv, dif_neg hng, if_pos hdl]
        exact g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans g7)))))
      · rw [j7.mem, f6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1.mem, S.mem]
      · rw [spineLast, dif_neg hng, j7.regs, f6.regs, r5.other _ (by decide), r4.other _ (by decide),
          r3.other _ (by decide), x21]
      · rw [spineLast, dif_neg hng, j7.regs, f6.regs, r5.other _ (by decide), r4.other _ (by decide),
          r3.other _ (by decide), x22]

end

end Ssz.ARM64.ssz_progressive_root
