import SszProofs.ARM64.ssz_encode_value.SerArgs

/-!
Label 65 of `ssz_encode_value` (736 to 788): X26 composite elements in place,
element node X25, from X27, each by `SER_CHILD x25, x27, x27, PLACE`.

- `comp_exit`: X26 = 0, to label 90 (888).
- `comp_iter`: one element: 736, the argument words (740 to 768), the BL at 772 and the
  callee, then X27 += `mem_size` of X25, X26 -= 1, back to 736.

The BL and the callee are an oracle `call`: any state at the BL with the arguments in
place has a segment to a state after the BL with `Ctx` and the kept registers, and a
property `Q` of the callee. The final proof supplies it from the induction hypothesis
(`MerkleRec.step_lcall`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The registers a callee keeps: X18 to X29. -/
def KeptR (j : BitVec 5) : Prop := j.toNat = 18 ∨ (19 ≤ j.toNat ∧ j.toNat ≤ 29)

/-- After the BL at `o` and the callee: the word after the BL, the kept registers. -/
structure CallRes0 (base : BitVec 64) (o : Nat) (u f : State) : Prop where
  pc : f.pc = base + BitVec.ofNat 64 (o + 4)
  kept : ∀ j, KeptR j → f.readReg64 (.gpr j) = u.readReg64 (.gpr j)

/-- After an accepted call: also the status X0 is 0, so the `cbnz x0` after the BL falls through. -/
structure CallRes (base : BitVec 64) (o : Nat) (u f : State) : Prop extends CallRes0 base o u f where
  x0 : f.readReg64 (.gpr 0#5) = 0#64

/-- The BL words. -/
abbrev bl544 : BitVec 64 := 0xfffffffffffffde0#64
abbrev bl672 : BitVec 64 := 0xfffffffffffffd60#64
abbrev bl796 : BitVec 64 := 0xfffffffffffffce4#64
abbrev bl904 : BitVec 64 := 0xfffffffffffffc78#64

theorem keptR_of {j : BitVec 5} (h : 19 ≤ j.toNat ∧ j.toNat ≤ 29) : KeptR j := Or.inr h

theorem one12 : ((1#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 1#64 := by decide

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem comp_exit {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5640)
    (h26 : t.readReg64 (.gpr 26#5) = 0#64) :
    ∃ u, Seg base sha ret t u [pev base 5640 s.sp] ∧ Ctx base sha s F W u ∧ JumpOut base 5808 t u :=
  step_cbz_taken c pc (by decide) i5640 (by decide) h26

/-- The facts of one element of label 65. -/
structure CompStep (base : BitVec 64) (s t t' : State) (E : BitVec 64) : Prop where
  pc : t'.pc = base + BitVec.ofNat 64 5640
  x26 : t'.readReg64 (.gpr 26#5) = t.readReg64 (.gpr 26#5) - 1#64
  x27 : t'.readReg64 (.gpr 27#5) = t.readReg64 (.gpr 27#5) + s.mem.read64 (E + 32#64)
  kept : ∀ j, KeptR j → j ≠ 26#5 → j ≠ 27#5 → t'.readReg64 (.gpr j) = t.readReg64 (.gpr j)

theorem comp_iter {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 5640)
    (sw : SlotW s W) (f0 : F 0 = false) (f1 : F 1 = false) (f2 : F 2 = false) (f3 : F 3 = false)
    (f10 : F 10 = false) (f17 : F 17 = false) (f26 : F 26 = false) (f27 : F 27 = false)
    {E : BitVec 64} (h25 : t.readReg64 (.gpr 25#5) = E) (okM : RdOk s W (E + 32#64))
    (nz : t.readReg64 (.gpr 26#5) ≠ 0#64) {Q : State → State → List Event → Prop}
    (call : ∀ u, Ctx base sha s F W u → AtSer base 5644 s.sp t u (t.readReg64 (.gpr 27#5))
        (t.readReg64 (.gpr 27#5)) E 0#64 →
      ∃ f evs, Seg base sha ret u f (mkEvent sha (.bl bl796) u :: evs) ∧ Ctx base sha s F W f ∧
        CallRes base 5676 u f ∧ Q u f evs) :
    ∃ u f evs t', Seg base sha ret t t' ([pev base 5640 s.sp] ++ serTr base 5644 s.sp ++
        (mkEvent sha (.bl bl796) u :: evs) ++
        [pev base 5680 s.sp, aev base 5684 s.sp false (E + 32#64), pev base 5688 s.sp, pev base 5692 s.sp,
          pev base 5696 s.sp]) ∧
      Ctx base sha s F W t' ∧ Q u f evs ∧ AtSer base 5644 s.sp t u (t.readReg64 (.gpr 27#5))
        (t.readReg64 (.gpr 27#5)) E 0#64 ∧ t'.mem = f.mem ∧ CompStep base s t t' E := by
  obtain ⟨u0, s0, c0, j0⟩ := step_cbz_next (ret := ret) c pc (by decide) i5640 nz
  obtain ⟨u, s1, c1, at1⟩ := ser_args (ret := ret) serCode740 c0 j0.pc sw f0 f1 f2 f3 f17 (by decide) (by decide)
    (by decide)
  have at' : AtSer base 5644 s.sp t u (t.readReg64 (.gpr 27#5)) (t.readReg64 (.gpr 27#5)) E 0#64 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := at1
    refine ⟨a1, ?_, by rw [a3, j0.regs], by rw [a4, j0.regs, h25], a5, by rw [a6, j0.regs], fun j b0 b1 b2 b3 b17 => ?_⟩
    · rw [a2, j0.mem, j0.regs]; rfl
    · rw [a7 j b0 b1 b2 b3 b17, j0.regs]
  obtain ⟨f, evs, s2, c2, cr, q⟩ := call u c1 at'
  have k : ∀ j, KeptR j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j hj => by
    rw [cr.kept j hj, at'.other j]
    all_goals (intro h; subst h; simp [KeptR] at hj)
  obtain ⟨g0, s2', c2', j2'⟩ := step_cbnz_next (ret := ret) c2 cr.pc (by decide) i5680 cr.x0
  obtain ⟨f1, s3, c3, r3⟩ := step_ld (ret := ret) c2' j2'.pc (by decide) i5684 f10 (by decide)
    (by rw [j2'.regs, k _ (keptR_of (by decide)), h25]) okM
  obtain ⟨f2, s4, c4, r4⟩ := step_addr (ret := ret) c3 r3.pc (by decide) i5688 f27 (by decide)
  obtain ⟨f3, s5, c5, r5⟩ := step_subi (ret := ret) c4 r4.pc (by decide) i5692 f26 (by decide)
  obtain ⟨f4, s6, c6, j6⟩ := step_b (d := 5640) (ret := ret) c5 r5.pc (by decide) i5696 (by decide)
  refine ⟨u, f, evs, f4, ?_, c6, q, at', by rw [j6.mem, r5.mem, r4.mem, r3.mem, j2'.mem], ⟨j6.pc, ?_, ?_, ?_⟩⟩
  · have h := s0.trans (s1.trans (s2.trans (s2'.trans (s3.trans (s4.trans (s5.trans s6))))))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
  · rw [j6.regs, r5.val, r4.other _ (by decide), r3.other _ (by decide), j2'.regs, k _ (keptR_of (by decide)), one12]
  · rw [j6.regs, r5.other _ (by decide), r4.val, r3.other _ (by decide), r3.val, j2'.regs, k _ (keptR_of (by decide))]
  · intro j hj a b
    rw [j6.regs, r5.other _ a, r4.other _ b, r3.other _ (by intro h; subst h; simp [KeptR] at hj), j2'.regs, k j hj]

end Ssz.ARM64.ssz_encode_value
