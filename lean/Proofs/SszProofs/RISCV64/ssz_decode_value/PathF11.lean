import SszProofs.RISCV64.ssz_decode_value.PathF5
import SszProofs.RISCV64.ssz_decode_value.PathF10
import SszProofs.RISCV64.ssz_decode_value.PathE1

/-! Group F, the `NEXT_END` macro (at 0x14fc in label 47, at 0x1586 in label 49): from s10 =
the record of a variable field `i`, t0 = the record of the next variable field `j` (0 when
none) and t1 = its offset in the encoding (the scope when none). 25 instructions plus 6 per
fixed field skipped.

- `NE N`: the listed instructions at `N` (`ne870`, `ne8fa`).
- `nlv`, `neOut`: the registers in the loop and after the macro (temporaries dropped);
  `nlv_le`, `neOut_le`: weakening a view to them.
- `NM C M`: the memory facts the macro reads (frame, the end of the records at sp + 88, the
  encoding start at sp + 72).
- `ofsF`: branch targets at `N + a`; `RunC.reflF`.
- `neLoop`: the loop over fixed fields; `neNext` (a next variable field `j`), `neNone` (none).
-/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The listed instructions of `NEXT_END` at `N`. -/
structure NE (N : Nat) : Prop where
  i0 : localAt N = some (.base (.scalar ⟨.load .double 7 2 0x58, 2⟩))
  i2 : localAt (N + 2) = some (.base (.scalar ⟨.addi 5 26 0x20, 4⟩))
  i6 : localAt (N + 6) = some (.base (.scalar ⟨.branch .geu 5 7 0x42, 4⟩))
  i10 : localAt (N + 10) = some (.base (.scalar ⟨.load .double 28 5 0x18, 4⟩))
  i14 : localAt (N + 14) = some (.base (.scalar ⟨.andi 28 28 0x1, 4⟩))
  i18 : localAt (N + 18) = some (.base (.scalar ⟨.branch .ne 28 0 0xa, 4⟩))
  i22 : localAt (N + 22) = some (.base (.scalar ⟨.addi 5 5 0x20, 4⟩))
  i26 : localAt (N + 26) = some (.base (.scalar ⟨.jump 0xffffffffffffffec, 2⟩))
  i28 : localAt (N + 28) = some (.base (.scalar ⟨.load .double 28 5 0x10, 4⟩))
  i32 : localAt (N + 32) = some (.base (.scalar ⟨.load .double 29 2 0x48, 2⟩))
  i34 : localAt (N + 34) = some (.base (.scalar ⟨.add 29 29 28, 2⟩))
  i36 : localAt (N + 36) = some (.base (.scalar ⟨.load .byte 6 29 0x0, 4⟩))
  i40 : localAt (N + 36 + 4) = some (.base (.scalar ⟨.load .byte 16 29 0x1, 4⟩))
  i44 : localAt (N + 36 + 8) = some (.base (.scalar ⟨.slli 16 16 8, 2⟩))
  i46 : localAt (N + 36 + 10) = some (.base (.scalar ⟨.or 6 6 16, 4⟩))
  i50 : localAt (N + 36 + 14) = some (.base (.scalar ⟨.load .byte 16 29 0x2, 4⟩))
  i54 : localAt (N + 36 + 18) = some (.base (.scalar ⟨.slli 16 16 16, 2⟩))
  i56 : localAt (N + 36 + 20) = some (.base (.scalar ⟨.or 6 6 16, 4⟩))
  i60 : localAt (N + 36 + 24) = some (.base (.scalar ⟨.load .byte 16 29 0x3, 4⟩))
  i64 : localAt (N + 36 + 28) = some (.base (.scalar ⟨.slli 16 16 24, 2⟩))
  i66 : localAt (N + 36 + 30) = some (.base (.scalar ⟨.or 6 6 16, 4⟩))
  i70 : localAt (N + 36 + 34) = some (.base (.scalar ⟨.jump 0x6, 2⟩))
  i72 : localAt (N + 72) = some (.base (.scalar ⟨.addi 5 0 0x0, 2⟩))
  i74 : localAt (N + 74) = some (.base (.scalar ⟨.add 6 0 23, 2⟩))

theorem ne870 : NE 0x14fc := ⟨at_37c, at_37e, at_382, at_386, at_38a, at_38e, at_392, at_396, at_398, at_39c,
  at_39e, at_3a0, at_3a4, at_3a8, at_3aa, at_3ae, at_3b2, at_3b4, at_3b8, at_3bc, at_3be, at_3c2, at_3c4, at_3c6⟩

theorem ne8fa : NE 0x1586 := ⟨at_406, at_408, at_40c, at_410, at_414, at_418, at_41c, at_420, at_422, at_426,
  at_428, at_42a, at_42e, at_432, at_434, at_438, at_43c, at_43e, at_442, at_446, at_448, at_44c, at_44e, at_450⟩

/-- The registers in the loop: t0 = `a`, t2 = `t2`, the temporaries dropped. -/
def nlv (R : Regs) (a t2 : Addr) : Regs := fun x =>
  if x = 5 then some a else if x = 7 then some t2 else
    if x = 0 ∨ x = 6 ∨ x = 16 ∨ x = 28 ∨ x = 29 then none else R x

/-- The registers after the macro: t0 = `a`, t1 = `b`, the temporaries dropped. -/
def neOut (R : Regs) (a b : Addr) : Regs := fun x =>
  if x = 5 then some a else if x = 6 then some b else
    if x = 0 ∨ x = 7 ∨ x = 16 ∨ x = 28 ∨ x = 29 then none else R x

/-- The registers the macro changes. -/
def Tmp (x : Reg) : Prop := x = 0 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 16 ∨ x = 28 ∨ x = 29

theorem nlv_le {R R' : Regs} {a t2 : Addr} (h5 : R' 5 = some a) (h7 : R' 7 = some t2)
    (hR : ∀ x, ¬Tmp x → R' x = R x) : ∀ x v, nlv R a t2 x = some v → R' x = some v := by
  intro x v hx
  unfold nlv at hx
  by_cases e5 : x = 5
  · subst e5; rw [if_pos rfl] at hx; rw [h5]; exact hx
  · rw [if_neg e5] at hx
    by_cases e7 : x = 7
    · subst e7; rw [if_pos rfl] at hx; rw [h7]; exact hx
    · rw [if_neg e7] at hx
      split at hx
      · cases hx
      · rename_i ho
        rw [hR x (fun ht => by
          rcases ht with h | h | h | h | h | h | h
          · exact ho (Or.inl h)
          · exact e5 h
          · exact ho (Or.inr (Or.inl h))
          · exact e7 h
          · exact ho (Or.inr (Or.inr (Or.inl h)))
          · exact ho (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact ho (Or.inr (Or.inr (Or.inr (Or.inr h)))))]
        exact hx

theorem neOut_le {R R' : Regs} {a b : Addr} (h5 : R' 5 = some a) (h6 : R' 6 = some b)
    (hR : ∀ x, ¬Tmp x → R' x = R x) : ∀ x v, neOut R a b x = some v → R' x = some v := by
  intro x v hx
  unfold neOut at hx
  by_cases e5 : x = 5
  · subst e5; rw [if_pos rfl] at hx; rw [h5]; exact hx
  · rw [if_neg e5] at hx
    by_cases e6 : x = 6
    · subst e6; rw [if_pos rfl] at hx; rw [h6]; exact hx
    · rw [if_neg e6] at hx
      split at hx
      · cases hx
      · rename_i ho
        rw [hR x (fun ht => by
          rcases ht with h | h | h | h | h | h | h
          · exact ho (Or.inl h)
          · exact e5 h
          · exact e6 h
          · exact ho (Or.inr (Or.inl h))
          · exact ho (Or.inr (Or.inr (Or.inl h)))
          · exact ho (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact ho (Or.inr (Or.inr (Or.inr (Or.inr h)))))]
        exact hx

theorem nlv_out {R : Regs} {a t2 : Addr} {x : Reg} (h : ¬Tmp x) : nlv R a t2 x = R x := by
  unfold nlv
  rw [if_neg (fun e => h (Or.inr (Or.inl e))), if_neg (fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e)))))]
  rw [if_neg (fun e => by
    rcases e with e | e | e | e | e
    · exact h (Or.inl e)
    · exact h (Or.inr (Or.inr (Or.inl e)))
    · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
    · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))))]

theorem neOut_out {R : Regs} {a b : Addr} {x : Reg} (h : ¬Tmp x) : neOut R a b x = R x := by
  unfold neOut
  rw [if_neg (fun e => h (Or.inr (Or.inl e))), if_neg (fun e => h (Or.inr (Or.inr (Or.inl e))))]
  rw [if_neg (fun e => by
    rcases e with e | e | e | e | e
    · exact h (Or.inl e)
    · exact h (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
    · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))))]

theorem upd_out {R : Regs} {y x : Reg} {w : Option Addr} (hy : Tmp y) (hx : ¬Tmp x) : Function.update R y w x = R x := by
  have h : x ≠ y := fun e => hx (e ▸ hy)
  exact Function.update_of_ne h w R

/-- A branch or jump target at `N + a`. -/
theorem ofsF {N a c w : Nat} {imm : Addr} (hi : imm.toNat = w) (h : (N + a + w) % 2 ^ 64 = (N + c) % 2 ^ 64) :
    ofN (N + a) + imm = ofN (N + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_add_mod, hi]; exact h

theorem RunC.reflF {C : Call} (N : Nat) (R : Regs) (M : Memory → Prop) : RunC C N R M N R M 0 :=
  ⟨[], 0, [], le_refl _, by simp, by simp, ssz_encode_value.E.Run.refl _ _ _⟩

/-- The memory facts the macro reads. -/
def NM (C : Call) (M : Memory → Prop) : Prop := ∀ mem, M mem →
  Frm C mem ∧ mem.read64 (sp1 C + ofN 88) = ofN (fAddr C (nd C).length) ∧
    mem.read64 (sp1 C + ofN 72) = ofN (pos C.m C.a)

section
variable {C : Call} (g : Good C)
include g

/-- The loop over fixed fields at `N + 6`: t0 from record `l` to record `j`. -/
theorem neLoop {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (h40 : Is40 C)
    {R : Regs} {M : Memory → Prop} (hM : NM C M) {j : Nat} (hj : j ≤ (nd C).length) :
    ∀ d l, l + d = j → (∀ (m : Nat) (hm : m < (fRecs C).length), l ≤ m → m < j → fieldVariable (fRecs C)[m] = false) →
      RunC C (N + 6) (nlv R (ofN (fAddr C l)) (ofN (fAddr C (nd C).length))) M
        (N + 6) (nlv R (ofN (fAddr C j)) (ofN (fAddr C (nd C).length))) M (6 * d) := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  intro d
  induction d with
  | zero =>
    intro l hl _
    rw [Nat.add_zero] at hl; subst hl
    exact RunC.reflF _ _ _
  | succ d ih =>
    intro l hl hf
    have hln : l < (nd C).length := by omega
    have hlk : l < (fRecs C).length := by rw [fRecs_len]; exact hln
    have hfa : fAddr C l < fAddr C (nd C).length := by
      rw [fAddr_k C l, fAddr_k C (nd C).length]; omega
    obtain ⟨-, -, -, wfl⟩ := fRecs_words g hlk
    obtain ⟨roF, alF, vF⟩ := g.fieldW hkd hln (c := 24) (by decide) (by decide)
    have hfl : (fR C l hlk).flags % 2 = 0 := by
      have := hf l hlk (le_refl _) (by omega)
      unfold fieldVariable at this; simp at this; omega
    have vFl : ofN (u64At C.m (fAddr C l + 24)) &&& 0x1 = ofN 0 := by
      rw [andi1F _ (u64F _ _), ← wfl, hfl]
    have I1 := RunC.f1 (C := C) (ssz_encode_value.E.brF
      (R := nlv R (ofN (fAddr C l)) (ofN (fAddr C (nd C).length))) (M := M) L.i6 (by omega) (by omega) rfl rfl
      (by rw [tkF_geu (by omega) (by omega)]; simp [hfa]))
    have I2 := RunC.snoc I1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (u64At C.m (fAddr C l + 24))) L.i10
      (by omega) (by omega) (by decide) rfl alF (g.roR roF) (fun mem H => (g.roKeep64 (hM mem H).1 roF).trans vF))
      (g.roQ roF))
    have I3 := RunC.snoc I2 (RunC.f1 (ssz_encode_value.E.andi L.i14 (by omega) (by omega) (by decide) rfl vFl))
    have I4 := RunC.snoc I3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF L.i18 (by omega) (by omega) rfl rfl
      (by decide))))
    have I5 := RunC.snoc I4 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (fAddr C (l + 1))) L.i22 (by omega)
      (by omega) (by decide) rfl (by rw [fAddr_succ, BitVec.ofNat_add]; rfl)))
    have I6 := RunC.snoc I5 (RunC.f1 (ssz_encode_value.E.jump (T := N + 6) L.i26 (by omega) (by omega)
      (ofsF (N := N) (a := 26) (c := 6) (w := 0xffffffffffffffec) (imm := 0xffffffffffffffec) rfl (by omega))))
    have I := I6.mono (fun _ _ h => h) (fun _ h => h)
      (nlv_le (R := R) (a := ofN (fAddr C (l + 1))) (t2 := ofN (fAddr C (nd C).length)) rfl rfl (fun x hx => by
        rw [upd_out (Or.inr (Or.inl rfl)) hx, upd_out (Or.inl rfl) hx, upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
          upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx, nlv_out hx]))
      (fun _ h => h)
    exact (I.trans (ih (l + 1) (by omega) (fun m hm h1 h2 => hf m hm (by omega) h2))).le (by omega)

/-- `ld t2, 88(sp); addi t0, s10, 32`: into the loop at record `i + 1`. -/
theorem Good.nePre {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0)
    {R : Regs} {M : Memory → Prop} (hM : NM C M) {i : Nat}
    (r2 : R 2 = some (sp1 C)) (r26 : R 26 = some (ofN (fAddr C i))) :
    RunC C N R M (N + 6) (nlv R (ofN (fAddr C (i + 1))) (ofN (fAddr C (nd C).length))) M 2 := by
  have hs := span_ge
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := R) (M := M) (val := ofN (fAddr C (nd C).length)) L.i0
    (by omega) ev (by decide) r2 (g.slotAl (k := 88) (by decide) (by decide)) (g.slotR (k := 88) (by decide))
    (fun mem H => (hM mem H).2.1)) (g.qRd (j := 88) (by decide))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (fAddr C (i + 1))) L.i2 (by omega)
    (by omega) (by decide) (by rw [Function.update_of_ne (by decide)]; exact r26)
    (by rw [fAddr_succ, BitVec.ofNat_add]; rfl)))
  exact S2.mono (fun _ _ h => h) (fun _ h => h)
    (nlv_le rfl rfl (fun x hx => by
      rw [upd_out (Or.inr (Or.inl rfl)) hx, upd_out (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hx]))
    (fun _ h => h)

/-- **`NEXT_END`, no variable field after `i`**: t0 = 0, t1 = the scope. -/
theorem neNone {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (h40 : Is40 C)
    {R : Regs} {M : Memory → Prop} (hM : NM C M) {i : Nat} (hi : i < (fRecs C).length)
    (r2 : R 2 = some (sp1 C)) (r23 : R 23 = some (ofN (scope C.m C.a))) (r26 : R 26 = some (ofN (fAddr C i)))
    (hf : ∀ (m : Nat) (hm : m < (fRecs C).length), i < m → fieldVariable (fRecs C)[m] = false) :
    RunC C N R M (N + 76) (neOut R 0 (ofN (scope C.m C.a))) M (6 * (nd C).length + 30) := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hil : i < (nd C).length := by rw [← fRecs_len]; exact hi
  have P := g.nePre L hN ev hM r2 r26
  have Lp := neLoop g L hN ev h40 (R := R) hM (le_refl _) ((nd C).length - (i + 1)) (i + 1) (by omega)
    (fun m hm h1 _ => hf m hm (by omega))
  have X1 := RunC.f1 (C := C) (ssz_encode_value.E.brT
    (R := nlv R (ofN (fAddr C (nd C).length)) (ofN (fAddr C (nd C).length))) (M := M) (T := N + 72) L.i6
    (by omega) (by omega) rfl rfl (by rw [tkF_geu (by omega) (by omega)]; simp) (ofsF (N := N) (a := 6) (c := 72) (w := 0x42) (imm := 0x42) rfl (by omega)))
  have X2 := RunC.snoc X1 (RunC.f1 (ssz_encode_value.E.li L.i72 (by omega) (by omega) (by decide)))
  have X3 := RunC.snoc X2 (RunC.f1 (ssz_encode_value.E.mv L.i74 (by omega) (by omega) (by decide)
    (by rw [upd_out (Or.inr (Or.inl rfl)) (by unfold Tmp; decide), nlv_out (by unfold Tmp; decide)]; exact r23)))
  have X4 : RunC C (N + 6) (nlv R (ofN (fAddr C (nd C).length)) (ofN (fAddr C (nd C).length))) M (N + 76)
      (neOut R 0 (ofN (scope C.m C.a))) M 3 :=
    X3.mono (fun _ _ h => h) (fun _ h => h)
      (neOut_le (R := R) (a := 0) (b := ofN (scope C.m C.a)) rfl rfl (fun x hx => by
        rw [upd_out (Or.inr (Or.inr (Or.inl rfl))) hx, upd_out (Or.inr (Or.inl rfl)) hx, nlv_out hx]))
      (fun _ h => h)
  have Y := (P.trans Lp).trans X4
  exact Y.le (by omega)

/-- **`NEXT_END`, the next variable field `j`**: t0 = its record, t1 = its offset. -/
theorem neNext {N : Nat} (L : NE N) (hN : N + 76 ≤ imageSpan) (ev : N % 2 = 0) (h40 : Is40 C)
    {R : Regs} {M : Memory → Prop} (hM : NM C M) {i j : Nat} (hj : j < (fRecs C).length) (hij : i < j)
    (r2 : R 2 = some (sp1 C)) (r26 : R 26 = some (ofN (fAddr C i)))
    (hv : fieldVariable (fR C j hj) = true)
    (hf : ∀ (m : Nat) (hm : m < (fRecs C).length), i < m → m < j → fieldVariable (fRecs C)[m] = false)
    (hq : pos C.m C.a + (fR C j hj).sszOffset + 4 ≤ endAddr C.m C.a) :
    RunC C N R M (N + 36 + 40)
      (neOut R (ofN (fAddr C j)) (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)))) M
      (6 * (nd C).length + 30) := by
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hjn : j < (nd C).length := by rw [← fRecs_len]; exact hj
  have hfa : fAddr C j < fAddr C (nd C).length := by
    rw [fAddr_k C j, fAddr_k C (nd C).length]; omega
  obtain ⟨-, -, wso, wfl⟩ := fRecs_words g hj
  obtain ⟨roF, alF, vF⟩ := g.fieldW hkd hjn (c := 24) (by decide) (by decide)
  obtain ⟨roS, alS, vS⟩ := g.fieldW hkd hjn (c := 16) (by decide) (by decide)
  have hfl : (fR C j hj).flags % 2 = 1 := by
    unfold fieldVariable at hv; simpa using hv
  have vFl : ofN (u64At C.m (fAddr C j + 24)) &&& 0x1 = ofN 1 := by
    rw [andi1F _ (u64F _ _), ← wfl, hfl]
  have P := g.nePre L hN ev hM r2 r26
  have Lp := neLoop g L hN ev h40 (R := R) hM hjn.le (j - (i + 1)) (i + 1) (by omega)
    (fun m hm h1 h2 => hf m hm (by omega) h2)
  have X1 := RunC.f1 (C := C) (ssz_encode_value.E.brF
    (R := nlv R (ofN (fAddr C j)) (ofN (fAddr C (nd C).length))) (M := M) L.i6 (by omega) (by omega) rfl rfl
    (by rw [tkF_geu (by omega) (by omega)]; simp [hfa]))
  have X2 := RunC.snoc X1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (u64At C.m (fAddr C j + 24))) L.i10
    (by omega) (by omega) (by decide) rfl alF (g.roR roF) (fun mem H => (g.roKeep64 (hM mem H).1 roF).trans vF))
    (g.roQ roF))
  have X3 := RunC.snoc X2 (RunC.f1 (ssz_encode_value.E.andi L.i14 (by omega) (by omega) (by decide) rfl vFl))
  have X4 := RunC.snoc X3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := N + 28) L.i18 (by omega) (by omega)
    rfl rfl (by decide) (ofsF (N := N) (a := 18) (c := 28) (w := 0xa) (imm := 0xa) rfl (by omega)))))
  have X5 := RunC.snoc X4 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fR C j hj).sszOffset) L.i28
    (by omega) (by omega) (by decide) rfl alS (g.roR roS)
    (fun mem H => (g.roKeep64 (hM mem H).1 roS).trans (by rw [vS, wso]))) (g.roQ roS))
  have X6 := RunC.snoc X5 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (pos C.m C.a)) L.i32
    (by omega) (by omega) (by decide)
    (by
      rw [upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by unfold Tmp; decide),
        upd_out (Or.inl rfl) (by unfold Tmp; decide),
        upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by unfold Tmp; decide),
        upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by unfold Tmp; decide),
        nlv_out (by unfold Tmp; decide)]
      exact r2)
    (g.slotAl (k := 72) (by decide) (by decide)) (g.slotR (k := 72) (by decide))
    (fun mem H => (hM mem H).2.2)) (g.qRd (j := 72) (by decide)))
  have X7 := RunC.snoc X6 (RunC.f1 (ssz_encode_value.E.add
    (val := ofN (pos C.m C.a + (fR C j hj).sszOffset)) L.i34 (by omega) (by omega) (by decide) rfl rfl
    (BitVec.ofNat_add _ _).symm))
  have X8 := X7.trans (PathE.load32 g (q := pos C.m C.a + (fR C j hj).sszOffset) (M := M)
    L.i36 L.i40 L.i44 L.i46 L.i50 L.i54 L.i56 L.i60 L.i64 L.i66 (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) rfl (BitVec.add_zero _) (BitVec.ofNat_add _ _).symm
    (BitVec.ofNat_add _ _).symm (BitVec.ofNat_add _ _).symm (by omega) hq (fun mem H => (hM mem H).1))
  have X9 := RunC.snoc X8 (RunC.f1 (ssz_encode_value.E.jump (T := N + 36 + 40) L.i70 (by omega) (by omega)
    (ofsF (N := N + 36) (a := 34) (c := 40) (w := 6) (imm := 6) rfl (by omega))))
  have hR : ∀ x, ¬Tmp x →
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (nlv R (ofN (fAddr C j)) (ofN (fAddr C (nd C).length)))
        28 (some (ofN (u64At C.m (fAddr C j + 24))))) 28 (some (ofN 1))) 0 (some 0))
        28 (some (ofN (fR C j hj).sszOffset))) 29 (some (ofN (pos C.m C.a))))
        29 (some (ofN (pos C.m C.a + (fR C j hj).sszOffset))))
        16 (some (ofN (byteAt C.m (pos C.m C.a + (fR C j hj).sszOffset + 3)).toNat <<< 24)))
        6 (some (ofN (readLE C.m (pos C.m C.a + (fR C j hj).sszOffset) 4))) x = R x := by
    intro x hx
    rw [upd_out (Or.inr (Or.inr (Or.inl rfl))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
      upd_out (Or.inl rfl) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
      upd_out (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx,
      nlv_out hx]
  have X10 : RunC C (N + 6) (nlv R (ofN (fAddr C j)) (ofN (fAddr C (nd C).length))) M (N + 36 + 40)
      (neOut R (ofN (fAddr C j)) (ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset)))) M 18 :=
    X9.mono (fun _ _ h => h) (fun _ h => h)
      (neOut_le (R := R) (a := ofN (fAddr C j)) (b := ofN (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset))) rfl rfl hR)
      (fun _ h => h)
  have Y := (P.trans Lp).trans X10
  exact Y.le (by omega)

end

end Ssz.RISCV64.ssz_decode_value
