import SszProofs.RISCV64.ssz_encode_value.Disp

/-! The refusal exit of `ssz_encode_value` (labels 281, 280 and 299 at routine offsets 0x334,
0x336 and 0x33c) and blocks that may take it.

`RunO C ok N R M N' R' M' c`: a block from `N` that, when `ok` holds (a fact of `C`, not of the
entry), ends at `N'` with view `R'` and memory `M'`, and otherwise ends at the `LEAVE` (label
299) in the refusal state: `a0 = RANGE` and `cursor.out` restored (the invariant with the empty
walk state). Both runs have at most `c` instructions and a trace fixed by `C`. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- Label 299, `LEAVE`: where every refusal ends. -/
abbrev exitN : Nat := 0x1010 + 0x33c

/-- The registers at `LEAVE`: zero, `sp`, `s0`, `s11` and `a0 = v`. -/
def viewF (C : Call) (v : Nat) : V := fun e _ =>
  regsOf [(0, 0), (2, C.spc), (8, e.cpu.reg 8), (27, e.cpu.reg 27), (10, ofN v)]

/-- The refusal state's registers. -/
abbrev viewX (C : Call) : V := viewF C Status.RANGE

/-- The refusal state's memory: `cursor.out` as at entry. -/
def memX (C : Call) : Mp := fun e m' mem => Inv C e m' .empty (fun _ => False) mem

/-- A block that may refuse. -/
def RunO (C : Call) (ok : Prop) (N : Nat) (R : V) (M : Mp) (N' : Nat) (R' : V) (M' : Mp) (c : Nat) : Prop :=
  (ok → RunG C N R M N' R' M' c) ∧ (¬ok → RunG C N R M exitN (viewX C) (memX C) c)

namespace RunO
variable {C : Call}

theorem trans {ok1 ok2 : Prop} {N N1 N2 : Nat} {R R1 R2 : V} {M M1 M2 : Mp} {c1 c2 : Nat}
    (h1 : RunO C ok1 N R M N1 R1 M1 c1) (h2 : ok1 → RunO C ok2 N1 R1 M1 N2 R2 M2 c2) :
    RunO C (ok1 ∧ ok2) N R M N2 R2 M2 (c1 + c2) := by
  refine ⟨fun ⟨a, b⟩ => (h1.1 a).trans ((h2 a).1 b), fun hn => ?_⟩
  by_cases a : ok1
  · have b : ¬ok2 := fun b => hn ⟨a, b⟩
    exact (h1.1 a).trans ((h2 a).2 b)
  · exact (h1.2 a).le (by omega)

theorem snoc {ok : Prop} {N N1 N2 : Nat} {R R1 R2 : V} {M M1 M2 : Mp} {c1 c2 : Nat}
    (h1 : RunO C ok N R M N1 R1 M1 c1) (h2 : ok → RunG C N1 R1 M1 N2 R2 M2 c2) :
    RunO C ok N R M N2 R2 M2 (c1 + c2) :=
  ⟨fun a => (h1.1 a).trans (h2 a), fun a => (h1.2 a).le (by omega)⟩

theorem cons {ok : Prop} {N N1 N2 : Nat} {R R1 R2 : V} {M M1 M2 : Mp} {c1 c2 : Nat}
    (h0 : RunG C N R M N1 R1 M1 c1) (h1 : RunO C ok N1 R1 M1 N2 R2 M2 c2) :
    RunO C ok N R M N2 R2 M2 (c1 + c2) :=
  ⟨fun a => h0.trans (h1.1 a), fun a => h0.trans (h1.2 a)⟩

theorem le {ok : Prop} {N N' : Nat} {R R' : V} {M M' : Mp} {c c' : Nat}
    (h : RunO C ok N R M N' R' M' c) (hc : c ≤ c') : RunO C ok N R M N' R' M' c' :=
  ⟨fun a => (h.1 a).le hc, fun a => (h.2 a).le hc⟩

theorem iff {ok ok' : Prop} {N N' : Nat} {R R' : V} {M M' : Mp} {c : Nat}
    (h : RunO C ok N R M N' R' M' c) (e : ok' ↔ ok) : RunO C ok' N R M N' R' M' c :=
  ⟨fun a => h.1 (e.mp a), fun a => h.2 (fun b => a (e.mpr b))⟩

theorem mono {ok : Prop} {N N' : Nat} {R R1 R2 R0 : V} {M M1 M2 M0 : Mp} {c : Nat}
    (h : RunO C ok N R1 M1 N' R2 M2 c)
    (hR : ∀ e m', Good C e m' → ∀ x v, R1 e m' x = some v → R e m' x = some v)
    (hM : ∀ e m', Good C e m' → ∀ mem, M e m' mem → M1 e m' mem)
    (hR' : ∀ e m', Good C e m' → ∀ x v, R0 e m' x = some v → R2 e m' x = some v)
    (hM' : ∀ e m', Good C e m' → ∀ mem, M2 e m' mem → M0 e m' mem) : RunO C ok N R M N' R0 M0 c :=
  ⟨fun a => (h.1 a).mono hR hM hR' hM',
    fun a => (h.2 a).mono hR hM (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)⟩

/-- A block that accepts. -/
theorem ofOk {ok : Prop} {N N' : Nat} {R R' : V} {M M' : Mp} {c : Nat} (hok : ok)
    (h : RunG C N R M N' R' M' c) : RunO C ok N R M N' R' M' c :=
  ⟨fun _ => h, fun a => absurd hok a⟩

/-- A block that cannot refuse. -/
theorem ofG {N N' : Nat} {R R' : V} {M M' : Mp} {c : Nat} (h : RunG C N R M N' R' M' c) :
    RunO C True N R M N' R' M' c :=
  ⟨fun _ => h, fun a => absurd trivial a⟩

end RunO

/-- What the refusal tail needs of a view: zero, `sp`, `s0`, `s11` and the cursor in `s3`. -/
def Tail (C : Call) (R : V) : Prop := ∀ e m', Good C e m' →
  R e m' 0 = some 0 ∧ R e m' 2 = some C.spc ∧ R e m' 8 = some (e.cpu.reg 8) ∧ R e m' 27 = some (e.cpu.reg 27) ∧
    R e m' 19 = some (ofN C.a.cursor)

section
variable {C : Call}

theorem viewX_sub {R : V} (T : Tail C R) (h10 : ∀ e m', Good C e m' → R e m' 10 = some (ofN Status.RANGE)) :
    ∀ e m', Good C e m' → ∀ x v, viewX C e m' x = some v → R e m' x = some v := by
  intro e m' g x v hx
  obtain ⟨t0, t2, t8, t27, -⟩ := T e m' g
  have := regsOf_weaken (R := R e m') (l := [(0, 0), (2, C.spc), (8, e.cpu.reg 8), (27, e.cpu.reg 27),
    (10, ofN Status.RANGE)]) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, t0⟩, ⟨by decide, t2⟩, ⟨by decide, t8⟩, ⟨by decide, t27⟩, ⟨by decide, h10 e m' g⟩⟩) x v hx
  exact this

theorem Tail.upd {R : V} (T : Tail C R) {r : Reg} (h0 : r ≠ 0) (h2 : r ≠ 2) (h8 : r ≠ 8) (h27 : r ≠ 27)
    (h19 : r ≠ 19) (val : Env → Bytes → Addr) : Tail C (upd R r val) := by
  intro e m' g
  obtain ⟨a, b, c, d, f⟩ := T e m' g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Function.update (R e m') r _ 0 = _; rw [Function.update_of_ne h0.symm]; exact a
  · show Function.update (R e m') r _ 2 = _; rw [Function.update_of_ne h2.symm]; exact b
  · show Function.update (R e m') r _ 8 = _; rw [Function.update_of_ne h8.symm]; exact c
  · show Function.update (R e m') r _ 27 = _; rw [Function.update_of_ne h27.symm]; exact d
  · show Function.update (R e m') r _ 19 = _; rw [Function.update_of_ne h19.symm]; exact f

/-- Some invariant holds. -/
def AnyInv (C : Call) : Mp := fun e m' mem => ∃ W H, Inv C e m' W H mem

/-- Label 280: restore `cursor.out` from the frame and fall into `LEAVE`. -/
theorem exit280 {R : V} (T : Tail C R)
    (h10 : ∀ e m', Good C e m' → R e m' 10 = some (ofN Status.RANGE)) :
    RunG C (0x1010 + 0x336) R (AnyInv C) exitN (viewX C) (memX C) 2 := by
  have sp := span_ge
  have e40 : C.spc + 0x28 = C.spc + ofN 40 := rfl
  have S1 := G.ld at_336 (by omega) (by decide) (by decide) (C := C) (R := R)
    (M := AnyInv C) (dst := 5) (b := 2) (vb := C.spc) (imm := 0x28)
    (val := fun _ _ => ofN (out C.m C.a)) (N' := 0x1010 + 0x338)
    (fun e m' g => (T e m' g).2.1)
    (fun e m' g => by rw [e40]; exact g.spcAl (o := 40) (by omega))
    (fun e m' g => by rw [e40]; exact g.canRStack fun i hi => g.stackLoc hi)
    (fun e m' g mem I => by obtain ⟨W, H, I⟩ := I; rw [e40]; exact I.loc)
    (fun e m' g => by
      rw [e40]
      have := g.qStack false (q := C.spc + ofN 40) (w := .double) fun i hi => g.stackLoc (by simpa [Width.bytes] using hi)
      simpa using this)
  have S2 := G.sd at_338 (by omega) (by decide) (r := 5) (b := 19) (imm := 0x0) (vb := ofN C.a.cursor)
    (vr := fun _ _ => ofN (out C.m C.a)) (M' := memX C) (C := C) (R := upd R 5 fun _ _ => ofN (out C.m C.a))
    (M := AnyInv C)
    (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact (T e m' g).2.2.2.2)
    (fun e m' g => by simp [upd])
    (fun e m' g => by rw [add0]; exact g.curAl)
    (fun e m' g => by rw [add0]; exact g.canWCur)
    (fun e m' g mem I => by
      obtain ⟨W, H, I⟩ := I
      rw [add0]
      have := I.stCur g (W' := .empty) (H' := fun _ => False) (Nat.zero_le _) (fun i hi _ => absurd hi (by simp))
      rw [ByteArray.size_empty, Nat.add_zero] at this
      exact this)
    (fun e m' g => by rw [add0]; exact g.qCurW) (N' := exitN) (by decide)
  refine ((S1.trans S2).mono (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' g x v hx => ?_)
    (fun _ _ _ _ h => h)).le (by omega)
  by_cases x5 : x = 5
  · subst x5; simp [viewX, viewF, regsOf, List.lookup] at hx
  · simp only [upd, Function.update_of_ne x5]
    exact viewX_sub T h10 e m' g x v hx

/-- Label 281: `li a0, RANGE`, then label 280. -/
theorem exit281 {R : V} (T : Tail C R) :
    RunG C (0x1010 + 0x334) R (AnyInv C) exitN (viewX C) (memX C) 3 := by
  have sp := span_ge
  have S1 := G.li at_334 (by omega) (by decide) (by decide) (C := C) (R := R) (M := AnyInv C)
    (dst := 10) (imm := 0x1f) (N' := 0x1010 + 0x336)
  have T' : Tail C (upd R 10 fun _ _ => 0x1f) := T.upd (by decide) (by decide) (by decide) (by decide) (by decide) _
  exact (S1.trans (exit280 T' (fun e m' g => by simp [upd]; rfl))).le (by omega)

/-- A branch on a register that is not zero, to label 281 (the offset check). -/
theorem brNe281 {N k : Nat} {r : Reg} {imm : Addr}
    (L : localAt N = some (.base (.scalar ⟨.branch .ne r 0 imm, k⟩))) (hN : N + k ≤ imageSpan) (ev : N % 2 = 0)
    (ht : ofN N + imm = ofN (0x1010 + 0x334)) {R : V} {M : Mp} (T : Tail C R)
    (hM : ∀ e m', Good C e m' → ∀ mem, M e m' mem → AnyInv C e m' mem)
    {v : Nat} (hv : ∀ e m', Good C e m' → R e m' r = some (ofN v)) (hv64 : v < 2 ^ 64) {ok : Prop}
    (hok : ok ↔ v = 0) {N' : Nat} (hN' : N + k = N') : RunO C ok N R M N' R M 4 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv0 : v = 0 := hok.mp h
    exact (G.brF L hN ev (M := M) (vx := fun _ _ => ofN v) (vy := fun _ _ => 0) hv (fun e m' g => (T e m' g).1)
      (fun _ _ _ => by subst hv0; simp [Branch.taken]) hN').le (by omega)
  · have hv0 : v ≠ 0 := fun h' => h (hok.mpr h')
    have S := G.brT L hN ev (M := M) (vx := fun _ _ => ofN v) (vy := fun _ _ => 0) (T := 0x1010 + 0x334) hv
      (fun e m' g => (T e m' g).1)
      (fun _ _ _ => by simp [Branch.taken]; exact ofN_ne0 (by omega) hv64) ht
    exact (S.trans (RunG.mono (exit281 T) (fun _ _ _ _ _ h => h) hM (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))).le
      (by omega)

/-- A branch on `a0` not zero, to label 280 (after a call). -/
theorem brNe280 {N k : Nat} {imm : Addr}
    (L : localAt N = some (.base (.scalar ⟨.branch .ne 10 0 imm, k⟩))) (hN : N + k ≤ imageSpan) (ev : N % 2 = 0)
    (ht : ofN N + imm = ofN (0x1010 + 0x336)) {R : V} {M : Mp} (T : Tail C R)
    (hM : ∀ e m', Good C e m' → ∀ mem, M e m' mem → AnyInv C e m' mem)
    {v : Nat} (hv : ∀ e m', Good C e m' → R e m' 10 = some (ofN v)) (hv64 : v < 2 ^ 64) {ok : Prop}
    (hok : ok → v = 0) (hnok : ¬ok → v = Status.RANGE) {N' : Nat} (hN' : N + k = N') :
    RunO C ok N R M N' R M 3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv0 : v = 0 := hok h
    exact (G.brF L hN ev (M := M) (vx := fun _ _ => ofN v) (vy := fun _ _ => 0) hv (fun e m' g => (T e m' g).1)
      (fun _ _ _ => by subst hv0; simp [Branch.taken]) hN').le (by omega)
  · have hv1 : v = Status.RANGE := hnok h
    have S := G.brT L hN ev (M := M) (vx := fun _ _ => ofN v) (vy := fun _ _ => 0) (T := 0x1010 + 0x336) hv
      (fun e m' g => (T e m' g).1)
      (fun _ _ _ => by simp [Branch.taken]; exact ofN_ne0 (by rw [hv1]; decide) hv64) ht
    exact (S.trans (RunG.mono (exit280 T (fun e m' g => by rw [hv e m' g, hv1])) (fun _ _ _ _ _ h => h) hM
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))).le (by omega)

end

end Ssz.RISCV64.ssz_encode_value
