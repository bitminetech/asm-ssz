import SszProofs.RISCV64.ssz_decode_value.PathA0

/-! The `COPY_IN` macro at any offset `N` (three copies: 0x123c leaf, 0x1322 `ByteList`,
0x13d0 `BitList`): `ld a6, 16(s1)`, `beqz a6, end`, `mv t4, d`, `mv t5, t2`, `mv t6, l`, then
the byte loop `lbu a6, 0(t5)`, `sb a6, 0(t4)`, `t4++`, `t5++`, `t6--` until `t6 = 0`. In write
mode it adds the store `(c, bytesAt src n)` to the walk state (`copyIn`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Program counter sums -/

theorem pcAdd {N k T : Nat} (h : N + k = T) : ofN N + ofN k = ofN T := by rw [addN, h]

theorem pcBack (imm : Addr) {N k : Nat} (himm : imm.toNat = 2 ^ 64 - k) (hk : 0 < k) (h : k ≤ N)
    (hN : N < 2 ^ 64) : ofN N + imm = ofN (N - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, himm, toNat_ofN_small hN, toNat_ofN_small (by omega),
    show N + (2 ^ 64 - k) = (N - k) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem decN {a : Nat} (h : 0 < a) (ha : a < 2 ^ 64) : ofN a + 0xffffffffffffffff = ofN (a - 1) :=
  pcBack _ (k := 1) (by decide) (by decide) h ha

theorem ze8 (x : BitVec 8) : (x.zeroExtend 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## The instructions -/

/-- The instructions of `COPY_IN` at `N`, destination register `d`, length register `l`. -/
structure CopyIn (N : Nat) (d l : Reg) : Prop where
  l0 : localAt N = some (.base (.scalar ⟨.load .double 16 9 0x10, 4⟩))
  l1 : localAt (N + 4) = some (.base (.scalar ⟨.branch .eq 16 0 0x1e, 4⟩))
  l2 : localAt (N + 8) = some (.base (.scalar ⟨.add 29 0 d, 2⟩))
  l3 : localAt (N + 10) = some (.base (.scalar ⟨.add 30 0 7, 2⟩))
  l4 : localAt (N + 12) = some (.base (.scalar ⟨.add 31 0 l, 2⟩))
  l5 : localAt (N + 14) = some (.base (.scalar ⟨.branch .eq 31 0 0x14, 4⟩))
  l6 : localAt (N + 18) = some (.base (.scalar ⟨.load .byte 16 30 0x0, 4⟩))
  l7 : localAt (N + 22) = some (.base (.scalar ⟨.store .byte 16 29 0x0, 4⟩))
  l8 : localAt (N + 26) = some (.base (.scalar ⟨.addi 29 29 0x1, 2⟩))
  l9 : localAt (N + 28) = some (.base (.scalar ⟨.addi 30 30 0x1, 2⟩))
  l10 : localAt (N + 30) = some (.base (.scalar ⟨.addi 31 31 0xffffffffffffffff, 2⟩))
  l11 : localAt (N + 32) = some (.base (.scalar ⟨.jump 0xffffffffffffffee, 2⟩))
  span : N + 0x22 ≤ imageSpan
  even : N % 2 = 0
  small : N < 2 ^ 32

/-- The view of the byte loop at byte `j`. -/
def cpV (R : Regs) (c src n j : Nat) : Regs :=
  Function.update (Function.update (Function.update R 29 (some (ofN (c + j)))) 30 (some (ofN (src + j)))) 31
    (some (ofN (n - j)))

/-- The memory of the byte loop at byte `j`: the first `j` bytes are stored. -/
def cpM (C : Call) (st : DState) (c src j : Nat) (mem : Memory) : Prop :=
  Frm C mem ∧ Cur C (st.store (c, bytesAt C.m src j)) mem

section
variable {C : Call} (g : Good C)
include g

/-- One byte of the copy. -/
theorem cpM_step (hw : writes C.m C.a = true) {st : DState} {c src j : Nat} (hcj : c + j < 2 ^ 64)
    (hX : VR C (ofN (c + j))) {mem : Memory} (h : cpM C st c src j mem) :
    cpM C st c src (j + 1) (mem.write8 (ofN (c + j)) (C.m (ofN (src + j)))) := by
  obtain ⟨F, cu⟩ := h
  have hW : writable C.m C.a (ofN (c + j)) := wOf hw hX
  have hC : ¬Within C.a.cursor 16 (ofN (c + j)) := g.regionCursor hw hX
  have old : ∀ x, lastStore (st.store (c, bytesAt C.m src j)).writes x =
      if c ≤ x ∧ x < c + j then some (byteAt C.m (src + (x - c))) else lastStore st.writes x :=
    fun x => lastStore_copy _ _ _ _ _ _
  have new : ∀ x, lastStore (st.store (c, bytesAt C.m src (j + 1))).writes x =
      if c ≤ x ∧ x < c + (j + 1) then some (byteAt C.m (src + (x - c))) else lastStore st.writes x :=
    fun x => lastStore_copy _ _ _ _ _ _
  refine ⟨F.bStore g hW _, ⟨?_, ?_, fun _ x b hx => ?_, fun _ x hx => ?_, ?_⟩⟩
  · rw [curKeep8' g hC]; exact cu.pos
  · rw [curKeep8 g hC _ (k := 8) (by decide)]; exact cu.next
  · rw [new] at hx
    apply UInt8.toBitVec_inj.mp
    show (mem.write8 (ofN (c + j)) (C.m (ofN (src + j)))).read8 (ofN x) = b.toBitVec
    rw [Crypto.ARM64.Imported.read8_write8]
    by_cases h1 : c ≤ x ∧ x < c + (j + 1)
    · rw [if_pos h1] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      by_cases h2 : x = c + j
      · subst h2
        rw [if_pos rfl, Nat.add_sub_cancel_left]; rfl
      · have hx64 : x < 2 ^ 64 := by omega
        rw [if_neg (fun e => h2 (ofN_inj hx64 hcj e))]
        have := cu.holds hw x _ (by rw [old, if_pos ⟨h1.1, by omega⟩])
        exact congrArg UInt8.toBitVec this
    · rw [if_neg h1] at hx
      have hx64 : x < 2 ^ 64 := by
        by_contra hc
        have := cu.fit hw x (by omega)
        rw [old, if_neg (by omega)] at this
        rw [this] at hx; exact absurd hx (by simp)
      rw [if_neg (fun e => h1 ⟨by have := ofN_inj hx64 hcj e; omega, by have := ofN_inj hx64 hcj e; omega⟩)]
      have := cu.holds hw x b (by rw [old, if_neg (by omega)]; exact hx)
      exact congrArg UInt8.toBitVec this
  · rw [new, if_neg (by omega)]
    have := cu.fit hw x hx
    rwa [old, if_neg (by omega)] at this

  · intro hw' p hs hc hn
    have hn' : ¬(c ≤ p.toNat ∧ p.toNat < c + (j + 1)) := by
      intro h
      rw [new, if_pos h] at hn
      cases hn
    have hp : p ≠ ofN (c + j) := fun e => by
      apply hn'
      rw [e, toNat_ofN_small hcj]
      omega
    rw [Crypto.ARM64.Imported.read8_write8, if_neg hp]
    apply cu.keep hw' p hs hc
    rw [old, if_neg (by omega)]
    rwa [new, if_neg hn'] at hn

end

/-! ## The byte loop -/

theorem cpV_29 (R : Regs) (c src n j : Nat) : cpV R c src n j 29 = some (ofN (c + j)) := by
  unfold cpV; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
theorem cpV_30 (R : Regs) (c src n j : Nat) : cpV R c src n j 30 = some (ofN (src + j)) := by
  unfold cpV; rw [Function.update_of_ne (by decide), Function.update_self]
theorem cpV_31 (R : Regs) (c src n j : Nat) : cpV R c src n j 31 = some (ofN (n - j)) := by
  unfold cpV; rw [Function.update_self]
theorem cpV_0 {R : Regs} (h0 : R 0 = none) (c src n j : Nat) : cpV R c src n j 0 = none := by
  unfold cpV
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  exact h0

/-- The view after one turn of the loop covers the view of the next byte. -/
theorem cpV_step {R : Regs} (h16 : R 16 = none) (c src n j : Nat) (b : Addr) :
    ∀ x v, cpV R c src n (j + 1) x = some v →
      Function.update (Function.update (Function.update (Function.update (cpV R c src n j) 16 (some b)) 29
        (some (ofN (c + (j + 1))))) 30 (some (ofN (src + (j + 1))))) 31 (some (ofN (n - (j + 1)))) x = some v := by
  intro x v hx
  unfold cpV at hx ⊢
  by_cases e31 : x = 31
  · subst e31; rw [Function.update_self] at hx ⊢; exact hx
  rw [Function.update_of_ne e31] at hx ⊢
  by_cases e30 : x = 30
  · subst e30; rw [Function.update_self] at hx ⊢; exact hx
  rw [Function.update_of_ne e30] at hx ⊢
  by_cases e29 : x = 29
  · subst e29; rw [Function.update_self] at hx ⊢; exact hx
  rw [Function.update_of_ne e29] at hx ⊢
  by_cases e16 : x = 16
  · subst e16; rw [h16] at hx; cases hx
  rw [Function.update_of_ne e16, Function.update_of_ne e31, Function.update_of_ne e30, Function.update_of_ne e29]
  exact hx

section
variable {C : Call} (g : Good C) {N : Nat} {d l : Reg} (L : CopyIn N d l)
include g L

/-- The byte loop from byte `j` to the end, `7 (n − j) + 1` instructions. -/
theorem copyLoop {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (hw : writes C.m C.a = true)
    {st : DState} {c src n : Nat} (hn : n < 2 ^ 64) (hfit : c + n ≤ 2 ^ 64)
    (hdst : ∀ j < n, VR C (ofN (c + j)))
    (hsrc : ∀ j < n, pos C.m C.a ≤ src + j ∧ src + j < endAddr C.m C.a) :
    ∀ k j, n - j = k → j ≤ n →
      RunC C (N + 14) (cpV R c src n j) (cpM C st c src j) (N + 0x22) (cpV R c src n n) (cpM C st c src n)
        (7 * k + 1) := by
  have sp := L.span
  have ev := L.even
  have sm := L.small
  intro k
  induction k with
  | zero =>
    intro j hd hj
    have hj' : j = n := by omega
    subst hj'
    refine (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := N + 0x22) (vx := ofN (j - j)) (vy := 0) L.l5
      (by omega) (by omega)
      (by rw [Function.update_of_ne (by decide)]; exact cpV_31 R c src j j) (by rw [Function.update_self])
      (by rw [Nat.sub_self]; decide) (pcAdd (k := 0x14) (by omega))))).mono
      (fun _ _ h => h) (fun _ h => h) (upd_keep (cpV_0 h0 c src j j)) (fun _ h => h)
  | succ k ih =>
    intro j hd hj
    have hjn : j < n := by omega
    obtain ⟨hs1, hs2⟩ := hsrc j hjn
    have B0 : RunC C (N + 14) (cpV R c src n j) (cpM C st c src j) (N + 18) (cpV R c src n j)
        (cpM C st c src j) 1 :=
      (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (n - j)) (vy := 0) L.l5 (by omega) (by omega)
        (by rw [Function.update_of_ne (by decide)]; exact cpV_31 R c src n j) (by rw [Function.update_self])
        (by
          rw [o0, tk_eq (by omega) (by decide)]
          simp only [decide_eq_false_iff_not]; omega)))).mono
      (fun _ _ h => h) (fun _ h => h) (upd_keep (cpV_0 h0 c src n j)) (fun _ h => h)
    have B1 := RunC.snoc B0 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN (src + j))
      (val := (C.m (ofN (src + j))).zeroExtend 64)
      L.l6 (by omega) (by omega) (by decide) (cpV_30 R c src n j)
      (by rw [add0]; exact g.encR1 hs1 hs2)
      (fun mem h => by rw [add0, g.encRd h.1 hs1 hs2])) (by rw [add0]; exact g.encQ hs1 hs2))
    have hX := hdst j hjn
    have hW : writable C.m C.a (ofN (c + j)) := wOf hw hX
    have B2 := RunC.snoc B1 (RunC.f2 (ssz_encode_value.E.sb (M' := cpM C st c src (j + 1))
      (vb := ofN (c + j)) (vr := (C.m (ofN (src + j))).zeroExtend 64)
      L.l7 (by omega) (by omega) (by rw [Function.update_of_ne (by decide)]; exact cpV_29 R c src n j)
      (by rw [Function.update_self])
      (by rw [add0]; exact (g.adm.writePerm _ hW).2)
      (fun mem h => by rw [add0, ze8]; exact cpM_step g hw (by omega) hX h))
      (Footprint.ok_write _ _ fun i hi _ _ => by
        have : i = 0 := by simp [Width.bytes] at hi; omega
        subst this
        rw [BitVec.add_zero, add0]; exact hW))
    have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (c + j)) (val := ofN (c + (j + 1)))
      L.l8 (by omega) (by omega) (by decide)
      (by rw [Function.update_of_ne (by decide)]; exact cpV_29 R c src n j)
      (by rw [← Nat.add_assoc]; exact addN _ 1)))
    have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (src + j)) (val := ofN (src + (j + 1)))
      L.l9 (by omega) (by omega) (by decide)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact cpV_30 R c src n j)
      (by rw [← Nat.add_assoc]; exact addN _ 1)))
    have B5 := RunC.snoc B4 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (n - j)) (val := ofN (n - (j + 1)))
      L.l10 (by omega) (by omega) (by decide)
      (by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact cpV_31 R c src n j)
      (by rw [decN (by omega) (by omega), Nat.sub_sub])))
    have B6 := RunC.snoc B5 (RunC.f1 (ssz_encode_value.E.jump (T := N + 14) L.l11 (by omega) (by omega)
      (by
        have := pcBack 0xffffffffffffffee (N := N + 32) (k := 18) (by decide) (by decide) (by omega) (by omega)
        rw [show N + 32 - 18 = N + 14 by omega] at this
        exact this)))
    refine ((B6.mono (fun _ _ h => h) (fun _ h => h) (cpV_step h16 c src n j _) (fun _ h => h)).trans
      (ih (j + 1) (by omega) (by omega))).le (by omega)

/-- `COPY_IN` at `N`: in write mode the byte loop adds the store `(c, bytesAt src n)`; in
measure mode nothing is stored. -/
theorem copyIn {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (h29 : R 29 = none) (h30 : R 30 = none)
    (h31 : R 31 = none) (d16 : d ≠ 16) (d0 : d ≠ 0) (l29 : l ≠ 29) (l30 : l ≠ 30) (l16 : l ≠ 16)
    {c src n : Nat} (h9 : R 9 = some (ofN C.a.ctx)) (h7 : R 7 = some (ofN src)) (hd : R d = some (ofN c))
    (hl : R l = some (ofN n)) (hn : n < 2 ^ 64) {st : DState}
    (hW : writes C.m C.a = true → c + n ≤ 2 ^ 64 ∧ (∀ j < n, VR C (ofN (c + j))) ∧
      ∀ j < n, pos C.m C.a ≤ src + j ∧ src + j < endAddr C.m C.a) :
    RunC C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 0x22) R (cpM C st c src n) (7 * n + 6) := by
  have sp := L.span
  have ev := L.even
  have sm := L.small
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := R) (M := fun mem => Frm C mem ∧ Cur C st mem)
    (vb := ofN C.a.ctx) (val := ofN (ctxWrite C.m C.a.ctx)) L.l0 (by omega) (by omega) (by decide) h9
    (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide)))
    (fun mem h => g.wrRd h.1)) (g.roQ (g.ctxRO (k := 16) (by decide)))
  have keep16 : ∀ x v, R x = some v →
      Function.update (Function.update R 16 (some (ofN (ctxWrite C.m C.a.ctx)))) 0 (some 0) x = some v := by
    intro x v hx
    have e1 := upd_keep (w := ofN (ctxWrite C.m C.a.ctx)) h16 x v hx
    exact upd_keep (w := 0) (by rw [Function.update_of_ne (by decide)]; exact h0) x v e1
  rcases g.ctxW01 with w0 | w1
  · have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, w0] at e; exact absurd e (by decide)
    have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := N + 0x22)
      (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) L.l1 (by omega) (by omega)
      (by rw [Function.update_of_ne (by decide), Function.update_self])
      (by rw [Function.update_self]) (by rw [w0]; decide) (pcAdd (k := 0x1e) (by omega)))))
    refine (S2.mono (fun _ _ h => h) (fun _ h => h) keep16 ?_).le (by omega)
    intro mem ⟨F, cu⟩
    exact ⟨F, cu.measure hw rfl rfl⟩
  · have hw : writes C.m C.a = true := g.writes_iff.mpr w1
    obtain ⟨hfit, hdst, hsrc⟩ := hW hw
    have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF
      (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) L.l1 (by omega) (by omega)
      (by rw [Function.update_of_ne (by decide), Function.update_self])
      (by rw [Function.update_self]) (by rw [w1]; decide))))
    have S2' : RunC C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 8) R
        (fun mem => Frm C mem ∧ Cur C st mem) 2 :=
      S2.mono (fun _ _ h => h) (fun _ h => h) keep16 (fun _ h => h)
    have S3 := RunC.snoc S2' (RunC.f1 (ssz_encode_value.E.mv (vy := ofN c) L.l2 (by omega) (by omega)
      (by decide) hd))
    have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN src) L.l3 (by omega) (by omega)
      (by decide) (by rw [Function.update_of_ne (by decide)]; exact h7)))
    have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN n) L.l4 (by omega) (by omega)
      (by decide) (by rw [Function.update_of_ne l30, Function.update_of_ne l29]; exact hl)))
    have S5' : RunC C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 14) (cpV R c src n 0)
        (cpM C st c src 0) 5 := by
      refine S5.mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h) ?_
      intro mem ⟨F, cu⟩
      refine ⟨F, cu.ext rfl rfl fun x => ?_⟩
      show lastStore (st.writes ++ [(c, bytesAt C.m src 0)]) x = lastStore st.writes x
      rw [lastStore_copy, if_neg (by omega)]
    have Lp := copyLoop g L (R := R) h0 h16 hw (st := st) hn hfit hdst hsrc n 0 (by omega) (by omega)
    refine ((S5'.trans Lp).mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
    intro x v hx
    unfold cpV
    by_cases e31 : x = 31
    · subst e31; rw [h31] at hx; cases hx
    rw [Function.update_of_ne e31]
    by_cases e30 : x = 30
    · subst e30; rw [h30] at hx; cases hx
    rw [Function.update_of_ne e30]
    by_cases e29 : x = 29
    · subst e29; rw [h29] at hx; cases hx
    rw [Function.update_of_ne e29]
    exact hx

end

end Ssz.RISCV64.ssz_decode_value
