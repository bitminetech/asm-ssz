import SszProofs.RISCV64.ssz_encode_value.G

/-! The `COPY_OUT` macro at any offset `N`: `cursor.out` moves past `len` bytes from `src`;
in write mode the byte loop stores them at the old `cursor.out`. The walk state grows from
`W` to `W ++ bytesAt src len`; the holes stay `H`.

`ld t0, 0(s3)`, `add t1, t0, a2`, `sd t1, 0(s3)`, `ld t2, 16(s1)`, `beqz t2, 98f`,
`97: beqz a2, 98f`, `lbu t3, 0(a1)`, `sb t3, 0(t0)`, `addi a1, a1, 1`, `addi t0, t0, 1`,
`addi a2, a2, -1`, `j 97b`, `98:`. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

/-- Weaken a view: both sides are `upd` chains over the same view. -/
macro "vw" : tactic => `(tactic| (intro e m' g x v hx; simp only [Ssz.RISCV64.ssz_encode_value.G.upd, Function.update_apply] at hx ⊢; split_ifs at hx ⊢ <;> simp_all))

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

/-- The instructions of `COPY_OUT` at `N`. -/
structure CopyAt (N : Nat) : Prop where
  l0 : localAt N = some (.base (.scalar ⟨.load .double 5 19 0x0, 4⟩))
  l1 : localAt (N + 4) = some (.base (.scalar ⟨.add 6 5 12, 4⟩))
  l2 : localAt (N + 8) = some (.base (.scalar ⟨.store .double 6 19 0x0, 4⟩))
  l3 : localAt (N + 12) = some (.base (.scalar ⟨.load .double 7 9 0x10, 4⟩))
  l4 : localAt (N + 16) = some (.base (.scalar ⟨.branch .eq 7 0 0x16, 4⟩))
  l5 : localAt (N + 20) = some (.base (.scalar ⟨.branch .eq 12 0 0x12, 2⟩))
  l6 : localAt (N + 22) = some (.base (.scalar ⟨.load .byte 28 11 0x0, 4⟩))
  l7 : localAt (N + 26) = some (.base (.scalar ⟨.store .byte 28 5 0x0, 4⟩))
  l8 : localAt (N + 30) = some (.base (.scalar ⟨.addi 11 11 0x1, 2⟩))
  l9 : localAt (N + 32) = some (.base (.scalar ⟨.addi 5 5 0x1, 2⟩))
  l10 : localAt (N + 34) = some (.base (.scalar ⟨.addi 12 12 0xffffffffffffffff, 2⟩))
  l11 : localAt (N + 36) = some (.base (.scalar ⟨.jump 0xfffffffffffffff0, 2⟩))
  span : N + 0x26 ≤ imageSpan
  even : N % 2 = 0
  small : N + 0x26 < 2 ^ 32

/-- The instruction count of `COPY_OUT`. -/
def copySteps (wr : Bool) (len : Nat) : Nat := if wr then 6 + 7 * len else 5

/-- The view of the byte loop at byte `j`. -/
def cpView (R : V) (o src len j : Nat) : V :=
  upd (upd (upd (upd (upd R 6 fun _ _ => ofN (o + len)) 7 fun _ _ => ofN 1) 5 fun _ _ => ofN (o + j))
    11 fun _ _ => ofN (src + j)) 12 fun _ _ => ofN (len - j)

/-- The holes of the byte loop at byte `j`. -/
def cpH (H : Nat → Prop) (ws len j : Nat) : Nat → Prop := fun i => H i ∨ (ws + j ≤ i ∧ i < ws + len)

theorem ze8 (x : BitVec 8) : (x.zeroExtend 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem byte_app (m : Bytes) (W : ByteArray) (src len j : Nat) (hj : j < len)
    (h : W.size + j < (W ++ bytesAt m src len).size) :
    ((W ++ bytesAt m src len)[W.size + j]).toBitVec = m (addr (src + j)) := by
  rw [ByteArray.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]; rfl

theorem ofN_ne0 {x : Nat} (h0 : 0 < x) (h : x < 2 ^ 64) : ofN x ≠ 0 := by
  intro e; have := congrArg BitVec.toNat e; rw [toNat_of h] at this; simp at this; omega

section
variable {C : Call} {N : Nat} (L : CopyAt N) {R : V} {W : ByteArray} {H : Nat → Prop} {src len : Nat}
include L

theorem copy_loop (hw : writes C.m C.a = true) (h0 : ∀ e m', Good C e m' → R e m' 0 = some 0)
    (h28 : ∀ e m', Good C e m' → R e m' 28 = none)
    (hsrc : ∀ i < len, pubRead C.m C.a (addr (src + i)) ∧ ¬Within C.a.cursor 8 (addr (src + i)))
    (hlen : W.size + len ≤ encodedLength C.m C.a) (hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64) :
    ∀ d j, len - j = d → j ≤ len →
      RunG C (N + 20) (cpView R (out C.m C.a + W.size) src len j)
        (fun e m' => Inv C e m' (W ++ bytesAt C.m src len) (cpH H W.size len j))
        (N + 0x26) (cpView R (out C.m C.a + W.size) src len len)
        (fun e m' => Inv C e m' (W ++ bytesAt C.m src len) H) (7 * d + 1) := by
  have hl64 : len < 2 ^ 64 := by omega
  intro d
  induction d with
  | zero =>
    intro j hd hj
    have hj' : j = len := by omega
    rw [hj']
    refine RunG.mono (G.brT L.l5 (by have := L.span; omega) (by have := L.even; omega)
      (vx := fun _ _ => ofN (len - len)) (vy := fun _ _ => 0) (T := N + 0x26)
      (fun e m' g => by simp [cpView, upd, Function.update_apply]) (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply]; exact h0 e m' g)
      (fun _ _ _ => by simp [Branch.taken])
      (by addrEq)) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
    intro e m' g mem I
    exact I.holes fun i h => h.elim id fun h => absurd h.2 (by omega)
  | succ d ih =>
    intro j hd hj
    have hjl : j < len := by omega
    have sm := L.small
    have ev := L.even
    have sp := L.span
    have pj := hsrc j hjl
    have S1 := ((G.brF L.l5 (by omega) (by omega) (R := cpView R (out C.m C.a + W.size) src len j)
      (M := fun e m' => Inv C e m' (W ++ bytesAt C.m src len) (cpH H W.size len j))
      (vx := fun _ _ => ofN (len - j)) (vy := fun _ _ => 0)
      (fun e m' g => by simp [cpView, upd, Function.update_apply])
      (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply]; exact h0 e m' g)
      (fun _ _ _ => by simp only [Branch.taken, beq_eq_false_iff_ne]; exact ofN_ne0 (by omega) (by omega))).trans
      (G.lbu L.l6 (by omega) (by omega) (by decide) (vb := ofN (src + j))
        (val := fun _ _ => (C.m (addr (src + j))).zeroExtend 64)
        (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply])
        (fun e m' g => by
          rw [add0]; exact g.canR (n := 1) fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0; simpa using pj.1)
        (fun e m' g mem I => by rw [add0, I.pub g pj.1 pj.2])
        (fun e m' g => by
          rw [add0]; exact g.qRead (w := .byte) fun i hi => by
            have hi0 : i = 0 := by simp [Width.bytes] at hi; omega
            subst hi0; simpa using pj.1))).trans
      (G.sb L.l7 (by omega) (by omega) (N' := N + 30) (vb := ofN (out C.m C.a + W.size + j))
        (vr := fun _ _ => (C.m (addr (src + j))).zeroExtend 64)
        (M' := fun e m' => Inv C e m' (W ++ bytesAt C.m src len) (fun i => cpH H W.size len j i ∧ i ≠ W.size + j))
        (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply])
        (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply])
        (fun e m' g => by rw [add0, Nat.add_assoc]; exact g.canWOut hw (by omega))
        (fun e m' g mem I => by
          have := I.stOut g hw (i := W.size + j) (by simp [bytesAt_size]; omega)
          rw [add0, Nat.add_assoc, ze8, ← byte_app C.m W src len j hjl (by simp [bytesAt_size]; omega)]
          exact this)
        (fun e m' g => by rw [add0, Nat.add_assoc]; exact g.qOut hw (by omega)))
    have S2 := ((((G.addi L.l8 (by omega) (by omega) (by decide) (C := C) (R := upd (cpView R (out C.m C.a + W.size) src len j) 28 fun _ _ => (C.m (addr (src + j))).zeroExtend 64)
        (M := fun e m' => Inv C e m' (W ++ bytesAt C.m src len) (fun i => cpH H W.size len j i ∧ i ≠ W.size + j)) (v := fun _ _ => ofN (src + j))
        (val := fun _ _ => ofN (src + (j + 1)))
        (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply])
        (fun _ _ _ => by addrEq))).trans
      (G.addi L.l9 (by omega) (by omega) (by decide) (v := fun _ _ => ofN (out C.m C.a + W.size + j))
        (val := fun _ _ => ofN (out C.m C.a + W.size + (j + 1)))
        (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply])
        (fun _ _ _ => by addrEq))).trans
      (G.addi L.l10 (by omega) (by omega) (by decide) (v := fun _ _ => ofN (len - j))
        (val := fun _ _ => ofN (len - (j + 1)))
        (fun e m' g => by simp (config := {decide := true}) [cpView, upd, Function.update_apply])
        (fun _ _ _ => back' (k := 1) rfl (by omega)))).trans
      (G.jump L.l11 (by omega) (by omega) (T := N + 20) (back' (k := 16) rfl (by omega)))
    have S := S1.trans S2
    refine ((RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).trans
      (ih (j + 1) (by omega) (by omega))).le (by omega)
    · unfold cpView
      intro e m' g x v hx
      have := h28 e m' g
      simp only [upd, Function.update_apply] at hx ⊢
      split_ifs at hx ⊢ <;> simp_all [Nat.add_assoc]
    · intro e m' g mem I
      exact I.holes fun i h => by
        rcases h.1 with h1 | h1
        · exact Or.inl h1
        · have h2 := h.2
          exact Or.inr ⟨by omega, h1.2⟩


end

/-! ## Facts of the reference entry -/

theorem ctx_facts {m : Bytes} {a : Args} (he : entry m a) :
    a.ctx % 8 = 0 ∧ a.ctx + 64 ≤ 2 ^ 64 ∧ (ctxWrite m a.ctx = 0 ∨ ctxWrite m a.ctx = 1) ∧
      Apart a.cursor 16 a.ctx 64 := by
  obtain ⟨⟨-, h8, hf, -, -, -, -, hw⟩, -, -, -, -, -, -, ⟨-, hap, -⟩, -⟩ := he
  exact ⟨h8, hf, hw, hap⟩

theorem ctx_pub {m : Bytes} {a : Args} (he : entry m a) {k : Nat} (hk : k + 8 ≤ 24) :
    ∀ i < 8, pubRead m a (addr (a.ctx + k + i)) ∧ ¬Within a.cursor 8 (addr (a.ctx + k + i)) := by
  obtain ⟨-, hf, -, hap⟩ := ctx_facts he
  intro i hi
  have e : (addr (a.ctx + k + i)).toNat = a.ctx + k + i := toNat_of (by omega)
  refine ⟨Or.inr (Or.inl ?_), ?_⟩ <;> unfold Within <;> rw [e]
  · omega
  · unfold Apart at hap; omega

theorem wr_val {m : Bytes} {a : Args} (he : entry m a) :
    ctxWrite m a.ctx = if writes m a then 1 else 0 := by
  obtain ⟨-, -, hw, -⟩ := ctx_facts he
  unfold writes; rcases hw with h | h <;> simp [h]

theorem cur_al {m : Bytes} {a : Args} (he : entry m a) : (ofN a.cursor + 0x0).toNat % 8 = 0 := by
  obtain ⟨-, -, -, -, -, h8, hf, -⟩ := he
  unfold Fits at hf
  rw [add0, toNat_of (by omega)]; exact h8

/-! ## The whole macro -/

section
variable {C : Call} {N : Nat} (L : CopyAt N) {R R' : V} {W : ByteArray} {H : Nat → Prop} {src len : Nat}
include L

theorem copy_out (href : entry C.m C.a) (h0 : ∀ e m', Good C e m' → R e m' 0 = some 0)
    (h9 : ∀ e m', Good C e m' → R e m' 9 = some (ofN C.a.ctx))
    (h19 : ∀ e m', Good C e m' → R e m' 19 = some (ofN C.a.cursor))
    (h11 : ∀ e m', Good C e m' → R e m' 11 = some (ofN src))
    (h12 : ∀ e m', Good C e m' → R e m' 12 = some (ofN len))
    (h28 : ∀ e m', Good C e m' → R e m' 28 = none)
    (hR' : ∀ e m', Good C e m' → ∀ x v, R' e m' x = some v → R e m' x = some v ∧
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 28)
    (hsrc : ∀ i < len, pubRead C.m C.a (addr (src + i)) ∧ ¬Within C.a.cursor 8 (addr (src + i)))
    (hlen : W.size + len ≤ encodedLength C.m C.a) :
    RunG C N R (fun e m' => Inv C e m' W H) (N + 0x26) R'
      (fun e m' => Inv C e m' (W ++ bytesAt C.m src len) H) (copySteps (writes C.m C.a) len) := by
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := href; exact h
  have sm := L.small
  have ev := L.even
  have sp := L.span
  have hsz : (W ++ bytesAt C.m src len).size = W.size + len := by
    rw [ByteArray.size_append, bytesAt_size]
  have S1 := (((G.ld L.l0 (by omega) (by omega) (by decide) (R := R) (M := fun e m' => Inv C e m' W H)
      (vb := ofN C.a.cursor) (val := fun _ _ => ofN (out C.m C.a + W.size)) h19 (fun _ _ _ => cur_al href)
      (fun e m' g => by rw [add0]; exact g.canRCur)
      (fun e m' g mem I => by rw [add0]; exact I.cur64 g)
      (fun e m' g => by rw [add0]; exact g.qCurR)).trans
    (G.add L.l1 (by omega) (by omega) (by decide) (vx := fun _ _ => ofN (out C.m C.a + W.size))
      (vy := fun _ _ => ofN len) (val := fun _ _ => ofN (out C.m C.a + (W ++ bytesAt C.m src len).size))
      (fun e m' g => by simp [upd])
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h12 e m' g)
      (fun _ _ _ => by
        show ofN (out C.m C.a + W.size) + ofN len = ofN (out C.m C.a + (W ++ bytesAt C.m src len).size)
        rw [hsz, ← Nat.add_assoc]; exact (BitVec.ofNat_add _ _).symm))).trans
    (G.sd L.l2 (by omega) (by omega) (vb := ofN C.a.cursor)
      (vr := fun _ _ => ofN (out C.m C.a + (W ++ bytesAt C.m src len).size))
      (M' := fun e m' => Inv C e m' (W ++ bytesAt C.m src len) (cpH H W.size len 0))
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h19 e m' g)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply])
      (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canWCur)
      (fun e m' g mem I => by
        rw [add0]
        refine I.stCur g (by omega) fun i hi hh => ?_
        have hi' : i < W.size := by
          by_contra hc; apply hh; right; rw [hsz] at hi; omega
        exact ⟨hi', fun h => hh (Or.inl h), ByteArray.getElem_append_left hi'⟩)
      (fun e m' g => by rw [add0]; exact g.qCurW))).trans
    (G.ld L.l3 (by omega) (by omega) (by decide) (vb := ofN C.a.ctx) (N' := N + 16)
      (val := fun _ _ => ofN (ctxWrite C.m C.a.ctx))
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h9 e m' g)
      (fun _ _ _ => by
        obtain ⟨h8, hf, -⟩ := ctx_facts href
        rw [show ofN C.a.ctx + 0x10 = ofN (C.a.ctx + 16) by addrEq, toNat_of (by omega)]; omega)
      (fun e m' g => by
        rw [show ofN C.a.ctx + 0x10 = ofN (C.a.ctx + 16) by addrEq]
        exact g.canR fun i hi => (ctx_pub href (k := 16) (by omega) i hi).1)
      (fun e m' g mem I => by
        rw [show ofN C.a.ctx + 0x10 = ofN (C.a.ctx + 16) by addrEq]
        exact I.pub64 g (ctx_pub href (k := 16) (by omega)))
      (fun e m' g => by
        rw [show ofN C.a.ctx + 0x10 = ofN (C.a.ctx + 16) by addrEq]
        exact g.qRead (w := .double) fun i hi => (ctx_pub href (k := 16) (by omega) i hi).1))
  have hwv := wr_val href
  cases hw : writes C.m C.a
  · rw [hw] at hwv
    have S2 := S1.trans (G.brT L.l4 (by omega) (by omega) (T := N + 0x26)
      (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0)
      (fun e m' g => by simp [upd])
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h0 e m' g)
      (fun _ _ _ => by simp [Branch.taken, hwv]) (by addrEq))
    refine (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le (by simp [copySteps])
    · intro e m' g x v hx
      obtain ⟨h1, n5, n6, n7, -, -, -⟩ := hR' e m' g x v hx
      simp only [upd, Function.update_apply, if_neg n5, if_neg n6, if_neg n7]; exact h1
    · intro e m' g mem I; exact I.measure hw H
  · rw [hw] at hwv
    have S2 := S1.trans (G.brF L.l4 (by omega) (by omega) (N' := N + 20)
      (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0)
      (fun e m' g => by simp [upd])
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h0 e m' g)
      (fun _ _ _ => by simp [Branch.taken, hwv]))
    have S3 := (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (R0 := cpView R (out C.m C.a + W.size) src len 0) ?_ (fun _ _ _ _ h => h)).trans
      (copy_loop L hw h0 h28 hsrc hlen hfit len 0 (by omega) (by omega))
    · refine (RunG.mono S3 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)).le
        (by simp [copySteps]; omega)
      intro e m' g x v hx
      obtain ⟨h1, n5, n6, n7, n11, n12, -⟩ := hR' e m' g x v hx
      simp only [cpView, upd, Function.update_apply, if_neg n5, if_neg n6, if_neg n7, if_neg n11, if_neg n12]
      exact h1
    · intro e m' g x v hx
      have a11 := h11 e m' g
      have a12 := h12 e m' g
      simp only [cpView, upd, Function.update_apply] at hx ⊢
      split_ifs at hx ⊢ <;> simp_all [Nat.add_assoc]

end

end Ssz.RISCV64.ssz_encode_value
