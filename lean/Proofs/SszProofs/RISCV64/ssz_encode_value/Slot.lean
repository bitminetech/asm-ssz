import SszProofs.RISCV64.ssz_encode_value.Exit

/-! The `SER_CHILD` macro up to its `jal` (offsets `N` to `N + 16`): the child slot's three
words at the call's `sp`, then the four argument moves. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The instructions of a `SER_CHILD` at `N`, the slot words from `rp` and `rb`, the node from `rn`. -/
structure CallAt (N : Nat) (rp rb rn : Reg) (fm rel : Addr) : Prop where
  l0 : localAt N = some (.base (.scalar ⟨.store .double rp 2 0x0, 2⟩))
  l1 : localAt (N + 2) = some (.base (.scalar ⟨.store .double rb 2 0x8, 2⟩))
  l2 : localAt (N + 4) = some (.base (.scalar ⟨.addi 17 0 fm, 2⟩))
  l3 : localAt (N + 6) = some (.base (.scalar ⟨.store .double 17 2 0x10, 2⟩))
  l4 : localAt (N + 8) = some (.base (.scalar ⟨.add 11 0 rn, 2⟩))
  l5 : localAt (N + 10) = some (.base (.scalar ⟨.add 10 0 9, 2⟩))
  l6 : localAt (N + 12) = some (.base (.scalar ⟨.add 12 0 2, 2⟩))
  l7 : localAt (N + 14) = some (.base (.scalar ⟨.add 13 0 19, 2⟩))
  l8 : localAt (N + 16) = some (.base (.jal 1 rel))
  target : ofN (N + 16) + rel = ofN 0xc50
  span : N + 20 ≤ imageSpan
  even : N % 2 = 0
  small : N + 20 < 2 ^ 32

/-- The memory at the `jal`: the invariant and the child slot's three words. -/
def SlotM (C : Call) (W : ByteArray) (H : Nat → Prop) (tp tb : Nat) (fm : Addr) : Mp := fun e m' mem =>
  Inv C e m' W H mem ∧ mem.read64 (C.spc + ofN 0) = ofN tp ∧ mem.read64 (C.spc + ofN 8) = ofN tb ∧
    mem.read64 (C.spc + ofN 16) = fm

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

theorem Good.spcStack {k : Nat} (hk : k < 32) : Machine.stack C.B e (C.spc + ofN k) := by
  have hB := g.hB; have big := g.big
  unfold Machine.stack Call.spc; rw [g.sp]; generalize C.sp = sp at *; bv_omega

theorem Good.spcFar {o : Nat} (ho : o ≤ 16) : ∀ k < 11, ∀ i < 8, 8 ≤ (slot C.sp k + ofN i - (C.spc + ofN o)).toNat := by
  intro k hk i hi
  have big := g.big
  unfold slot Call.spc; generalize C.sp = sp at *; bv_omega

theorem Good.spcLoc {o : Nat} (ho : o ≤ 16) :
    ∀ i < 8, 8 ≤ (C.spc + ofN 40 + ofN i - (C.spc + ofN o)).toNat := by
  intro i hi; bv_omega

theorem Good.spcAl {o : Nat} (ho : o % 8 = 0) : (C.spc + ofN o).toNat % 8 = 0 := by
  have big := g.big
  unfold Call.spc; generalize C.sp = sp at *; bv_omega

end

theorem far_words {q : Addr} {o1 o2 : Nat} (h : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) (h2 : o2 < 64) (h1 : o1 < 64) :
    ∀ i < 8, 8 ≤ (q + ofN o1 + ofN i - (q + ofN o2)).toNat := by
  intro i hi; bv_omega

theorem read64_away (mem : Memory) (q a v : Addr) (h : ∀ i < 8, 8 ≤ (q + ofN i - a).toNat) :
    (mem.write64 a v).read64 q = mem.read64 q :=
  Ssz.RISCV64.Bytes.read64_eq _ _ _ fun i hi => Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (h i hi)

theorem off3 (q : Addr) (o i : Nat) : q + ofN o + ofN i = q + ofN (o + i) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- A word store at `spc + o` keeps the invariant and the words at other offsets. -/
theorem stSlot {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop}
    {mem : Memory} (I : Inv C e m' W H mem) {o : Nat} (ho : o ≤ 16) (v : Addr) :
    Inv C e m' W H (mem.write64 (C.spc + ofN o) v) ∧ (mem.write64 (C.spc + ofN o) v).read64 (C.spc + ofN o) = v ∧
      ∀ o', o' ≤ 16 → (o' + 8 ≤ o ∨ o + 8 ≤ o') →
        (mem.write64 (C.spc + ofN o) v).read64 (C.spc + ofN o') = mem.read64 (C.spc + ofN o') := by
  refine ⟨I.stStack g (fun i hi => by rw [off3]; exact g.spcStack (by omega)) (g.spcFar ho) (g.spcLoc ho),
    Ssz.RISCV64.Bytes.read64_write64 _ _ _, fun o' ho' hd => read64_away _ _ _ _ (far_words hd (by omega) (by omega))⟩

theorem qSlot {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {o : Nat} (ho : o ≤ 16) :
    Q C e m' (.write (C.spc + ofN o) .double) :=
  g.qStack true fun i hi => by rw [off3]; exact g.spcStack (by simp [Width.bytes] at hi; omega)

theorem cwSlot {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {o : Nat} (ho : o ≤ 16) :
    e.cpu.mem.canWrite (C.spc + ofN o) 8 = true :=
  g.canWStack fun i hi => by rw [off3]; exact g.spcStack (by omega)

section
variable {C : Call} {N : Nat} {rp rb rn : Reg} {fm rel : Addr} (L : CallAt N rp rb rn fm rel) {R : V}
  {W : ByteArray} {H : Nat → Prop} {tp tb nd : Nat}
include L

/-- The view at the `jal`. -/
def callView (C : Call) (R : V) (fm : Addr) (nd : Nat) : V :=
  upd (upd (upd (upd (upd R 17 fun _ _ => fm) 11 fun _ _ => ofN nd) 10 fun _ _ => ofN C.a.ctx) 12
    fun _ _ => C.spc) 13 fun _ _ => ofN C.a.cursor

theorem slotG (h2 : ∀ e m', Good C e m' → R e m' 2 = some C.spc)
    (h9 : ∀ e m', Good C e m' → R e m' 9 = some (ofN C.a.ctx))
    (h19 : ∀ e m', Good C e m' → R e m' 19 = some (ofN C.a.cursor))
    (hp : ∀ e m', Good C e m' → R e m' rp = some (ofN tp)) (hb : ∀ e m', Good C e m' → R e m' rb = some (ofN tb))
    (hn : ∀ e m', Good C e m' → R e m' rn = some (ofN nd)) (hn17 : rn ≠ 17) :
    RunG C N R (fun e m' => Inv C e m' W H) (N + 16) (callView C R fm nd) (SlotM C W H tp tb fm) 8 := by
  have sm := L.small; have ev := L.even; have sp := L.span
  have e0 : C.spc + 0x0 = C.spc + ofN 0 := rfl
  have e8 : C.spc + 0x8 = C.spc + ofN 8 := rfl
  have e16 : C.spc + 0x10 = C.spc + ofN 16 := rfl
  have S1 := ((G.sd L.l0 (by omega) (by omega) (C := C) (R := R) (M := fun e m' => Inv C e m' W H)
      (vb := C.spc) (vr := fun _ _ => ofN tp)
      (M' := fun e m' mem => Inv C e m' W H mem ∧ mem.read64 (C.spc + ofN 0) = ofN tp) h2 hp
      (fun e m' g => by rw [e0]; exact g.spcAl (by omega))
      (fun e m' g => by rw [e0]; exact cwSlot g (by omega))
      (fun e m' g mem I => by
        rw [e0]; obtain ⟨a1, a2, -⟩ := stSlot g I (o := 0) (by omega) (ofN tp); exact ⟨a1, a2⟩)
      (fun e m' g => by rw [e0]; exact qSlot g (by omega))).trans
    (G.sd L.l1 (by omega) (by omega) (vb := C.spc) (vr := fun _ _ => ofN tb)
      (M' := fun e m' mem => Inv C e m' W H mem ∧ mem.read64 (C.spc + ofN 0) = ofN tp ∧
        mem.read64 (C.spc + ofN 8) = ofN tb)
      h2 hb (fun e m' g => by rw [e8]; exact g.spcAl (by omega))
      (fun e m' g => by rw [e8]; exact cwSlot g (by omega))
      (fun e m' g mem I => by
        rw [e8]; obtain ⟨a1, a2, a3⟩ := stSlot g I.1 (o := 8) (by omega) (ofN tb)
        exact ⟨a1, by rw [a3 0 (by omega) (by omega)]; exact I.2, a2⟩)
      (fun e m' g => by rw [e8]; exact qSlot g (by omega)))).trans
    (G.li L.l2 (by omega) (by omega) (by decide) (N' := N + 6))
  have S2 := ((((S1.trans
    (G.sd L.l3 (by omega) (by omega) (vb := C.spc) (vr := fun _ _ => fm) (M' := SlotM C W H tp tb fm)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h2 e m' g)
      (fun e m' g => by simp [upd])
      (fun e m' g => by rw [e16]; exact g.spcAl (by omega))
      (fun e m' g => by rw [e16]; exact cwSlot g (by omega))
      (fun e m' g mem I => by
        beta_reduce; rw [e16]; obtain ⟨a1, a2, a3⟩ := stSlot g I.1 (o := 16) (by omega) fm
        exact ⟨a1, by rw [a3 0 (by omega) (by omega)]; exact I.2.1, by rw [a3 8 (by omega) (by omega)]; exact I.2.2, a2⟩)
      (fun e m' g => by rw [e16]; exact qSlot g (by omega)))).trans
    (G.mv L.l4 (by omega) (by omega) (by decide) (vy := fun _ _ => ofN nd)
      (fun e m' g => by
        simp only [upd, Function.update_apply, if_neg hn17]; exact hn e m' g))).trans
    (G.mv L.l5 (by omega) (by omega) (by decide) (vy := fun _ _ => ofN C.a.ctx)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h9 e m' g))).trans
    (G.mv L.l6 (by omega) (by omega) (by decide) (vy := fun _ _ => C.spc)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h2 e m' g))).trans
    (G.mv L.l7 (by omega) (by omega) (by decide) (vy := fun _ _ => ofN C.a.cursor) (N' := N + 16)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; exact h19 e m' g))
  exact (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun e m' g mem I => ⟨I.1, by first | exact I.2.1 | (rw [show C.spc + ofN 0 = C.spc from BitVec.add_zero _]; exact I.2.1), I.2.2.1, I.2.2.2⟩)).le (by omega)

end

end Ssz.RISCV64.ssz_encode_value
