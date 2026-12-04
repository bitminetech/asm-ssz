import SszProofs.RISCV64.ssz_deserialize_size.ToCall
import SszProofs.RISCV64.ssz_serialize_size.Fin

/-! After the call (linked 0xd82 for a fixed-size root, 0xd9a for a variable-size root): the
status test, the size (`mem_size`, or `cursor.next − 0`), the kind test, the trailing-bytes
test, the size store, and LEAVE 64 from 0xdcc. The blocks run from the CPU after the call
(`c0 = u`) and check each access with a footprint predicate `Qf`. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.RISCV64 (localAt Op)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The registers the code after the call writes, and x0. -/
def Tr2 (x : Reg) : Bool := [0, 5, 6, 10, 23, 28, 30].contains x.toNat

/-- A run after the call whose accesses meet `Qf`. -/
def RF (base : Addr) (u : CPU) (Qf : Access → Prop) (N : Nat) (W : List (Addr × Addr)) (R : Regs) (N' : Nat)
    (W' : List (Addr × Addr)) (R' : Regs) (A : List Access) (n : Nat) : Prop :=
  Run Tr2 base u N W R N' W' R' A n ∧ ∀ x ∈ A, Qf x

section
variable {base : Addr} {u : CPU} {Qf : Access → Prop}

theorem RF.trans {N N1 N2 : Nat} {W W1 W2 : List (Addr × Addr)} {R R1 R2 : Regs} {A1 A2 : List Access}
    {n1 n2 : Nat} (h1 : RF base u Qf N W R N1 W1 R1 A1 n1) (h2 : RF base u Qf N1 W1 R1 N2 W2 R2 A2 n2) :
    RF base u Qf N W R N2 W2 R2 (A1 ++ A2) (n1 + n2) :=
  ⟨h1.1.trans h2.1, fun x hx => (List.mem_append.mp hx).elim (h1.2 x) (h2.2 x)⟩

theorem RF.weaken {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R2 : Regs} {A : List Access} {n : Nat}
    (h : RF base u Qf N W R N' W' R1 A n) (hw : ∀ x v, R2 x = some v → R1 x = some v) :
    RF base u Qf N W R N' W' R2 A n := ⟨h.1.weaken hw, h.2⟩

theorem f1 (hf : ∀ ad k, Qf (.fetch ad k)) {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat}
    (h : Run Tr2 base u N W R N' W' R' [.fetch ad k] 1) : RF base u Qf N W R N' W' R' [.fetch ad k] 1 :=
  ⟨h, fun x hx => by simp at hx; subst hx; exact hf _ _⟩

theorem f2 (hf : ∀ ad k, Qf (.fetch ad k)) {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {ad : Addr} {k : Nat}
    {y : Access} (h : Run Tr2 base u N W R N' W' R' [.fetch ad k, y] 1) (hy : Qf y) :
    RF base u Qf N W R N' W' R' [.fetch ad k, y] 1 :=
  ⟨h, fun x hx => by
    simp at hx; rcases hx with rfl | rfl
    · exact hf _ _
    · exact hy⟩

end

theorem listed_leave : ∀ k, k < 11 → localAt (0xdcc + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (160 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_12c
  | 1, _ => exact at_12e
  | 2, _ => exact at_130
  | 3, _ => exact at_132
  | 4, _ => exact at_134
  | 5, _ => exact at_136
  | 6, _ => exact at_138
  | 7, _ => exact at_13a
  | 8, _ => exact at_13c
  | 9, _ => exact at_13e
  | 10, _ => exact at_140

/-- LEAVE 64 from 0xdcc. -/
theorem leaveRun {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0xdcc) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 160)) (big : 160 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t (leaveAcc base 0xdcc sp) 13 [] ∧
      t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧ t.reg 2 = sp ∧
      (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧
      (∀ x, x ≠ 2 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem :=
  Ssz.RISCV64.FrameMacros.leave (F := 160) sp placed auth pc (by imgS) (by decide) (by decide) (by decide)
    (by omega) spA spNow listed_leave at_142 at_144 canR

section
variable {base : Addr} {u : CPU} {Qf : Access → Prop} (hf : ∀ ad k, Qf (.fetch ad k))
include hf

/-- Label 89 with a refusal `c ≠ 0`: to LEAVE. -/
theorem t89err {W : List (Addr × Addr)} {R : Regs} {c : Nat} (h10 : R 10 = some (ofN c)) (h0 : R 0 = some 0)
    (hc : c ≠ 0) (hc64 : c < 2 ^ 64) :
    ∃ A, RF base u Qf 0xdc0 W R 0xdcc W R A 1 :=
  ⟨_, f1 hf (brT at_120 (by imgS) (by decide) h10 h0
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkN hc64 (by decide)]; simp [hc]) (T := 0xdcc) (by decide))⟩

/-- Label 88 (`li a0, 0`), label 89 and the size store: to LEAVE. -/
theorem t88 {W : List (Addr × Addr)} {R : Regs} {sz : Addr} {v : Addr} (h20 : R 20 = some sz)
    (h23 : R 23 = some v) (h0 : R 0 = some 0) (al : (sz + 0x0).toNat % 8 = 0) (cw : u.mem.canWrite (sz + 0x0) 8 = true)
    (hw : Qf (.write (sz + 0x0) .double)) :
    ∃ A, RF base u Qf 0xdbe W R 0xdcc (W ++ [(sz + 0x0, v)]) (Function.update (Function.update R 10 (some 0)) 10 (some 0)) A 5 :=
  ⟨_, ((((f1 hf (liR (Tr := Tr2) at_11e (by imgS) (by decide) rfl (by decide))).trans
    (f1 hf (brF at_120 (by imgS) (by decide) (vx := 0) (by simp) (by rw [Function.update_of_ne (by decide)]; exact h0)
      (by decide)))).trans
    (f2 hf (store at_122 (by imgS) (by decide) (by rw [Function.update_of_ne (by decide)]; exact h20)
      (by rw [Function.update_of_ne (by decide)]; exact h23) al cw) hw)).trans
    (f1 hf (liR at_126 (by imgS) (by decide) rfl (by decide)))).trans
    (f1 hf (jumpR at_128 (by imgS) (by decide) (T := 0xdcc) (by decide)))⟩

end

/-- `sub dst, x, y`. -/
theorem subR {Tr : Reg → Bool} {base : Addr} {c0 : CPU} {N : Nat} {W : List (Addr × Addr)} {R : Regs}
    {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.base (.sub dst x y))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : vx - vy = val) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (s.reg x - s.reg y) = _; rw [hs x vx hx, hs y vy hy, he]

section
variable {base : Addr} {u : CPU} {Qf : Access → Prop} (hf : ∀ ad k, Qf (.fetch ad k))
include hf

/-- Label 87: the trailing-bytes test, then label 89 (refusal 6) or label 88. Reads the
cursor's `pos` and `ctx.end`. -/
theorem t87 {R : Regs} {sp ctx : Addr} {pos en : Nat} (h2 : R 2 = some sp) (h9 : R 9 = some ctx)
    (h0 : R 0 = some 0) (alP : (sp + 0x20).toNat % 8 = 0) (crP : u.mem.canRead (sp + 0x20) 8 = true)
    (rvP : u.mem.read64 (sp + 0x20) = ofN pos) (qP : Qf (.read (sp + 0x20) .double))
    (alE : (ctx + 0x18).toNat % 8 = 0) (crE : u.mem.canRead (ctx + 0x18) 8 = true)
    (rvE : u.mem.read64 (ctx + 0x18) = ofN en) (qE : Qf (.read (ctx + 0x18) .double))
    (hp : pos < 2 ^ 64) (he : en < 2 ^ 64) :
    (pos ≠ en → ∃ A, RF base u Qf 0xdb2 [] R 0xdc0 []
      (Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6)) A 4) ∧
    (pos = en → ∃ A, RF base u Qf 0xdb2 [] R 0xdbe []
      (Function.update (Function.update (Function.update R 5 (some (ofN pos))) 6 (some (ofN en))) 10 (some 0x6)) A 4) := by
  have B := ((f2 (base := base) hf (load (Tr := Tr2) (W := []) at_112 (by imgS) (by decide) rfl (by decide) h2 alP crP rvP) qP).trans
    (f2 hf (load at_114 (by imgS) (by decide) rfl (by decide) (by rw [Function.update_of_ne (by decide)]; exact h9)
      alE crE rvE) qE)).trans
    (f1 hf (liR at_118 (by imgS) (by decide) rfl (by decide)))
  refine ⟨fun hne => ⟨_, B.trans (f1 hf (brT at_11a (by imgS) (by decide) rfl rfl
      (by rw [tkN hp he]; simp [hne]) (T := 0xdc0) (by decide)))⟩,
    fun heq => ⟨_, B.trans (f1 hf (brF at_11a (by imgS) (by decide) rfl rfl (by rw [tkN hp he]; simp [heq])))⟩⟩

end

end Ssz.RISCV64.ssz_deserialize_size
