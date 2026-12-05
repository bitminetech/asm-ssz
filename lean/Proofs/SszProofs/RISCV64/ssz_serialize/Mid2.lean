import SszProofs.RISCV64.ssz_serialize.Mid
import SszProofs.RISCV64.ssz_serialize.ToCall

/-! The two ways on from the size check between the calls: `serialized` holds 24 plus the
length (to the second `jal` at linked 0x1154), or not (to `li a0, 1` at 0x115c). -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_serialize.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken Away toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem RQ2.congrW {base : Addr} {e : Env} {m : Bytes} {a : Args} {c0 : CPU} {N N' : Nat}
    {W W1 W2 : List (Addr × Addr)} {R R' : Regs} {A : List Access} {n : Nat}
    (h : RQ2 base e m a c0 N W R N' W1 R' A n) (hw : W1 = W2) : RQ2 base e m a c0 N W R N' W2 R' A n := by
  subst hw; exact h

/-- At the branch. -/
def viewB (a : Args) (P : Pub) (len osz : Nat) : Regs :=
  regsOf ([(5, ofN osz), (6, ofN (len + 24)), (22, ofN len)] ++
    [(0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (19, ofN a.value),
      (20, ofN a.serialized), (21, ofN a.scratch)])

/-- `serialized` is too small: to `li a0, 1`. -/
theorem midSmall (base : Addr) (a : Args) (P : Pub) (len osz : Nat) (hl : len ≤ 2 ^ 56) (ho : osz < 2 ^ 64)
    (hs : osz < len + 24) :
    RunM base a P len osz 0x1132 [] (viewB a P len osz) 0x115c [] (viewB a P len osz) 1 :=
  RunM.ofQ (fun e m c0 g hp M => p1 (brT at_b2 (by imgT) (by decide) rfl rfl
    (by rw [tk_ltu ho (by omega)]; simp; omega) (by decide))) (le_refl _)

/-- `serialized` holds 24 plus the length: the header, `ctx.write`, the cursor and the
arguments, to the second `jal`. -/
theorem midOk (base : Addr) (a : Args) (P : Pub) (len osz : Nat) (hl : len ≤ 2 ^ 56) (ho : osz < 2 ^ 64)
    (hs : len + 24 ≤ osz) :
    RunM base a P len osz 0x1132 [] (viewB a P len osz) 0x1154 (W2 a P len) (viewJ2 a P len) 12 := by
  exact RunM.ofQ (fun e m c0 g hp M => by
    obtain ⟨h1a, h1c, h1q⟩ := mid_hdr g hp M (k := 8) (by omega) (by omega) hs (ad := ofN a.serialized + 0x8) rfl
    obtain ⟨h2a, h2c, h2q⟩ := mid_hdr g hp M (k := 16) (by omega) (by omega) hs (ad := ofN a.serialized + 0x10) rfl
    obtain ⟨⟨w1a, w1c, w1q⟩, ⟨w2a, w2c, w2q⟩⟩ := mid_cw g hp M
    have B1 := (((p1 (base := base) (e := e) (m := m) (a := a) (brF (Tr := Tr2) (c0 := c0) (W := [])
        (R := viewB a P len osz) at_b2 (by imgT) (by decide) rfl rfl
        (by rw [tk_ltu ho (by omega)]; simp; omega))).trans
      (p1 (liR at_b6 (by imgT) (by decide) rfl (by decide)))).trans
      (p2 (store at_b8 (by imgT) (by decide) rfl rfl h1a h1c) h1q)).trans
      (p2 (store at_bc (by imgT) (by decide) rfl rfl h2a h2c) h2q)
    have B2 := ((((B1.trans (p1 (liR at_c0 (by imgT) (by decide) rfl (by decide)))).trans
      (p2 (store at_c2 (by imgT) (by decide) rfl rfl w1a w1c) w1q)).trans
      (p1 (addiR at_c6 (by imgT) (by decide) rfl (by decide) rfl))).trans
      (p2 (store at_ca (by imgT) (by decide) rfl rfl w2a w2c) w2q))
    have B3 := (((B2.trans (p1 (mvR at_cc (by imgT) (by decide) rfl (by decide) rfl))).trans
      (p1 (mvR at_ce (by imgT) (by decide) rfl (by decide) rfl))).trans
      (p1 (mvR at_d0 (by imgT) (by decide) rfl (by decide) rfl))).trans
      (p1 (addiR at_d2 (by imgT) (by decide) rfl (by decide) rfl))
    exact (B3.weaken (by unfold viewJ2 viewB; wk)).congrW (by simp only [W2, List.nil_append, List.append_assoc,
      List.cons_append])) (by decide)

end Ssz.RISCV64.ssz_serialize
