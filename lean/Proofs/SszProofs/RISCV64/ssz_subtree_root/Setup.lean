import SszProofs.RISCV64.ssz_subtree_root.States

/-! `ssz_subtree_root` with data in the range (`lo < count`): from the test at 0x143c to the head of
the leaf loop at 0x14b0 (`pathSetup`): the leaf count `m` capped at 2^depth, the frontier and
`h` addresses, the leaf work address in the frame, the leaf work's size word when the level is not
packed, `k := 0`. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeLeaves leafLoop)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

theorem sub_ofN {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) : (ofN x - ofN y : Addr) = ofN (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_of hx, toNat_of (by omega), toNat_of (by omega)]
  omega

theorem sll1 {d : Nat} (hd : d < 64) : Alu.eval .sll (0x1 : Addr) (ofN d) = ofN (2 ^ d) := by
  apply BitVec.eq_of_toNat_eq
  have hj' : (BitVec.setWidth 6 (ofN d)).toNat = d := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 6)]
  have hp : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hd
  show ((0x1 : Addr) <<< (BitVec.setWidth 6 (ofN d)).toNat).toNat = _
  rw [hj', BitVec.toNat_shiftLeft, toNat_of hp]
  show 1 <<< d % 2 ^ 64 = 2 ^ d
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp]

/-- `h` as the code computes it. -/
abbrev rawH (a : Args) (d : Nat) : Addr := (ofN d + 0x1) <<< (5 : BitVec 6).toNat + (ofN a.work + 0x8)

theorem rawH_gen (d w : Nat) (hd : d ≤ 64) (hw : w + 8 + 32 * (d + 1) < 2 ^ 64) :
    ((ofN d + 0x1) <<< (5 : BitVec 6).toNat + (ofN w + 0x8) : Addr) = ofN (w + 8 + 32 * (d + 1)) := by
  have e5 : (5 : BitVec 6).toNat = 5 := rfl
  rw [e5]
  bv_omega

theorem rawH_eq {m : Bytes} {a : Args} (ent : entry m a) : rawH a (dp m a) = ofN (hN m a) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := lay ent
  have d64 := depth_le64 ent
  have eS : sz m a = workSize m a.work := rfl
  rw [e1]
  exact rawH_gen _ _ d64 (by omega)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The view after the cap. -/
def viewK (e : Env) (m : Bytes) (a : Args) : Regs :=
  regsOf [(23, ofN (mm m a)), (0, 0), (2, sp1 e), (9, ofN a.ctx), (18, ofN a.level), (19, ofN (lo m a)),
    (20, ofN (dp m a)), (21, ofN a.work), (22, ofN a.out)]

/-- One view entry replaced by an equal value. -/
theorem wk_head {R : Regs} {l : List (Nat × Addr)} {n : Nat} {v w : Addr} (hn : n < 32)
    (h1 : ∀ x u, regsOf l x = some u → R x = some u) (h2 : R (BitVec.ofNat 5 n) = some v) (e : v = w) :
    ∀ x u, regsOf ((n, w) :: l) x = some u → R x = some u := by
  intro x u hx
  unfold regsOf at hx
  simp only [List.lookup_cons] at hx
  split at hx
  · next he =>
    simp only [Option.some.injEq] at hx
    subst hx
    simp only [beq_iff_eq] at he
    have ex : x = BitVec.ofNat 5 n := by rw [← he]; simp
    rw [ex, h2, e]
  · exact h1 x u hx

theorem tk_geu' {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .geu (ofN x) (ofN y) = decide (y ≤ x) := tk_geu hx hy

/-- The cap of the leaf count. -/
theorem capRun (ent : entry m a) (adm : Adm b e m a) (hlt : lo m a < cnt m a) :
    ∃ A n, n ≤ 8 ∧ RQ Tr e.base e.cpu (Q b e m a) 0x143c (enterWrites e.cpu) (viewB e m a) 0x1484
      (enterWrites e.cpu) (viewK e m a) A n := by
  have F := facts ent adm
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x143c (enterWrites e.cpu) (viewB e m a) 0x146c (enterWrites e.cpu)
      (viewB e m a) [.fetch (e.base + ofN 0x143c) 4] 1 :=
    q1 hf (brT (c := .ltu) (vx := ofN (lo m a)) (vy := ofN (cnt m a)) at_2c (by imgS) (by decide) rfl rfl
      (by rw [tk_ltu F.loLt F.cntLt]; exact decide_eq_true hlt) (by decide))
  have C := (B.trans (q1 hf (subR at_5c (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (liR at_60 (by imgS) (by decide) rfl (by decide)))
  have esub : (ofN (cnt m a) - ofN (lo m a) : Addr) = ofN (cnt m a - lo m a) := sub_ofN (by omega) F.cntLt
  have e40 : (0x40 : Addr) = ofN 64 := rfl
  by_cases h64 : 64 ≤ dp m a
  · have D := C.trans (q1 hf (brT (c := .geu) (vx := ofN (dp m a)) (vy := 0x40) at_64 (by imgS) (by decide) rfl rfl
      (by rw [e40, tk_geu' F.dpLt (by decide)]; exact decide_eq_true h64) (T := 0x1484) (by decide)))
    refine ⟨_, _, by omega, RQ.weaken D ?_⟩
    unfold viewK
    refine wk_head (by decide) (by wkr) rfl ?_
    rw [esub]; unfold mm subtreeLeaves; rw [if_neg (by omega)]
  · have hp : 2 ^ dp m a < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have D := ((C.trans (q1 hf (brF (c := .geu) (vx := ofN (dp m a)) (vy := 0x40) at_64 (by imgS) (by decide) rfl rfl
      (by rw [e40, tk_geu' F.dpLt (by decide)]; exact decide_eq_false h64)))).trans
      (q1 hf (liR at_68 (by imgS) (by decide) rfl (by decide)))).trans
      (q1 hf (aluR at_6a (by imgS) (by decide) rfl (by decide) rfl rfl))
    have es : Alu.eval .sll (0x1 : Addr) (ofN (dp m a)) = ofN (2 ^ dp m a) := sll1 (by omega)
    by_cases hc : cnt m a - lo m a ≤ 2 ^ dp m a
    · have D2 := D.trans (q1 hf (brT (c := .geu) (vx := Alu.eval .sll (0x1 : Addr) (ofN (dp m a)))
        (vy := ofN (cnt m a) - ofN (lo m a)) at_6e (by imgS) (by decide) rfl rfl
        (by rw [es, esub, tk_geu' hp (Nat.lt_of_le_of_lt (Nat.sub_le _ _) F.cntLt)]; exact decide_eq_true hc) (T := 0x1484) (by decide)))
      refine ⟨_, _, by omega, RQ.weaken D2 ?_⟩
      unfold viewK
      refine wk_head (by decide) (by wkr) rfl ?_
      rw [esub]; unfold mm subtreeLeaves; rw [if_pos (by omega), Nat.min_eq_left hc]
    · have D2 := (D.trans (q1 hf (brF (c := .geu) (vx := Alu.eval .sll (0x1 : Addr) (ofN (dp m a)))
        (vy := ofN (cnt m a) - ofN (lo m a)) at_6e (by imgS) (by decide) rfl rfl
        (by rw [es, esub, tk_geu' hp (Nat.lt_of_le_of_lt (Nat.sub_le _ _) F.cntLt)]; exact decide_eq_false hc)))).trans
        (q1 hf (mvR at_72 (by imgS) (by decide) rfl (by decide) rfl))
      refine ⟨_, _, by omega, RQ.weaken D2 ?_⟩
      unfold viewK
      refine wk_head (by decide) (by wkr) rfl ?_
      rw [es]; unfold mm subtreeLeaves; rw [if_pos (by omega), Nat.min_eq_right (by omega)]

end

end Ssz.RISCV64.ssz_subtree_root
