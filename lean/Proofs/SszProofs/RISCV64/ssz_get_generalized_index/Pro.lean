import SszProofs.RISCV64.ssz_get_generalized_index.Loop

/-! The code between ENTER and the loop head, and the code after the loop up to the
store of the index. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 4000000

/-- The view after ENTER: type in a0, path in a1. -/
def entryR (P : Pub) : Regs := regsOf [(0, 0), (10, BitVec.ofNat 64 P.d), (11, BitVec.ofNat 64 P.path)]

theorem hdr_ok {P : Pub} (hg : Good P) {off : Nat} (ho : off ≤ 40) (imm : Addr) (hi : imm.toNat = off) (h8 : off % 8 = 0) :
    RdOk P (BitVec.ofNat 64 P.d + imm) ∧ ∀ m0 M, Ctx P m0 M → (BitVec.ofNat 64 P.d + imm).toNat % 8 = 0 ∧
      m0.canRead (BitVec.ofNat 64 P.d + imm) 8 = true ∧
      M.read64 (BitVec.ofNat 64 P.d + imm) = BitVec.ofNat 64 (u64At P.V (P.d + off)) := by
  have := hg.no; have := hg.nf; have := hg.fs; have := hg.dF; have := hg.dA
  exact ctx_load (Or.inl ⟨by omega, by omega⟩) (by rw [addr_imm _ _ (by omega), hi]) (by omega)

theorem path_ok {P : Pub} (hg : Good P) {off : Nat} (ho : off ≤ 16) (imm : Addr) (hi : imm.toNat = off) (h8 : off % 8 = 0) :
    RdOk P (BitVec.ofNat 64 P.path + imm) ∧ ∀ m0 M, Ctx P m0 M → (BitVec.ofNat 64 P.path + imm).toNat % 8 = 0 ∧
      m0.canRead (BitVec.ofNat 64 P.path + imm) 8 = true ∧
      M.read64 (BitVec.ofNat 64 P.path + imm) = BitVec.ofNat 64 (u64At P.V (P.path + off)) := by
  have := hg.pO; have := hg.pS; have := hg.pF; have := hg.pA
  exact ctx_load (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by rw [addr_imm _ _ (by omega), hi]) (by omega)

theorem add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + a) := by
  rw [BitVec.ofNat_add, BitVec.add_comm]

/-- The root of the walk. -/
def start (P : Pub) : GState := ⟨P.D.root, 1, false, false⟩

theorem pro_seg {P : Pub} (hg : Good P) : RunB P 0x16e8 (entryR P) 0x1714 (headR P 0 (start P)) 15 := by
  have h : RunB P 0x16e8 (entryR P) 0x1714 (regsOf [
      (7, BitVec.ofNat 64 ((BitVec.ofNat 64 P.D.root).toNat * (BitVec.ofNat 64 72).toNat) +
        (BitVec.ofNat 64 P.D.nodesOffset + BitVec.ofNat 64 P.d)),
      (5, BitVec.ofNat 64 P.D.nodesOffset + BitVec.ofNat 64 P.d),
      (6, BitVec.ofNat 64 P.D.fieldsOffset + BitVec.ofNat 64 P.d),
      (28, BitVec.ofNat 64 (pathOffset P.V P.path) + BitVec.ofNat 64 P.path),
      (29, BitVec.ofNat 64 P.cnt), (30, BitVec.ofNat 64 0), (10, BitVec.ofNat 64 1), (13, b2 false),
      (18, b2 false), (0, 0)]) 15 :=
    RunB.of (Run.weaken ((((((((((((((load (val := BitVec.ofNat 64 P.D.nodesOffset) at_18 (by img) (by decide) rfl
        (by decide) rfl (hdr_ok hg (off := 8) (by decide) _ rfl (by decide))).trans
      (addR at_1c (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (load (val := BitVec.ofNat 64 P.D.fieldsOffset) at_1e (by img) (by decide) rfl (by decide) rfl
        (hdr_ok hg (off := 24) (by decide) _ rfl (by decide)))).trans
      (addR at_22 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (load (val := BitVec.ofNat 64 P.D.root) at_24 (by img) (by decide) rfl (by decide) rfl
        (hdr_ok hg (off := 40) (by decide) _ rfl (by decide)))).trans
      (addiR at_28 (by img) (by decide) rfl (by decide) rfl)).trans
      (mulLoR (vy := BitVec.ofNat 64 72) at_2c (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (addR at_30 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (load (val := BitVec.ofNat 64 (pathOffset P.V P.path)) at_32 (by img) (by decide) rfl (by decide) rfl
        (path_ok hg (off := 8) (by decide) _ rfl (by decide)))).trans
      (addR at_36 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (load (val := BitVec.ofNat 64 P.cnt) at_38 (by img) (by decide) rfl (by decide) rfl
        (path_ok hg (off := 16) (by decide) _ rfl (by decide)))).trans
      (addiR at_3c (by img) (by decide) rfl (by decide) rfl)).trans
      (addiR at_3e (by img) (by decide) rfl (by decide) rfl)).trans
      (addiR at_40 (by img) (by decide) rfl (by decide) rfl) |>.trans
      (addiR at_42 (by img) (by decide) rfl (by decide) rfl)) (by unfold entryR; wk)) (le_refl _)
  rw [show BitVec.ofNat 64 P.D.nodesOffset + BitVec.ofNat 64 P.d = BitVec.ofNat 64 P.t0 from add_ofNat _ _,
    show BitVec.ofNat 64 P.D.fieldsOffset + BitVec.ofNat 64 P.d = BitVec.ofNat 64 P.t1 from add_ofNat _ _,
    show BitVec.ofNat 64 (pathOffset P.V P.path) + BitVec.ofNat 64 P.path = BitVec.ofNat 64 P.p0 from add_ofNat _ _,
    naddr_eq P (f := P.D.root) (u64_lt _ _)] at h
  refine h.weaken ?_
  unfold headR vw start Pub.t0 Pub.t1 Pub.p0
  wk

/-- After the loop: the overflow flag set gives `GINDEX_TOO_LARGE`. -/
theorem over_exit (P : Pub) (x : Nat) :
    RunB P 0x1840 (regsOf [(10, BitVec.ofNat 64 x), (18, b2 true), (0, 0)]) 0x1860
      (regsOf [(10, BitVec.ofNat 64 23)]) 2 :=
  RunB.of (Run.weaken ((brT (vx := b2 true) (vy := 0) at_170 (by img) (by decide) rfl rfl (by decide) (by decide)).trans
    (addiR at_18e (by img) (by decide) rfl (by decide) rfl)) (by wk)) (le_refl _)

/-- After the loop: no overflow, on to the store. -/
theorem ok_store (P : Pub) (x : Nat) :
    RunB P 0x1840 (regsOf [(10, BitVec.ofNat 64 x), (18, b2 false), (0, 0)]) 0x1844
      (regsOf [(10, BitVec.ofNat 64 x), (0, 0)]) 1 :=
  RunB.of (Run.weaken (brF (vx := b2 false) (vy := 0) at_170 (by img) (by decide) rfl rfl (by decide)) (by wk))
    (le_refl _)

end Ssz.RISCV64.GG
