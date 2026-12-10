import SszProofs.RISCV64.ssz_build_proof.CallS2

/-! `ssz_build_proof`: the head of the mixin turn (0xbfc to the `bne` at 0xc12): `t0` :=
`t − 1`, the index bit `t − 1`, `s9` += 1 and the address of the node of the turn. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Reference (idxBit)

local notation "ofN" => BitVec.ofNat 64

theorem dec1 {x : Nat} (h : 1 ≤ x) (hx : x < 2 ^ 64) : ofN x + 0xffffffffffffffff = ofN (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_of hx, toNat_of (by omega)]
  have : (0xffffffffffffffff : Addr).toNat = 2 ^ 64 - 1 := rfl
  rw [this]; omega

theorem srl_val {x n : Nat} (hx : x < 2 ^ 64) (hn : n < 64) : Alu.eval .srl (ofN x) (ofN n) = ofN (x >>> n) := by
  show ofN x >>> ((ofN n).setWidth 6).toNat = _
  have e : ((ofN n).setWidth 6).toNat = n := by
    rw [BitVec.toNat_setWidth, toNat_of (by omega)]; omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have hl : x >>> n < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [BitVec.toNat_ushiftRight, toNat_of hx, toNat_of hl]

theorem and1_val {y : Nat} (hy : y < 2 ^ 64) : ofN y &&& 0x1 = ofN (y % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_of hy, toNat_of (by omega)]
  show y &&& 1 = y % 2
  rw [Nat.and_one_is_mod]

theorem node_val {x br : Nat} (hx : x < 64) (hbr : br < 2 ^ 64) :
    ofN x <<< (5 : BitVec 6).toNat + ofN br = ofN (32 * x + br) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_of (by omega), toNat_of hbr, BitVec.toNat_ofNat]
  rw [show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq, show 2 ^ 5 = 32 from rfl,
    Nat.mod_eq_of_lt (show x * 32 < 2 ^ 64 by omega)]
  congr 1; omega

theorem node_val2 {x br : Nat} : ofN (32 * x + br) + 0x18 = ofN (br + 24 + 32 * x) := by
  rw [show (0x18 : Addr) = ofN 24 from rfl, ← BitVec.ofNat_add]; congr 1; omega

section
variable {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

theorem andiRv {dst x : Reg} {imm vx val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.andi dst x imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (he : vx &&& imm = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  rw [← he]; exact andiR listed hN even hd hd0 hx

theorem aluRv {o : Alu} {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.alu o dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : o.eval vx vy = val) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) 4] 1 := by
  rw [← he]; exact aluR listed hN even hd hd0 hx hy

end

/-- The registers after the head of the mixin turn. -/
def viewM (m : Bytes) (a : Args) (e : Env) (lv w used : Nat) (mx : Addr) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (18, ofN lv), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a)), (25, ofN (used + 1)),
    (26, ofN w), (5, ofN (dD m a - used - 1)), (7, ofN (idxBit (index m a) (dD m a - used - 1))),
    (28, ofN (nodeAt m a used)), (6, mx)]

theorem viewM_K {m : Bytes} {a : Args} {e : Env} {lv w used : Nat} {mx : Addr} :
    ∀ x v, viewK m a e lv w (used + 1) x = some v → viewM m a e lv w used mx x = some v := by
  unfold viewK viewM; wkr

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
/-- The head of the mixin turn. -/
theorem mixHead (ent : entry m a) (adm : Adm b e m a) (h : Cr b e m a P lv w i s used acc u) (hu : used < dD m a) {mx : Addr} :
    RQ Tr e.base u (Q b e m a) 0xbfc [] (Function.update (view31 m a e lv w used) 6 (some mx)) 0xc12 []
      (viewM m a e lv w used mx) [.fetch (e.base + ofN 0xbfc) 2, .fetch (e.base + ofN 0xbfe) 4,
        .fetch (e.base + ofN 0xc02) 2, .fetch (e.base + ofN 0xc04) 4, .fetch (e.base + ofN 0xc08) 2,
        .fetch (e.base + ofN 0xc0a) 2, .fetch (e.base + ofN 0xc0c) 2, .fetch (e.base + ofN 0xc0e) 4] 8 := by
  have := dD_lt m a
  have ix : index m a < 2 ^ 64 := u64_lt _ _
  have bF := (facts ent adm).bF
  have b24 := (facts ent adm).b24
  have C : RQ Tr e.base u (Q b e m a) 0xbfc [] (Function.update (view31 m a e lv w used) 6 (some mx)) _ _ _ _ _ :=
    (((((((q1 hfq (addiRv (base := e.base) (c0 := u) (R := Function.update (view31 m a e lv w used) 6 (some mx)) at_ec (by imgB) (by decide) rfl (by decide) rfl
      (dec1 (x := dD m a - used) (by omega) (by omega)))).trans
    (q1 hfq (aluRv at_ee (by imgB) (by decide) rfl (by decide) rfl rfl
      (srl_val (x := index m a) (n := dD m a - used - 1) ix (by omega))))).trans
    (q1 hfq (addiRv at_f2 (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add used 1).symm))).trans
    (q1 hfq (subRv at_f4 (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of (show used + 1 ≤ dD m a by omega)
      (by omega))))).trans
    (q1 hfq (slliR at_f8 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_fa (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_fc (by imgB) (by decide) rfl (by decide) rfl node_val2))).trans
    (q1 hfq (andiRv at_fe (by imgB) (by decide) rfl (by decide) rfl (and1_val (Nat.lt_of_le_of_lt
      (Nat.shiftRight_le _ _) ix))))
  exact RQ.weaken C (by unfold viewM idxBit nodeAt; rw [show dD m a - (used + 1) = dD m a - used - 1 by omega,
    show dD m a - 1 - used = dD m a - used - 1 by omega]; wkr)

end

end Ssz.RISCV64.ssz_build_proof
