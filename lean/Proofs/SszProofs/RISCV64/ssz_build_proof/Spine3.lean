import SszProofs.RISCV64.ssz_build_proof.Spine2

/-! `ssz_build_proof`: the advance of the spine loop (`spAdv`, 0xe02 to 0xd74) and the right turns (`stepR0`, `stepR1`). -/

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
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree)

local notation "ofN" => BitVec.ofNat 64

theorem sll1_val {n : Nat} (hn : n < 64) : Alu.eval .sll (ofN 1) (ofN n) = ofN (2 ^ n) := by
  show ofN 1 <<< ((ofN n).setWidth 6).toNat = _
  have e : ((ofN n).setWidth 6).toNat = n := by
    rw [BitVec.toNat_setWidth, toNat_of (by omega)]; omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
  have h1 : 1 % 2 ^ 64 = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  rw [h1, Nat.one_mul, Nat.mod_eq_of_lt this]

theorem spM_succ {k : Nat} (hk : k < 32) : spM (k + 1) = spM k + 2 ^ (2 * k) := by
  unfold spM
  rw [if_pos (by omega), if_pos (by omega), Ssz.Reference.spineLo_succ, Nat.pow_mul]

theorem spM_33 : spM 33 = 2 ^ 64 - 1 := by unfold spM; rw [if_neg (by omega)]

/-- The registers at the advance of the loop: `lo` in t1, `d` in t4. -/
def viewLo (m : Bytes) (a : Args) (e : Env) (lv w used lo d : Nat) : Regs :=
  Function.update (Function.update (viewK m a e lv w used) 6 (some (ofN lo))) 29 (some (ofN d))

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU} {W : List (Addr × Addr)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The advance of the loop: `lo` := `lo + 2^d` (saturated at `d` = 64), `d` := `d + 2`, back to 0xd74. -/
theorem spAdv (adm : Adm b e m a) (hb : 208 ≤ b) (au : Auth e.cpu.mem u.mem) {used' : Nat} (hk : k ≤ 32) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xe02 W (viewLo m a e lv w used' (spM k) (2 * k)) 0xd74
      (W ++ [(sp1 e + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (k + 1)))]) R A (if k < 32 then 9 else 10) ∧
      ∀ x v, viewK m a e lv w used' x = some v → R x = some v := by
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb au (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb au (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  have sl := spM_lt k
  by_cases hk32 : k < 32
  · have hs := spM_succ hk32
    have s1 := spM_lt (k + 1)
    have hd : 2 * k < 64 := by omega
    have R : RQ Tr e.base u (Q b e m a) 0xe02 W (viewLo m a e lv w used' (spM k) (2 * k)) _ _ _ _ _ :=
      ((((((((q1 hfq (liR (base := e.base) (c0 := u) (R := viewLo m a e lv w used' (spM k) (2 * k)) (W := W) at_2f2
        (by imgB) (by decide) rfl (by decide))).trans
      (q1 hfq (aluRv at_2f4 (by imgB) (by decide) rfl (by decide) rfl rfl (sll1_val hd)))).trans
      (q1 hfq (addRv at_2f8 (by imgB) (by decide) rfl (by decide) rfl rfl (BitVec.ofNat_add _ _).symm))).trans
      (q1 hfq (liR at_2fa (by imgB) (by decide) rfl (by decide)))).trans
      (q1 hfq (brT (T := 0xe14) at_2fe (by imgB) (by decide) rfl rfl
        (by rw [show (0x40 : Addr) = ofN 64 from rfl, ssz_value_level.tk_ltu (by omega) (by omega)]; exact decide_eq_true hd)
        (by decide)))).trans
      (q1 hfq (addiRv at_304 (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add _ _).symm))).trans
      (q2 hfq (store at_306 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
      (q2 hfq (store at_308 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
      (q1 hfq (jumpR at_30a (by imgB) (by decide) (T := 0xd74) (by decide)))
    exact ⟨_, _, by rw [if_pos hk32, hs, show 2 * (k + 1) = 2 * k + 2 by omega]; exact R,
      by unfold viewLo viewK; wkr⟩
  · obtain rfl : k = 32 := by omega
    have R : RQ Tr e.base u (Q b e m a) 0xe02 W (viewLo m a e lv w used' (spM 32) (2 * 32)) _ _ _ _ _ :=
      (((((((((q1 hfq (liR (base := e.base) (c0 := u) (R := viewLo m a e lv w used' (spM 32) (2 * 32)) (W := W) at_2f2
        (by imgB) (by decide) rfl (by decide))).trans
      (q1 hfq (aluRv at_2f4 (by imgB) (by decide) rfl (by decide) rfl rfl (val := 1) (by decide)))).trans
      (q1 hfq (addRv at_2f8 (by imgB) (by decide) rfl (by decide) rfl rfl rfl))).trans
      (q1 hfq (liR at_2fa (by imgB) (by decide) rfl (by decide)))).trans
      (q1 hfq (brF at_2fe (by imgB) (by decide) rfl rfl (by decide)))).trans
      (q1 hfq (liR at_302 (by imgB) (by decide) rfl (by decide)))).trans
      (q1 hfq (addiRv at_304 (by imgB) (by decide) rfl (by decide) rfl rfl))).trans
      (q2 hfq (store at_306 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
      (q2 hfq (store at_308 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
      (q1 hfq (jumpR at_30a (by imgB) (by decide) (T := 0xd74) (by decide)))
    exact ⟨_, _, by rw [if_neg (by omega), spM_33]; exact R, by unfold viewLo viewK; wkr⟩

end

end Ssz.RISCV64.ssz_build_proof
