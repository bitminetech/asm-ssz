import SszProofs.RISCV64.ssz_subtree_root.PubExtract
import SszProofs.RISCV64.ssz_build_proof.PubTail
import SszProofs.RISCV64.ssz_build_proof.PubCaseR1
import SszProofs.RISCV64.ssz_build_proof.PubA
import SszProofs.RISCV64.ssz_build_proof.Spine10
import SszProofs.RISCV64.ssz_build_proof.Spine9

/-! `ssz_build_proof` public trace, the spine: block lemmas with exact access lists. -/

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
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree proofSpineRoot)
open Ssz.RISCV64.PubExtract

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU} {W : List (Addr × Addr)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The advance of the loop below the last spine level. -/
theorem spAdvL (adm : Adm b e m a) (hb : 208 ≤ b) (au : Auth e.cpu.mem u.mem) {used' : Nat} (hk32 : k < 32) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xe02 W (viewLo m a e lv w used' (spM k) (2 * k)) 0xd74
      (W ++ [(sp1 e + 0x60, ofN (spM (k + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (k + 1)))]) R A 9 ∧
      ∀ x v, viewK m a e lv w used' x = some v → R x = some v := by
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb au (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb au (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  have sl := spM_lt k
  have hs := spM_succ hk32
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
  exact ⟨_, _, by rw [hs, show 2 * (k + 1) = 2 * k + 2 by omega]; exact R,
    by unfold viewLo viewK; wkr⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The advance of the loop at the last spine level. -/
theorem spAdv32 (adm : Adm b e m a) (hb : 208 ≤ b) (au : Auth e.cpu.mem u.mem) {used' : Nat} :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xe02 W (viewLo m a e lv w used' (spM 32) (2 * 32)) 0xd74
      (W ++ [(sp1 e + 0x60, ofN (spM (32 + 1)))] ++ [(sp1 e + 0x58, ofN (2 * (32 + 1)))]) R A 10 ∧
      ∀ x v, viewK m a e lv w used' x = some v → R x = some v := by
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb au (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb au (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  have sl := spM_lt 32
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
  exact ⟨_, _, by rw [show spM (32 + 1) = 2 ^ 64 - 1 from spM_33]; exact R, by unfold viewLo viewK; wkr⟩

extract_lists spAdvL as spAdvL_acc
extract_lists spAdv32 as spAdv32_acc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- After the call of a right spine turn: the two frame words are reloaded. -/
theorem spLd (adm : Adm b e m a) (hb : 208 ≤ b) {out : CPU} (C : Cr b e m a 1 lv w i s (used + 1) acc out)
    (loW : out.mem.read64 (sp1 e + 0x60) = ofN (spM k)) (dW : out.mem.read64 (sp1 e + 0x58) = ofN (2 * k)) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0xdfe [] (viewK m a e lv w (used + 1)) 0xe02 []
      (viewLo m a e lv w (used + 1) (spM k) (2 * k)) A 2 := by
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb C.auth (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨l2, c2, q2'⟩ := ldF adm hb C.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  have v1 : (writes out.mem []).read64 (sp1 e + 0x60) = ofN (spM k) := loW
  have v2 : (writes out.mem []).read64 (sp1 e + 0x58) = ofN (2 * k) := dW
  exact ⟨_, (q2 hfq (load (base := e.base) (c0 := out) (R := viewK m a e lv w (used + 1)) at_2ee (by imgB) (by decide)
      rfl (by decide) rfl l1 c1 v1) q1').trans
    (q2 hfq (load at_2f0 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')⟩

extract_lists spLd as spLd_acc


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The block of a right turn in pass 1 up to the call of `ssz_subtree_root`. -/
theorem stR1blk (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b)
    (h : AtSp b e m a 1 lv w i s used acc k u) (hu : used < dD m a) (hc : spM k < (refL m a i s).count)
    (hbit : bitM m a used = 1) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xdfa (rangeW e (spM k) (2 * k))
      (viewCall m a e lv w used) A 23 := by
  have hk := k32_of_lt h hc
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have R0 := spGo_acc ent adm hb h hu hc
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb C.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb C.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  have hn3 : 32 * (dD m a - (used + 1)) + a.branch < 2 ^ 64 := by unfold nodeAt at o2; omega
  have R : RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xdfa (rangeW e (spM k) (2 * k)) _ _ _ :=
    (((((((((((R0.trans (q1 hfq (brT (T := 0xde0) at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_true (by rw [hbit]; decide))
    (by decide)))).trans
    (q1 hfq (brF at_2d0 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (by omega)]; exact decide_eq_false (by decide))))).trans
    (q2 hfq (store at_2d4 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (store at_2d6 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (subRv at_2d8 (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of (show used + 1 ≤ dD m a by omega)
      (by omega))))).trans
    (q1 hfq (slliR at_2dc (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_2de (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_2e0 (by imgB) (by decide) rfl (by decide) rfl (node_val3 hu (by omega) hn3)))).trans
    (q1 hfq (mvR at_2e2 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2e4 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_2e6 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2e8 (by imgB) (by decide) rfl (by decide) rfl))
  exact ⟨_, RQ.weaken R (by unfold viewCall; wkr)⟩

extract_lists stR1blk as stR1blk_acc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The block of a left turn at depth 64 in pass 1: the zero node, up to label 37. -/
theorem stL1zblk (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : AtSp b e m a 1 lv w i s used acc 32 u) (hu : used < dD m a) (hc : spM 32 < (refL m a i s).count)
    (hbit : bitM m a used = 0) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xc8a (lenW (nodeAt m a used) 0)
      (viewK m a e lv w (used + 1)) A 24 := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have hn3 : 32 * (dD m a - (used + 1)) + a.branch < 2 ^ 64 := by unfold nodeAt at o2; omega
  have R0 := spGo_acc ent adm hb h hu hc
  obtain ⟨sa0, sc0, sq0, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used) (Or.inr ⟨by omega, by omega⟩) o8
    (ad := ofN (nodeAt m a used) + 0x0) (add0 _)
  obtain ⟨sa1, sc1, sq1, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used + 8) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x8) (BitVec.ofNat_add _ _).symm
  obtain ⟨sa2, sc2, sq2, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used + 16) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x10) (BitVec.ofNat_add _ _).symm
  obtain ⟨sa3, sc3, sq3, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used + 24) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x18) (BitVec.ofNat_add _ _).symm
  have R := ((((((((((((R0.trans (q1 hfq (brF at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_false (by rw [hbit]; decide))))).trans
    (q1 hfq (brF at_28a (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (by omega)]; exact decide_eq_false (by decide))))).trans
    (q1 hfq (subRv at_28e (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of (show used + 1 ≤ dD m a by omega)
      (by omega))))).trans
    (q1 hfq (slliR at_292 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_294 (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_296 (by imgB) (by decide) rfl (by decide) rfl (node_val3 hu (by omega) hn3)))).trans
    (q1 hfq (liR at_298 (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (brF at_29c (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q2 hfq (storeZ at_2a0 (by imgB) (by decide) rfl sa0 sc0) sq0)).trans
    (q2 hfq (storeZ at_2a4 (by imgB) (by decide) rfl sa1 sc1) sq1)).trans
    (q2 hfq (storeZ at_2a8 (by imgB) (by decide) rfl sa2 sc2) sq2)).trans
    (q2 hfq (storeZ at_2ac (by imgB) (by decide) rfl sa3 sc3) sq3)).trans
    (q1 hfq (jumpR at_2b0 (by imgB) (by decide) (T := 0xc8a) (by decide)))
  exact ⟨_, RQ.weaken R (by unfold viewK; wkr)⟩

extract_lists stL1zblk as stL1zblk_acc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The block of a left turn below depth 64 in pass 1 up to the call of `ssz_progressive_root`. -/
theorem stL1blk (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b)
    (h : AtSp b e m a 1 lv w i s used acc k u) (hu : used < dD m a) (hc : spM k < (refL m a i s).count)
    (hbit : bitM m a used = 0) (hk32 : k < 32) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xdda
      ([] ++ [(sp1 e + 0x20, ofN (2 ^ (2 * k) + spM k))] ++ [(sp1 e + 0x28, ofN (2 * k + 2))])
      (viewCall m a e lv w used) A 29 := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have hn3 : 32 * (dD m a - (used + 1)) + a.branch < 2 ^ 64 := by unfold nodeAt at o2; omega
  have hd : 2 * k < 64 := by omega
  have R0 := spGo_acc ent adm hb h hu hc
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb C.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb C.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  have R := (((((((((((((((((R0.trans (q1 hfq (brF at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_false (by rw [hbit]; decide))))).trans
    (q1 hfq (brF at_28a (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (by omega)]; exact decide_eq_false (by decide))))).trans
    (q1 hfq (subRv at_28e (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of (show used + 1 ≤ dD m a by omega)
      (by omega))))).trans
    (q1 hfq (slliR at_292 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_294 (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_296 (by imgB) (by decide) rfl (by decide) rfl (node_val3 hu (by omega) hn3)))).trans
    (q1 hfq (liR at_298 (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (brT (T := 0xdc2) at_29c (by imgB) (by decide) rfl rfl
      (by rw [show (0x40 : Addr) = ofN 64 from rfl, ssz_value_level.tk_ltu (by omega) (by omega)]; exact decide_eq_true hd)
      (by decide)))).trans
    (q1 hfq (liR at_2b2 (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (aluRv at_2b4 (by imgB) (by decide) rfl (by decide) rfl rfl (sll1_val hd)))).trans
    (q1 hfq (addRv at_2b8 (by imgB) (by decide) rfl (by decide) rfl rfl (BitVec.ofNat_add _ _).symm))).trans
    (q2 hfq (store at_2ba (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q1 hfq (addiRv at_2bc (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add _ _).symm))).trans
    (q2 hfq (store at_2c0 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (mvR at_2c2 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2c4 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_2c6 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2c8 (by imgB) (by decide) rfl (by decide) rfl))
  exact ⟨_, RQ.weaken R (by unfold viewCall; wkr)⟩

extract_lists stL1blk as stL1blk_acc

end

end Ssz.RISCV64.ssz_build_proof
