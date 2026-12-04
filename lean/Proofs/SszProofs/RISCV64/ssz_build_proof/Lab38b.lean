import SszProofs.RISCV64.ssz_build_proof.Lab38

/-! `ssz_build_proof` at label 38 when `T > depth` and the level is not packed: `PATH_INTO_GAP`
(`r38gap`) or the arguments of `ssz_child_level` (`r38child`, to the `jal` at 0x1a52). -/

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
open Ssz.Reference (idxBit treeLoop valueLevel)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {T q dp : Nat} {u : CPU}

set_option maxRecDepth 100000 in
/-- The tests of label 38 up to the test of `q` against `count`. -/
theorem r38q (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hlt : dp < T) (hp : (refL m a i s).mode ≠ 0)
    (qW : u.mem.read64 (sp1 e + 0x40) = ofN q) (hq : q < 2 ^ 64) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x1a30 [] (view38 m a e lv w used T dp) 0x1a42 []
      (Function.update (Function.update (Function.update (view38 m a e lv w used T dp) 7
        (some (ofN (refL m a i s).mode))) 28 (some (ofN q))) 29 (some (ofN (refL m a i s).count))) A 5 := by
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l1, c1, v1, q1'⟩ := ldS ent adm h.auth (x := lv) (Or.inl ⟨by omega, by omega⟩) lv8
    (ad := ofN lv + 0x0) (add0 _)
  rw [(lvF h.st).1] at v1
  obtain ⟨l2, c2, q2'⟩ := ldF adm hb h.auth (k := 64) (by omega) (by omega) (ad := sp1 e + 0x40) rfl
  have v2 : (writes u.mem []).read64 (sp1 e + 0x40) = ofN q := qW
  obtain ⟨l3, c3, v3, q3'⟩ := ldS ent adm h.auth (x := lv + 8) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x8) (BitVec.ofNat_add _ _).symm
  rw [(lvF h.st).2.1] at v3
  exact ⟨_, ((((q1 hfq (brF (R := view38 m a e lv w used T dp) at_1b0 (by imgB) (by decide) rfl rfl
    (by rw [tk_geu hd hT]; exact decide_eq_false (by omega)))).trans
    (q2 hfq (load at_1b4 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brF at_1b8 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (refL_lt h.st).2.2.2.1]; exact decide_eq_false (by simpa using hp))))).trans
    (q2 hfq (load at_1bc (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q2 hfq (load at_1be (by imgB) (by decide) rfl (by decide) rfl l3 c3 v3) q3')⟩

set_option maxRecDepth 100000 in
/-- `count ≤ q`: `PATH_INTO_GAP`. -/
theorem r38gap (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hlt : dp < T) (hp : (refL m a i s).mode ≠ 0)
    (qW : u.mem.read64 (sp1 e + 0x40) = ofN q) (hq : q < 2 ^ 64) (hc : (refL m a i s).count ≤ q) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0x1a30 [] (view38 m a e lv w used T dp) 0x1aac [] R A 7 ∧
      R 2 = some (sp1 e) ∧ R 10 = some (ofN 0x1b) := by
  obtain ⟨A0, R0⟩ := r38q ent adm hb h hT hd hlt hp qW hq
  exact ⟨_, _, (R0.trans (q1 hfq (brT (T := 0x1aaa) at_1c2 (by imgB) (by decide) rfl rfl
    (by rw [tk_geu hq (refL_lt h.st).2.2.2.2]; exact decide_eq_true hc) (by decide)))).trans exGapG, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `q < count`: the arguments of `ssz_child_level`. -/
theorem r38child (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hlt : dp < T) (hp : (refL m a i s).mode ≠ 0)
    (qW : u.mem.read64 (sp1 e + 0x40) = ofN q) (hq : q < 2 ^ 64) (hc : q < (refL m a i s).count) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0x1a30 [] (view38 m a e lv w used T dp) 0x1a52
      ([] ++ [(sp1 e + 0x30, ofN q)]) R A 11 ∧ (∀ x v, viewK m a e lv w used x = some v → R x = some v) ∧
      R 10 = some (ofN (a.scratch + 96)) ∧ R 11 = some (ofN lv) ∧ R 12 = some (sp1 e + 0x30) ∧
      R 13 = some (ofN (w + 8)) := by
  obtain ⟨A0, R0⟩ := r38q ent adm hb h hT hd hlt hp qW hq
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 48) (by omega) (by omega) (ad := sp1 e + 0x30) rfl
  have R := (((((R0.trans (q1 hfq (brF at_1c2 (by imgB) (by decide) rfl rfl
    (by rw [tk_geu hq (refL_lt h.st).2.2.2.2]; exact decide_eq_false (by omega))))).trans
    (q2 hfq (store at_1c6 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q1 hfq (mvR at_1c8 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_1ca (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_1cc (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiRv at_1ce (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add w 8).symm))
  exact ⟨_, _, R, by unfold viewK; wkr, rfl, rfl, rfl, rfl⟩

end

end Ssz.RISCV64.ssz_build_proof
