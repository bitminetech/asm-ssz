import SszProofs.RISCV64.ssz_build_proof.Lab38

/-! `ssz_build_proof` at label 38 when `T > depth` and the level is not packed: `PATH_INTO_GAP`
(`r38gap`) or the arguments of `ssz_child_level` (`r38child`, to the `jal` at 0xd54). -/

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

/-- The saturating add of the child index. -/
def satAdd (q base : Nat) : Nat := if q + base < 2 ^ 64 then q + base else 2 ^ 64 - 1

theorem satAdd_lt (q base : Nat) : satAdd q base < 2 ^ 64 := by unfold satAdd; split <;> omega

theorem satAdd_eq {q base : Nat} (h : q + base < 2 ^ 64) : satAdd q base = q + base := by
  unfold satAdd; rw [if_pos h]

/-- The value in t3 after the add, `sltu`, `neg`, `or`. -/
def sumQ (q base : Nat) : Addr :=
  ofN (q + base) ||| (0 - Alu.eval .sltu (ofN (q + base)) (ofN base))

theorem sumQ_eq {q base : Nat} (hq : q < 2 ^ 64) (hb : base < 2 ^ 64) : sumQ q base = ofN (satAdd q base) := by
  unfold sumQ satAdd
  by_cases h : q + base < 2 ^ 64
  · have : ¬ (ofN (q + base) : Addr).toNat < (ofN base : Addr).toNat := by
      rw [toNat_of h, toNat_of hb]; omega
    simp only [Alu.eval, if_neg this, h, ↓reduceIte]
    simp
  · have : (ofN (q + base) : Addr).toNat < (ofN base : Addr).toNat := by
      rw [BitVec.toNat_ofNat, toNat_of hb]; omega
    simp only [Alu.eval, if_pos this, h, ↓reduceIte]
    rw [show (0 - 1 : Addr) = BitVec.allOnes 64 by decide, BitVec.or_allOnes]
    decide

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {base T q dp : Nat} {u : CPU}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- The tests of label 38 up to the test of `q` against `count`. -/
theorem r38q (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hlt : dp < T) (hp : (refL m a i s).mode ≠ 0)
    (qW : u.mem.read64 (sp1 e + 0x40) = ofN q) (bW : u.mem.read64 (sp1 e + 0x60) = ofN base)
    (hq64 : q < 2 ^ 64) (hb64 : base < 2 ^ 64) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xd22 [] (view38 m a e lv w used T dp) 0xd44 []
      (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
        (view38 m a e lv w used T dp) 7
        (some (ofN (refL m a i s).mode))) 28 (some (ofN q))) 31 (some (ofN base)))
        28 (some (sumQ q base))) 29 (some (ofN (refL m a i s).count))) 5 none) A 10 := by
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l1, c1, v1, q1'⟩ := ldS ent adm h.auth (x := lv) (Or.inl ⟨by omega, by omega⟩) lv8
    (ad := ofN lv + 0x0) (add0 _)
  rw [(lvF h.st).1] at v1
  obtain ⟨l2, c2, q2'⟩ := ldF adm hb h.auth (k := 64) (by omega) (by omega) (ad := sp1 e + 0x40) rfl
  have v2 : (writes u.mem []).read64 (sp1 e + 0x40) = ofN q := qW
  obtain ⟨l4, c4, q4'⟩ := ldF adm hb h.auth (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  have v4 : (writes u.mem []).read64 (sp1 e + 0x60) = ofN base := bW
  obtain ⟨l3, c3, v3, q3'⟩ := ldS ent adm h.auth (x := lv + 8) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x8) (BitVec.ofNat_add _ _).symm
  rw [(lvF h.st).2.1] at v3
  have R : RQ Tr e.base u (Q b e m a) 0xd22 [] (view38 m a e lv w used T dp) 0xd44 [] _ _ _ := (((((((((q1 hfq (brF (R := view38 m a e lv w used T dp) at_212 (by imgB) (by decide) rfl rfl
    (by rw [tk_geu hd hT]; exact decide_eq_false (by omega)))).trans
    (q2 hfq (load at_216 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brF at_21a (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (refL_lt h.st).2.2.2.1]; exact decide_eq_false (by simpa using hp))))).trans
    (q2 hfq (load at_21e (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q2 hfq (load at_220 (by imgB) (by decide) rfl (by decide) rfl l4 c4 v4) q4')).trans
    (q1 hfq (addRv at_222 (by imgB) (by decide) rfl (by decide) rfl rfl (BitVec.ofNat_add _ _).symm))).trans
    (q1 hfq (aluRv at_224 (by imgB) (by decide) rfl (by decide) rfl rfl rfl))).trans
    (q1 hfq (subRv at_228 (by imgB) (by decide) rfl (by decide) rfl rfl rfl))).trans
    (q1 hfq (orRv at_22c (by imgB) (by decide) rfl (by decide) rfl rfl rfl))).trans
    (q2 hfq (load at_230 (by imgB) (by decide) rfl (by decide) rfl l3 c3 v3) q3')
  refine ⟨_, RQ.weaken R (fun x v hx => ?_)⟩
  by_cases h5 : x = 5
  · subst h5; simp at hx
  · simp only [Function.update_apply] at hx ⊢
    split_ifs at hx ⊢ <;> simp_all [sumQ]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- `count ≤ q`: `PATH_INTO_GAP`. -/
theorem r38gap (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hlt : dp < T) (hp : (refL m a i s).mode ≠ 0)
    (qW : u.mem.read64 (sp1 e + 0x40) = ofN q) (bW : u.mem.read64 (sp1 e + 0x60) = ofN base)
    (hq64 : q < 2 ^ 64) (hb64 : base < 2 ^ 64) (hc : (refL m a i s).count ≤ q + base) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xd22 [] (view38 m a e lv w used T dp) 0xe60 [] R A 13 ∧
      R 2 = some (sp1 e) ∧ R 10 = some (ofN 0x1b) := by
  obtain ⟨A0, R0⟩ := r38q ent adm hb h hT hd hlt hp qW bW hq64 hb64
  have cl := (refL_lt h.st).2.2.2.2
  have tk : Branch.taken .geu (sumQ q base) (ofN (refL m a i s).count) = true := by
    rw [sumQ_eq hq64 hb64, tk_geu (satAdd_lt q base) cl]
    refine decide_eq_true ?_
    unfold satAdd; split <;> omega
  have Rb := R0.trans (q1 hfq (brT (T := 0xe58) at_234 (by imgB) (by decide) rfl rfl tk (by decide)))
  have Rg := Rb.trans exGapG
  refine ⟨_, _, Rg, ?_, ?_⟩
  · simp only [Function.update_of_ne (show (2 : Reg) ≠ 10 by decide), Function.update_of_ne (show (2 : Reg) ≠ 29 by decide),
      Function.update_of_ne (show (2 : Reg) ≠ 28 by decide), Function.update_of_ne (show (2 : Reg) ≠ 31 by decide),
      Function.update_of_ne (show (2 : Reg) ≠ 7 by decide), Function.update_of_ne (show (2 : Reg) ≠ 5 by decide)]
    unfold view38; rfl
  · simp only [Function.update_self]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
/-- `q < count`: the arguments of `ssz_child_level`. -/
theorem r38child (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hT : T < 2 ^ 64) (hd : dp < 2 ^ 64) (hlt : dp < T) (hp : (refL m a i s).mode ≠ 0)
    (qW : u.mem.read64 (sp1 e + 0x40) = ofN q) (bW : u.mem.read64 (sp1 e + 0x60) = ofN base)
    (hq64 : q < 2 ^ 64) (hb64 : base < 2 ^ 64) (hc : q + base < (refL m a i s).count) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xd22 [] (view38 m a e lv w used T dp) 0xd54
      ([] ++ [(sp1 e + 0x30, ofN (q + base))]) R A 16 ∧ (∀ x v, viewK m a e lv w used x = some v → R x = some v) ∧
      R 10 = some (ofN (a.scratch + 96)) ∧ R 11 = some (ofN lv) ∧ R 12 = some (sp1 e + 0x30) ∧
      R 13 = some (ofN (w + 8)) := by
  obtain ⟨A0, R0⟩ := r38q ent adm hb h hT hd hlt hp qW bW hq64 hb64
  have cl := (refL_lt h.st).2.2.2.2
  have hq : q + base < 2 ^ 64 := by omega
  have se := satAdd_eq hq
  have sq : sumQ q base = ofN (q + base) := by rw [sumQ_eq hq64 hb64, se]
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 48) (by omega) (by omega) (ad := sp1 e + 0x30) rfl
  have R := (((((R0.trans (q1 hfq (brF at_234 (by imgB) (by decide) rfl rfl
    (by rw [sq, tk_geu hq cl]; exact decide_eq_false (by omega))))).trans
    (q2 hfq (store at_238 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q1 hfq (mvR at_23a (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_23c (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_23e (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiRv at_240 (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add w 8).symm))
  exact ⟨_, _, RQ.congrW R (by rw [sq]), by unfold viewK; wkr, rfl, rfl, rfl, rfl⟩

end

end Ssz.RISCV64.ssz_build_proof
