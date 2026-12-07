import SszProofs.RISCV64.ssz_build_proof.Tree2

/-! `ssz_build_proof`: one turn of the tree loop, the common part (`rTurn`, 0x9c4 to the pass test
at 0x9f0: `step` += 1, the bit, `q` := 2q + bit, `s9` += 1), and the turn in pass 0 (`turn0`). -/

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

theorem tk_geu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .geu (ofN x) (ofN y) = decide (y ≤ x) := by
  have := ssz_value_level.tk_ltu hx hy
  simp only [Branch.taken] at this ⊢
  rw [this]
  by_cases h : y ≤ x
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem or_val {q bit : Nat} (hb : bit ≤ 1) (hq : 2 * q + 1 < 2 ^ 64) :
    ofN q <<< (1 : BitVec 6).toNat ||| ofN bit = ofN (2 * q + bit) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, toNat_of (by omega), toNat_of (by omega), toNat_of (by omega)]
  rw [show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := bit) (by omega) q
  rw [Nat.pow_one] at this
  rw [Nat.mul_comm q 2]; exact this.symm

section
variable {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

theorem orRv {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.or dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : vx ||| vy = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  rw [← he]; exact orR listed hN even hd hd0 hx hy

end

/-- The stores of a turn. -/
def turnW (e : Env) (step q : Nat) : List (Addr × Addr) :=
  [] ++ [(sp1 e + 0x48, ofN (step + 1))] ++ [(sp1 e + 0x40, ofN q)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
  {acc : List ByteArray} {T step q : Nat} {nodes : List ByteArray} {u : CPU}

/-- The registers at the test of the pass word in a turn. -/
def viewT (m : Bytes) (a : Args) (e : Env) (lv w used T dp step bit q P : Nat) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (18, ofN lv), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a)), (25, ofN (used + 1)),
    (26, ofN w), (5, ofN T), (6, ofN dp), (7, ofN (step + 1)), (28, ofN bit), (29, ofN q), (30, ofN P)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The common part of a turn: 0x9c4 to the test of the pass word at 0x9f0. -/
theorem rTurn (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b)
    (h : At36 b e m a P lv w i s used0 acc T step q nodes u) (hsT : step < T)
    (hsD : step < (refL m a i s).depth) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x9c4 [] (viewK m a e lv w (used0 + step)) 0x9f0
      (turnW e step (qNext m a T step q))
      (viewT m a e lv w (used0 + step) T (refL m a i s).depth step (idxBit (index m a) (T - (step + 1)))
        (qNext m a T step q) P) A 16 := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have hT := h.hT
  have d64 := depth64 m a i s
  have ix : index m a < 2 ^ 64 := u64_lt _ _
  have qlt := h.qlt
  have qp : 2 ^ step ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have bl : idxBit (index m a) (T - (step + 1)) ≤ 1 := by unfold idxBit; omega
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 192) (hk' : k + 8 ≤ 192) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.cr.auth (k := 72) (by omega) (by omega) (ad := sp1 e + 0x48) rfl
  obtain ⟨l2, c2, q2'⟩ := ldF adm hb h.cr.auth (k := 80) (by omega) (by omega) (ad := sp1 e + 0x50) rfl
  obtain ⟨l3, c3, q3'⟩ := ldF adm hb h.cr.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  obtain ⟨l4, c4, q4'⟩ := ldF adm hb h.cr.auth (k := 64) (by omega) (by omega) (ad := sp1 e + 0x40) rfl
  obtain ⟨l5, c5, q5'⟩ := ldF adm hb h.cr.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.cr.auth (k := 72) (by omega) (by omega) (ad := sp1 e + 0x48) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.cr.auth (k := 64) (by omega) (by omega) (ad := sp1 e + 0x40) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x48) = ofN step := h.sW
  have v2 : (writes u.mem []).read64 (sp1 e + 0x50) = ofN T := h.tW
  have v3 : (writes u.mem []).read64 (sp1 e + 0x58) = ofN (refL m a i s).depth := h.dW
  have v4 : (writes u.mem ([] ++ [(sp1 e + 0x48, ofN (step + 1))])).read64 (sp1 e + 0x40) = ofN q := by
    rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 72) 72 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]; exact h.qW
  have v5 : (writes u.mem ([] ++ [(sp1 e + 0x48, ofN (step + 1))] ++ [(sp1 e + 0x40, ofN (qNext m a T step q))])).read64
      (sp1 e + 0x38) = ofN P := by
    rw [snoc_miss _ _ (S (sp1 e + 56) (sp1 e + 64) 64 56 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 56) (sp1 e + 72) 72 56 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]
    exact h.cr.pass
  have C : RQ Tr e.base u (Q b e m a) 0x9c4 [] (viewK m a e lv w (used0 + step)) _ _ _ _ _ :=
    (((((((((((((((q2 hfq (load (base := e.base) (c0 := u) (R := viewK m a e lv w (used0 + step)) at_154 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1').trans
    (q2 hfq (load at_156 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q2 hfq (load at_158 (by imgB) (by decide) rfl (by decide) rfl l3 c3 v3) q3')).trans
    (q1 hfq (brF at_15a (by imgB) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_false (by omega))))).trans
    (q1 hfq (brF at_15e (by imgB) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_false (by omega))))).trans
    (q1 hfq (addiRv at_162 (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add step 1).symm))).trans
    (q2 hfq (store at_164 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q1 hfq (subRv at_166 (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of (show step + 1 ≤ T by omega)
      (by omega))))).trans
    (q1 hfq (aluRv at_16a (by imgB) (by decide) rfl (by decide) rfl rfl
      (srl_val (x := index m a) (n := T - (step + 1)) ix (by omega))))).trans
    (q1 hfq (andiRv at_16e (by imgB) (by decide) rfl (by decide) rfl
      (and1_val (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ix))))).trans
    (q2 hfq (load at_172 (by imgB) (by decide) rfl (by decide) rfl l4 c4 v4) q4')).trans
    (q1 hfq (slliR at_174 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (orRv at_176 (by imgB) (by decide) rfl (by decide) rfl rfl (or_val bl (by omega))))).trans
    (q2 hfq (store at_17a (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (addiRv at_17c (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add (used0 + step) 1).symm))).trans
    (q2 hfq (load at_17e (by imgB) (by decide) rfl (by decide) rfl l5 c5 v5) q5')
  exact ⟨_, RQ.congrW (RQ.weaken C (by unfold viewT; wkr)) rfl⟩

end

end Ssz.RISCV64.ssz_build_proof
