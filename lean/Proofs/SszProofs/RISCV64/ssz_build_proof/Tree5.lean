import SszProofs.RISCV64.ssz_build_proof.Tree4

/-! `ssz_build_proof`: a turn of the tree loop in pass 1, up to the call of `ssz_subtree_root` at
0x1a26 (`rTurn1`): the sibling range `((q' xor 1) << (depth − step'), depth − step')` at
`sp + 0x20` and the arguments. -/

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

theorem xor1_val {x : Nat} (hx : x < 2 ^ 64) : ofN x ^^^ 0x1 = ofN (x ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, toNat_of hx, toNat_of (Nat.xor_lt_two_pow hx (by decide))]
  rfl

theorem sll_val {x n : Nat} (hn : n < 64) (hx : x <<< n < 2 ^ 64) :
    Alu.eval .sll (ofN x) (ofN n) = ofN (x <<< n) := by
  show ofN x <<< ((ofN n).setWidth 6).toNat = _
  have e : ((ofN n).setWidth 6).toNat = n := by
    rw [BitVec.toNat_setWidth, toNat_of (by omega)]; omega
  have hx' : x < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq] at hx
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right x (Nat.two_pow_pos n)) hx
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_of hx', toNat_of hx, Nat.mod_eq_of_lt hx]

section
variable {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

theorem xoriR {dst x : Reg} {imm vx val : Addr}
    (listed : localAt N = some (.alui .xori dst x imm)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (he : vx ^^^ imm = val) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (AluI.eval .xori (s.reg x) imm) = _; rw [hs x vx hx, ← he]; rfl

end

/-- The range stores of a turn in pass 1. -/
def sibW (e : Env) (step q lo dp : Nat) : List (Addr × Addr) :=
  turnW e step q ++ [(sp1 e + 0x20, ofN lo)] ++ [(sp1 e + 0x28, ofN dp)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
  {acc : List ByteArray} {T step q : Nat} {nodes : List ByteArray} {u : CPU}

/-- The sibling range of a turn fits in a word and is aligned. -/
theorem sib_facts (hq : q < 2 ^ step) (hsD : step < (refL m a i s).depth) :
    sibLo m a i s T step q < 2 ^ 64 ∧ sibLo m a i s T step q % 2 ^ ((refL m a i s).depth - (step + 1)) = 0 ∧
      qNext m a T step q ^^^ 1 < 2 ^ (step + 1) := by
  have d64 := depth64 m a i s
  have hq' := q_next_lt (m := m) (a := a) (T := T) hq
  have hx : qNext m a T step q ^^^ 1 < 2 ^ (step + 1) :=
    Nat.xor_lt_two_pow hq' (Nat.one_lt_two_pow (by omega))
  unfold sibLo
  rw [Nat.shiftLeft_eq]
  refine ⟨?_, Nat.mul_mod_left _ _, hx⟩
  have e : 2 ^ (step + 1) * 2 ^ ((refL m a i s).depth - (step + 1)) = 2 ^ (refL m a i s).depth := by
    rw [← Nat.pow_add]; congr 1; omega
  have := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos ((refL m a i s).depth - (step + 1)))
  rw [e] at this
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) d64)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A turn in pass 1: 0x19d4 to the `jal ssz_subtree_root` at 0x1a26. -/
theorem rTurn1 (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b)
    (h : At36 b e m a 1 lv w i s used0 acc T step q nodes u) (hsT : step < T)
    (hsD : step < (refL m a i s).depth) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0x19d4 [] (viewK m a e lv w (used0 + step)) 0x1a26
      (sibW e step (qNext m a T step q) (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))) R A 30 ∧
      (∀ x v, viewK m a e lv w (used0 + step + 1) x = some v → R x = some v) ∧
      R 10 = some (ofN (a.scratch + 96)) ∧ R 11 = some (ofN lv) ∧ R 12 = some (sp1 e + 0x20) ∧
      R 13 = some (ofN w) ∧ R 14 = some (ofN (nodeAt m a (used0 + step))) := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have hT := h.hT
  have d64 := depth64 m a i s
  have bF := (facts ent adm).bF
  have b24 := (facts ent adm).b24
  obtain ⟨sl, sa, sx⟩ := sib_facts (m := m) (a := a) (i := i) (s := s) (T := T) h.qlt hsD
  have hq' := q_next_lt (m := m) (a := a) (T := T) h.qlt
  have q2 : 2 ^ (step + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨A0, R0⟩ := rTurn ent adm hb h hsT hsD
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.cr.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.cr.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  have R := ((((((((((((((R0.trans (q1 hfq (brF at_180 (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q1 hfq (xoriR at_184 (by imgB) (by decide) rfl (by decide) rfl (xor1_val (by omega))))).trans
    (q1 hfq (subRv at_188 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of (show step + 1 ≤ (refL m a i s).depth by omega) (by omega))))).trans
    (q1 hfq (aluRv at_18c (by imgB) (by decide) rfl (by decide) rfl rfl (sll_val (by omega) sl)))).trans
    (q2 hfq (store at_190 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (store at_192 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (subRv at_194 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of (show used0 + step + 1 ≤ dD m a by omega) (by omega))))).trans
    (q1 hfq (slliR at_198 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_19a (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used0 + step + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_19c (by imgB) (by decide) rfl (by decide) rfl node_val2))).trans
    (q1 hfq (mvR at_19e (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_1a0 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_1a2 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_1a4 (by imgB) (by decide) rfl (by decide) rfl))
  refine ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr, rfl, rfl, rfl, rfl, ?_⟩
  show some (ofN (a.branch + 24 + 32 * (dD m a - (used0 + step + 1)))) = some (ofN (nodeAt m a (used0 + step)))
  unfold nodeAt
  rw [show dD m a - 1 - (used0 + step) = dD m a - (used0 + step + 1) by omega]

end

end Ssz.RISCV64.ssz_build_proof
