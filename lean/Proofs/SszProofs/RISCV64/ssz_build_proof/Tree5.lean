import SszProofs.RISCV64.ssz_build_proof.Tree4
import SszProofs.RISCV64.ssz_build_proof.CallZ

/-! `ssz_build_proof`: a turn of the tree loop in pass 1, from label 36 to the sibling add and its
carry test at 0xcde. No carry (`rTurn1n`): up to the call of `ssz_subtree_root` at 0xcee, the sibling
range `(base + ((q' xor 1) << (TD − step')), TD − step')` at `sp + 0x20` and the arguments. Carry
(`rTurn1c`): up to the zero copy at 0xcfc, with the table entry address in a2... in t1. -/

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
  {acc : List ByteArray} {base TD T step q : Nat} {nodes : List ByteArray} {u : CPU}

/-- The shifted sibling index fits in a word. -/
theorem sib_facts (hq : q < 2 ^ step) (hsD : step < TD) (TDle : TD ≤ 64) :
    (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 ∧ qNext m a T step q ^^^ 1 < 2 ^ (step + 1) := by
  have hq' := q_next_lt (m := m) (a := a) (T := T) hq
  have hx : qNext m a T step q ^^^ 1 < 2 ^ (step + 1) :=
    Nat.xor_lt_two_pow hq' (Nat.one_lt_two_pow (by omega))
  refine ⟨?_, hx⟩
  rw [Nat.shiftLeft_eq]
  have e : 2 ^ (step + 1) * 2 ^ (TD - (step + 1)) = 2 ^ TD := by
    rw [← Nat.pow_add]; congr 1; omega
  have := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos (TD - (step + 1)))
  rw [e] at this
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) TDle)

set_option maxRecDepth 100000 in
/-- The address of a zero table entry that the carry path computes. -/
theorem zsrc {d : Nat} (hd : d ≤ 64) (hf : (ssz_hash_tree_root.zv e.base).toNat + 2080 ≤ 2 ^ 64) :
    ssz_hash_tree_root.zv e.base + (ofN d <<< (5 : BitVec 6).toNat) =
      ofN ((ssz_hash_tree_root.zv e.base).toNat + 32 * d) := by
  have h1 : ofN d <<< (5 : BitVec 6).toNat = ofN (32 * d) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, toNat_of (by omega), toNat_of (by omega), Nat.shiftLeft_eq]
    have h5 : (5 : BitVec 6).toNat = 5 := by decide
    rw [h5, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [h1, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A turn in pass 1 with no carry: 0xc94 to the `jal ssz_subtree_root` at 0xcee. -/
theorem rTurn1n (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b)
    (h : At36 b e m a 1 lv w i s used0 acc base TD T step q nodes u) (hsT : step < T)
    (hsD : step < TD) (hc : sibLo m a base TD T step q < 2 ^ 64) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xc94 [] (viewK m a e lv w (used0 + step)) 0xcee
      (sibW e step (qNext m a T step q) (sibLo m a base TD T step q) (TD - (step + 1))) R A 33 ∧
      (∀ x v, viewK m a e lv w (used0 + step + 1) x = some v → R x = some v) ∧
      R 10 = some (ofN (a.scratch + 96)) ∧ R 11 = some (ofN lv) ∧ R 12 = some (sp1 e + 0x20) ∧
      R 13 = some (ofN w) ∧ R 14 = some (ofN (nodeAt m a (used0 + step))) := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have hT := h.hT
  have d64 := h.TDle
  have bF := (facts ent adm).bF
  have b24 := (facts ent adm).b24
  obtain ⟨sl, sx⟩ := sib_facts (m := m) (a := a) (T := T) h.qlt hsD h.TDle
  have hq' := q_next_lt (m := m) (a := a) (T := T) h.qlt
  have qp : 2 ^ (step + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨A0, R0⟩ := rTurn ent adm hb h hsT hsD
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.cr.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.cr.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  obtain ⟨l6, c6, q6'⟩ := ldF adm hb h.cr.auth (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨-, -, wb, -⟩ := turn_words (step := step) big u.mem (qNext m a T step q)
  have v6 : (writes u.mem (turnW e step (qNext m a T step q))).read64 (sp1 e + 0x60) = ofN base := by
    rw [wb]; exact h.bW
  have sl' : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 := sl
  have R := (((((((((((((((((R0.trans (q1 hfq (brF at_1b0 (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q1 hfq (xoriR at_1b4 (by imgB) (by decide) rfl (by decide) rfl (xor1_val (by omega))))).trans
    (q1 hfq (subRv at_1b8 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of (show step + 1 ≤ TD by omega) (by omega))))).trans
    (q1 hfq (aluRv at_1bc (by imgB) (by decide) rfl (by decide) rfl rfl (sll_val (by omega) sl')))).trans
    (q2 hfq (load at_1c0 (by imgB) (by decide) rfl (by decide) rfl l6 c6 v6) q6')).trans
    (q1 hfq (addRv at_1c2 (by imgB) (by decide) rfl (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))).trans
    (q1 hfq (subRv at_1c4 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of (show used0 + step + 1 ≤ dD m a by omega) (by omega))))).trans
    (q1 hfq (slliR at_1c8 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_1ca (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used0 + step + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_1cc (by imgB) (by decide) rfl (by decide) rfl node_val2))).trans
    (q1 hfq (brF at_1ce (by imgB) (by decide) rfl rfl (by
      rw [ssz_value_level.tk_ltu hc h.b64]
      exact decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right _ _)))))).trans
    (q2 hfq (store at_1d2 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (store at_1d4 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (mvR at_1d6 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_1d8 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_1da (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_1dc (by imgB) (by decide) rfl (by decide) rfl)))
  refine ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr, rfl, rfl, rfl, rfl, ?_⟩
  show some (ofN (a.branch + 24 + 32 * (dD m a - (used0 + step + 1)))) = some (ofN (nodeAt m a (used0 + step)))
  unfold nodeAt
  rw [show dD m a - 1 - (used0 + step) = dD m a - (used0 + step + 1) by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A turn in pass 1 with a carry: 0xc94 to the zero copy at 0xcfc. -/
theorem rTurn1c (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : At36 b e m a 1 lv w i s used0 acc base TD T step q nodes u) (hsT : step < T)
    (hsD : step < TD) (hc : ¬sibLo m a base TD T step q < 2 ^ 64) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xc94 [] (viewK m a e lv w (used0 + step)) 0xcfc
      (turnW e step (qNext m a T step q)) R A 30 ∧
      (∀ x v, viewK m a e lv w (used0 + step + 1) x = some v → R x = some v) ∧
      R 6 = some (ofN ((ssz_hash_tree_root.zv e.base).toNat + 32 * (TD - (step + 1)))) ∧
      R 14 = some (ofN (nodeAt m a (used0 + step))) := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have hT := h.hT
  have d64 := h.TDle
  have bF := (facts ent adm).bF
  have b24 := (facts ent adm).b24
  obtain ⟨sl, sx⟩ := sib_facts (m := m) (a := a) (T := T) h.qlt hsD h.TDle
  have hq' := q_next_lt (m := m) (a := a) (T := T) h.qlt
  have qp : 2 ^ (step + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨A0, R0⟩ := rTurn ent adm hb h hsT hsD
  obtain ⟨l6, c6, q6'⟩ := ldF adm hb h.cr.auth (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨-, -, wb, -⟩ := turn_words (step := step) big u.mem (qNext m a T step q)
  have v6 : (writes u.mem (turnW e step (qNext m a T step q))).read64 (sp1 e + 0x60) = ofN base := by
    rw [wb]; exact h.bW
  have sl' : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 := sl
  have hW : ∀ y ∈ turnW e step (qNext m a T step q), ∀ j < 8, Machine.stack b e (y.1 + ofN j) := by
    intro y hy j hj
    obtain ⟨k, hk, -, -, he⟩ := turnW_frame _ y hy
    rw [he]; exact fr_stack hb (by have := adm.stackRAM; omega) hk hj
  have hsc : (a.scratch ≤ a.scratch + 96 + 40 ∧ a.scratch + 96 + 40 + 8 ≤ a.scratch + scratchSize m a.scratch) ∨
      (a.branch ≤ a.scratch + 96 + 40 ∧ a.scratch + 96 + 40 + 8 ≤ a.branch + branchSize m a.branch) :=
    Or.inl ⟨by omega, by unfold scratchSize; unfold scr at hs; omega⟩
  have a8 : (a.scratch + 96 + 40) % 8 = 0 := by
    have := (facts ent adm).sA; omega
  obtain ⟨lz, cz, vz0, qz⟩ := ldSW ent adm h.cr.auth hsc a8 hW (ad := ofN (a.scratch + 96) + 0x28)
    (BitVec.ofNat_add _ _).symm
  have vz : (writes u.mem (turnW e step (qNext m a T step q))).read64 (ofN (a.scratch + 96) + 0x28) =
      ssz_hash_tree_root.zv e.base := by
    rw [vz0, show a.scratch + 96 + 40 = a.scratch + 136 by omega, h.cr.inv.ctx.zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, zvB_eq]
  have hbf := ssz_hash_tree_root.base_fit adm
  have zf : (ssz_hash_tree_root.zv e.base).toNat + 2080 ≤ 2 ^ 64 := by
    rw [ssz_hash_tree_root.zv_toNat hbf]; have := span_ge; omega
  have b64 := h.b64
  have hsl : sibLo m a base TD T step q = base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) := rfl
  have ctk : Branch.taken .ltu (ofN (sibLo m a base TD T step q)) (ofN base) = true := by
    have e1 : ofN (sibLo m a base TD T step q) = ofN (sibLo m a base TD T step q - 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have := h.b64
      omega
    rw [e1, ssz_value_level.tk_ltu (x := sibLo m a base TD T step q - 2 ^ 64) (y := base) (by omega) h.b64]
    exact decide_eq_true (by omega)
  have R := ((((((((((((((R0.trans (q1 hfq (brF at_1b0 (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q1 hfq (xoriR at_1b4 (by imgB) (by decide) rfl (by decide) rfl (xor1_val (by omega))))).trans
    (q1 hfq (subRv at_1b8 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of (show step + 1 ≤ TD by omega) (by omega))))).trans
    (q1 hfq (aluRv at_1bc (by imgB) (by decide) rfl (by decide) rfl rfl (sll_val (by omega) sl')))).trans
    (q2 hfq (load at_1c0 (by imgB) (by decide) rfl (by decide) rfl l6 c6 v6) q6')).trans
    (q1 hfq (addRv at_1c2 (by imgB) (by decide) rfl (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))).trans
    (q1 hfq (subRv at_1c4 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of (show used0 + step + 1 ≤ dD m a by omega) (by omega))))).trans
    (q1 hfq (slliR at_1c8 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_1ca (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used0 + step + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_1cc (by imgB) (by decide) rfl (by decide) rfl node_val2))).trans
    (q1 hfq (brT at_1ce (by imgB) (by decide) rfl rfl ctk (T := 0xcf4) (by decide)))).trans
    (q2 hfq (load at_1e4 (by imgB) (by decide) rfl (by decide) rfl lz cz vz) qz)).trans
    (q1 hfq (slliR at_1e8 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_1ea (by imgB) (by decide) rfl (by decide) rfl rfl rfl)))
  refine ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr, ?_, ?_⟩
  · show some (ssz_hash_tree_root.zv e.base + (ofN (TD - (step + 1)) <<< (5 : BitVec 6).toNat)) = _
    rw [zsrc (by omega) zf]
  · show some (ofN (a.branch + 24 + 32 * (dD m a - (used0 + step + 1)))) = some (ofN (nodeAt m a (used0 + step)))
    unfold nodeAt
    rw [show dD m a - 1 - (used0 + step) = dD m a - (used0 + step + 1) by omega]

end

end Ssz.RISCV64.ssz_build_proof
