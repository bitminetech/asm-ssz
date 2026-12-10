import SszProofs.RISCV64.ssz_build_proof.MixB3

/-! `ssz_build_proof`: the right turn at a mixin level: `PATH_INTO_MIXIN` when bits remain
(`mixMix`), else the end of the pass (`mixR0` in pass 0; `mixR1` in pass 1, to the call of
`ssz_subtree_root` with the range `(0, depth)`). -/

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
open Ssz.Reference (idxBit valueLevel)
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The right turn with bits left: status `PATH_INTO_MIXIN`. -/
theorem mixMix (ent : entry m a) (adm : Adm b e m a) (h : Cr b e m a P lv w i s used acc u) (hu : used < dD m a)
    (hmx : (refL m a i s).mixin ≠ 0) (hbit : bitM m a used = 1) (hl : dD m a - used - 1 ≠ 0) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xe60 [] R A 16 ∧
      R 2 = some (sp1 e) ∧ R 10 = some (ofN 0x19) := by
  obtain ⟨A0, R0⟩ := r31m ent adm h hu hmx
  have := dD_lt m a
  exact ⟨_, _, ((R0.trans (q1 hfq (brT (T := 0xc46) at_102 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; unfold bitM at this; omega)]; exact decide_eq_true (by have : idxBit (index m a) (dD m a - used - 1) = 1 := hbit; rw [this]; decide))
    (by decide)))).trans
    (q1 hfq (brT (T := 0xe50) at_136 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_ne' (by omega)]; exact decide_eq_true (by simpa using hl)) (by decide)))).trans
    exMixinG, rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The right turn with no bit left in pass 0: label 70. -/
theorem mixR0 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a 0 lv w i s used acc u)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hbit : bitM m a used = 1) (hl : dD m a - used - 1 = 0) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xe1c [] R A 16 ∧
      ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v := by
  obtain ⟨A0, R0⟩ := r31m ent adm h hu hmx
  have := dD_lt m a
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 0 := h.pass
  have R := (((R0.trans (q1 hfq (brT (T := 0xc46) at_102 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; unfold bitM at this; omega)]; exact decide_eq_true (by have : idxBit (index m a) (dD m a - used - 1) = 1 := hbit; rw [this]; decide))
    (by decide)))).trans
    (q1 hfq (brF at_136 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_ne' (by omega)]; exact decide_eq_false (by simpa using hl))))).trans
    (q2 hfq (load at_13a (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brT (T := 0xe1c) at_13c (by imgB) (by decide) rfl rfl (by decide) (by decide)))
  exact ⟨_, _, R, by unfold viewK; wkr⟩

/-- A writable word is apart from a frame word. -/
theorem rd_sep (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) {k x : Nat} (hk : k + 8 ≤ 112)
    (hx : (a.scratch ≤ x ∧ x + 8 ≤ a.scratch + scratchSize m a.scratch) ∨
      (a.branch ≤ x ∧ x + 8 ≤ a.branch + branchSize m a.branch)) :
    ∀ i < 8, 8 ≤ (ofN x + ofN i - (sp1 e + ofN k)).toNat := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  exact ssz_hash_tree_root.sep8 (writable m a) (Machine.stack b e)
    (fun j hj => by have := wr_range ent hx j hj; rwa [BitVec.ofNat_add] at this)
    (fun i hi => fr_stack hb big hk hi) (fun p h1 h2 => (adm.stackApart p h2).2.2 h1)

/-- A read of the memory before some writes, when the writes miss the word. -/
theorem rd_after (M : Memory) {W : List (Addr × Addr)} {y v : Addr} (h : (writes M []).read64 y = v)
    (hap : ∀ w ∈ W, ∀ i < 8, 8 ≤ (y + ofN i - w.1).toNat) : (writes M W).read64 y = v := by
  rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ hap]; exact h

/-- The range stores of the right turn. -/
def rangeW (e : Env) (lo dp : Nat) : List (Addr × Addr) := [] ++ [(sp1 e + 0x20, ofN lo)] ++ [(sp1 e + 0x28, ofN dp)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The right turn with no bit left in pass 1: to the call of `ssz_subtree_root` at 0xc6a. -/
theorem mixR1 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a 1 lv w i s used acc u)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hbit : bitM m a used = 1) (hl : dD m a - used - 1 = 0)
    (hd : (refL m a i s).depth ≠ depthSpine) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xc6a (rangeW e 0 (refL m a i s).depth)
      R A 26 ∧ (∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v) ∧
      R 10 = some (ofN (a.scratch + 96)) ∧ R 11 = some (ofN lv) ∧ R 12 = some (sp1 e + 0x20) ∧
      R 13 = some (ofN w) ∧ R 14 = some (ofN (nodeAt m a used)) := by
  obtain ⟨A0, R0⟩ := r31m ent adm h hu hmx
  have := dD_lt m a
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 1 := h.pass
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l2, c2, v2, q2'⟩ := ldS ent adm h.auth (x := lv + 40) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x28) (BitVec.ofNat_add _ _).symm
  rw [(lvF h.st).2.2.1] at v2
  have v2' : (writes u.mem ([] ++ [(sp1 e + 0x20, 0)])).read64 (ofN lv + 0x28) =
      ofN (refL m a i s).depth := by
    rw [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw j hj => ?_)]
    · exact v2
    · simp only [List.mem_singleton] at hw; subst hw
      have := rd_sep ent adm hb (k := 32) (x := lv + 40) (by omega) (Or.inl ⟨by omega, by omega⟩) j hj
      rw [BitVec.ofNat_add] at this; exact this
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  have dlt := (refL_lt h.st).1
  have R := (((((((((((((R0.trans (q1 hfq (brT (T := 0xc46) at_102 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; unfold bitM at this; omega)]; exact decide_eq_true (by have : idxBit (index m a) (dD m a - used - 1) = 1 := hbit; rw [this]; decide))
    (by decide)))).trans
    (q1 hfq (brF at_136 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_ne' (by omega)]; exact decide_eq_false (by simpa using hl))))).trans
    (q2 hfq (load at_13a (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brF at_13c (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q2 hfq (storeZ at_140 (by imgB) (by decide) rfl s1a s1c) s1q)).trans
    (q2 hfq (load at_142 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2') q2')).trans
    (q1 hfq (mvR at_146 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_148 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_14a (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_14c (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_14e (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (liR at_150 (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (brF at_154 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' dlt]; exact decide_eq_false (fun h => hd (h.trans (by unfold depthSpine; decide))))))).trans
    (q2 hfq (store at_158 (by imgB) (by decide) rfl rfl s2a s2c) s2q)
  exact ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr, rfl, rfl, rfl, rfl, rfl⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The right turn with no bit left in pass 1: to the call of `ssz_progressive_root` at 0xc72. -/
theorem mixR1p (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a 1 lv w i s used acc u)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hbit : bitM m a used = 1) (hl : dD m a - used - 1 = 0)
    (hd : (refL m a i s).depth = depthSpine) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xc72 (rangeW e 0 0)
      R A 26 ∧ (∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v) ∧
      R 10 = some (ofN (a.scratch + 96)) ∧ R 11 = some (ofN lv) ∧ R 12 = some (sp1 e + 0x20) ∧
      R 13 = some (ofN w) ∧ R 14 = some (ofN (nodeAt m a used)) := by
  obtain ⟨A0, R0⟩ := r31m ent adm h hu hmx
  have := dD_lt m a
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 1 := h.pass
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l2, c2, v2, q2'⟩ := ldS ent adm h.auth (x := lv + 40) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x28) (BitVec.ofNat_add _ _).symm
  rw [(lvF h.st).2.2.1] at v2
  have v2' : (writes u.mem ([] ++ [(sp1 e + 0x20, 0)])).read64 (ofN lv + 0x28) =
      ofN (refL m a i s).depth := by
    rw [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw j hj => ?_)]
    · exact v2
    · simp only [List.mem_singleton] at hw; subst hw
      have := rd_sep ent adm hb (k := 32) (x := lv + 40) (by omega) (Or.inl ⟨by omega, by omega⟩) j hj
      rw [BitVec.ofNat_add] at this; exact this
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  have dlt := (refL_lt h.st).1
  have R := (((((((((((((R0.trans (q1 hfq (brT (T := 0xc46) at_102 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; unfold bitM at this; omega)]; exact decide_eq_true (by have : idxBit (index m a) (dD m a - used - 1) = 1 := hbit; rw [this]; decide))
    (by decide)))).trans
    (q1 hfq (brF at_136 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_ne' (by omega)]; exact decide_eq_false (by simpa using hl))))).trans
    (q2 hfq (load at_13a (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brF at_13c (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q2 hfq (storeZ at_140 (by imgB) (by decide) rfl s1a s1c) s1q)).trans
    (q2 hfq (load at_142 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2') q2')).trans
    (q1 hfq (mvR at_146 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_148 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_14a (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_14c (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_14e (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (liR at_150 (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (brT (T := 0xc70) (vy := (0x40 : Addr)) at_154 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' dlt]; exact decide_eq_true (by rw [hd]; unfold depthSpine; decide))
      (by decide)))).trans
    (q2 hfq (storeZ at_160 (by imgB) (by decide) rfl s2a s2c) s2q)
  exact ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr, rfl, rfl, rfl, rfl, rfl⟩

end

end Ssz.RISCV64.ssz_build_proof
