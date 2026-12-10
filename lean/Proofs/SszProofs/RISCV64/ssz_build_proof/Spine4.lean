import SszProofs.RISCV64.ssz_build_proof.Spine3

/-! `ssz_build_proof`: the right turns of the spine loop (`stepR0` in pass 0, `stepR1` in pass 1 with the call of `ssz_subtree_root`). -/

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

theorem viewLo_sp (m : Bytes) (a : Args) (e : Env) (lv w used lo d cnt bit P : Nat) :
    ∀ x v, viewLo m a e lv w (used + 1) lo d x = some v → viewSp m a e lv w used lo d cnt bit P x = some v := by
  have hK : ∀ x v, viewK m a e lv w (used + 1) x = some v → viewSp m a e lv w used lo d cnt bit P x = some v := by
    unfold viewK viewSp; wkr
  intro x v hx
  unfold viewLo at hx
  by_cases h29 : x = 29
  · subst h29; simp only [Function.update_self, Option.some.injEq] at hx; subst hx; unfold viewSp; rfl
  · rw [Function.update_of_ne h29] at hx
    by_cases h6 : x = 6
    · subst h6; simp only [Function.update_self, Option.some.injEq] at hx; subst hx; unfold viewSp; rfl
    · rw [Function.update_of_ne h6] at hx
      exact hK x v hx

/-- The two frame words after the advance. -/
theorem spMem (big : 208 ≤ (e.cpu.reg 2).toNat) (M : Memory) (W : List (Addr × Addr)) (x y : Addr) :
    (writes M (W ++ [(sp1 e + 0x60, x)] ++ [(sp1 e + 0x58, y)])).read64 (sp1 e + 0x60) = x ∧
    (writes M (W ++ [(sp1 e + 0x60, x)] ++ [(sp1 e + 0x58, y)])).read64 (sp1 e + 0x58) = y := by
  refine ⟨?_, snoc_hit _ _ _ _⟩
  rw [snoc_miss _ _ (fr_sepL (e := e) big (y := sp1 e + 0x60) (x := sp1 e + 0x58) (j := 88) (k := 96) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]

theorem inSp {k : Nat} (hk : k ≤ 32) : Ssz.Contract.L0.InSpineLevel (spM k) (2 * k) k := by
  have e1 : spM k = Ssz.Reference.spineLo k := by unfold spM; rw [if_pos hk]
  refine ⟨hk, le_refl _, by rw [e1], ?_, by rw [e1]; simp⟩
  rw [e1, Ssz.Reference.spineLo_succ, Nat.pow_mul]

theorem depthSpine_eq : depthSpine = 64 := by unfold depthSpine; rfl

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

theorem k32_of_lt (h : AtSp b e m a P lv w i s used acc k u) (hc : spM k < (refL m a i s).count) : k ≤ 32 := by
  by_contra hh
  obtain rfl : k = 33 := by have := h.hk; omega
  rw [spM_33] at hc
  have := (refL_lt h.cr.st).2.2.2.2
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A right turn in pass 0 (bit 1): `lo` and `d` advance. -/
theorem stepR0 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : AtSp b e m a 0 lv w i s used acc k u) (hu : used < dD m a) (hc : spM k < (refL m a i s).count)
    (hbit : bitM m a used = 1) :
    ∃ t A n, Seg e.base e.cpu.mem u 0 t 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 24 ∧
      AtSp b e m a 0 lv w i s (used + 1) acc (k + 1) t := by
  have hk := k32_of_lt h hc
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  obtain ⟨A0, R0⟩ := spGo ent adm hb h hu hc
  obtain ⟨A1, R1, R1', hR⟩ := spAdv (W := []) (lv := lv) (w := w) (m := m) (a := a) adm hb h.cr.auth (used' := used + 1) hk
  have R := ((R0.trans (q1 hfq (brT (T := 0xde0) at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_true (by rw [hbit]; decide))
    (by decide)))).trans
    (q1 hfq (brT (T := 0xe02) at_2d0 (by imgB) (by decide) rfl rfl (by decide) (by decide)))).trans
    (R1'.strengthen (viewLo_sp m a e lv w used _ _ _ _ _))
  obtain ⟨t, g, st⟩ := R.1 h.cr.placed u (h.cr.start h.pc)
  have cr := h.cr.frame ent adm hb hs st (used' := used + 1) hR (fun y hy => by
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨96, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩) (by omega) (fun h1 => absurd h1 (by decide))
  have hm := spMem big u.mem [] (ofN (spM (k + 1))) (ofN (2 * (k + 1)))
  rw [← st.mem] at hm
  exact ⟨t, _, 11 + 1 + 1 + (if k < 32 then 9 else 10), Seg.lift h.cr.auth g, R.2, by split_ifs <;> omega, cr, st.pc, hm.1, hm.2, h.hd, by omega, fun h1 => absurd h1 (by decide)⟩

end

end Ssz.RISCV64.ssz_build_proof
