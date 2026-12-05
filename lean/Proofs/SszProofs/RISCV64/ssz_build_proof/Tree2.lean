import SszProofs.RISCV64.ssz_build_proof.Tree

/-! `ssz_build_proof`: label 35 to label 36 (`tree_entry`, 0x9b4 to 0x9c4): `T` := D − used,
the level's depth, `q` := 0 and `step` := 0 into the frame. -/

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

/-- The stores of label 35. -/
def entW (e : Env) (T dp : Nat) : List (Addr × Addr) :=
  [] ++ [(sp1 e + 0x50, ofN T)] ++ [(sp1 e + 0x58, ofN dp)] ++ [(sp1 e + 0x40, 0)] ++ [(sp1 e + 0x48, 0)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
theorem r35 (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h : Cr b e m a P lv w i s used acc u) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0x9b4 [] (viewK m a e lv w used) 0x9c4
      (entW e (dD m a - used) (refL m a i s).depth) R A 6 ∧
      ∀ x v, viewK m a e lv w used x = some v → R x = some v := by
  have := dD_lt m a
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l2, c2, v2, q2'⟩ := ldS ent adm h.auth (x := lv + 40) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x28) (BitVec.ofNat_add _ _).symm
  rw [(lvF h.st).2.2.1] at v2
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 80) (by omega) (by omega) (ad := sp1 e + 0x50) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  obtain ⟨s3a, s3c, s3q⟩ := st_fr adm hb h.auth (k := 64) (by omega) (by omega) (ad := sp1 e + 0x40) rfl
  obtain ⟨s4a, s4c, s4q⟩ := st_fr adm hb h.auth (k := 72) (by omega) (by omega) (ad := sp1 e + 0x48) rfl
  have R : RQ Tr e.base u (Q b e m a) 0x9b4 [] (viewK m a e lv w used) _ _ _ _ _ :=
    (((((q1 hfq (subRv (base := e.base) (c0 := u) (R := viewK m a e lv w used) at_144 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of h.usedLe (by omega)))).trans
    (q2 hfq (store at_148 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (load at_14a (by imgB) (by decide) rfl (by decide) rfl l2 c2 (rd_after _ v2 (by
      intro w hw j hj
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or, or_false] at hw
      subst hw
      have := rd_sep ent adm hb (k := 80) (x := lv + 40) (by omega) (Or.inl ⟨by omega, by omega⟩) j hj
      rw [BitVec.ofNat_add] at this; exact this))) q2')).trans
    (q2 hfq (store at_14e (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q2 hfq (storeZ at_150 (by imgB) (by decide) rfl s3a s3c) s3q)).trans
    (q2 hfq (storeZ at_152 (by imgB) (by decide) rfl s4a s4c) s4q)
  exact ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr⟩

/-- Label 35 to label 36. -/
theorem tree_entry (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a P lv w i s used acc u) (pc : u.pc = e.base + ofN 0x9b4) (hl : P = 1 → acc.length = used) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 6 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      At36 b e m a P lv w i s used acc (dD m a - used) 0 0 [] t := by
  have big : 192 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨A, R, R0, hR⟩ := r35 ent adm hb h
  obtain ⟨t, g, q, st, cr⟩ := h.run ent adm hb hs pc R0 hR (fun y hy => by
    simp only [entW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨80, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩
    · exact ⟨64, by omega, by omega, by omega, rfl⟩
    · exact ⟨72, by omega, by omega, by omega, rfl⟩)
  have hm : t.mem = writes u.mem (entW e (dD m a - used) (refL m a i s).depth) := st.mem
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 192) (hk' : k + 8 ≤ 192) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  refine ⟨t, A, g, q, ⟨by rw [List.append_nil]; exact cr, st.pc, ?_, ?_, ?_, ?_, rfl, Nat.zero_le _,
    Nat.zero_le _, by decide, rfl, fun hP => by rw [List.append_nil]; exact hl hP⟩⟩
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 72) 72 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 64) 64 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 88) 88 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 72) 72 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 64) 64 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 72) 72 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]; rfl
  · rw [hm]; unfold entW
    rw [snoc_hit]; rfl

end

end Ssz.RISCV64.ssz_build_proof
