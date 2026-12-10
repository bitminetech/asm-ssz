import SszProofs.RISCV64.ssz_build_proof.Tree

/-! `ssz_build_proof`: label 35 to label 36 (`tree_entry`, 0xc78 to 0xc94): base := 0, `T` := D − used,
the level's depth, `q` := 0 and `step` := 0 into the frame (the level's depth 64 goes to the spine loop at 0xd74). -/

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

/-- The stores of label 35 (bounded depth). -/
def entW (e : Env) (T dp : Nat) : List (Addr × Addr) :=
  [] ++ [(sp1 e + 0x60, 0)] ++ [(sp1 e + 0x58, 0)] ++ [(sp1 e + 0x58, ofN dp)] ++ [(sp1 e + 0x50, ofN T)] ++
    [(sp1 e + 0x40, 0)] ++ [(sp1 e + 0x48, 0)]

/-- The stores of label 35 when the depth is the spine depth. -/
def entWp (e : Env) : List (Addr × Addr) := [] ++ [(sp1 e + 0x60, 0)] ++ [(sp1 e + 0x58, 0)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- The registers after the load of the depth and the constant 64. -/
def r35R (m : Bytes) (a : Args) (e : Env) (lv w used dp : Nat) : Regs :=
  Function.update (Function.update (viewK m a e lv w used) 6 (some (ofN dp))) 7 (some (0x40 : Addr))

/-- The first part of label 35: two zero stores and the load of the depth. -/
theorem r35a (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a P lv w i s used acc u) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xc78 [] (viewK m a e lv w used) 0xc84 (entWp e)
      (r35R m a e lv w used (refL m a i s).depth) A 4 := by
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l2, c2, v2, q2'⟩ := ldS ent adm h.auth (x := lv + 40) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x28) (BitVec.ofNat_add _ _).symm
  rw [(lvF h.st).2.2.1] at v2
  obtain ⟨s0a, s0c, s0q⟩ := st_fr adm hb h.auth (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  have R : RQ Tr e.base u (Q b e m a) 0xc78 [] (viewK m a e lv w used) _ _ _ _ _ :=
    (((q2 hfq (storeZ (base := e.base) (c0 := u) (R := viewK m a e lv w used) at_168 (by imgB) (by decide) rfl s0a s0c) s0q).trans
    (q2 hfq (storeZ at_16a (by imgB) (by decide) rfl s1a s1c) s1q)).trans
    (q2 hfq (load at_16c (by imgB) (by decide) rfl (by decide) rfl l2 c2 (rd_after _ v2 (by
      intro w hw j hj
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or, or_false] at hw
      rcases hw with rfl | rfl
      · have := rd_sep ent adm hb (k := 96) (x := lv + 40) (by omega) (Or.inl ⟨by omega, by omega⟩) j hj
        rw [BitVec.ofNat_add] at this; exact this
      · have := rd_sep ent adm hb (k := 88) (x := lv + 40) (by omega) (Or.inl ⟨by omega, by omega⟩) j hj
        rw [BitVec.ofNat_add] at this; exact this))) q2')).trans
    (q1 hfq (liR at_170 (by imgB) (by decide) rfl (by decide)))
  exact ⟨_, RQ.congrW R rfl⟩

set_option maxRecDepth 100000 in
/-- Label 35 to label 36 for a bounded depth. -/
theorem r35 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a P lv w i s used acc u)
    (hd : (refL m a i s).depth ≠ depthSpine) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xc78 [] (viewK m a e lv w used) 0xc94
      (entW e (dD m a - used) (refL m a i s).depth) R A 10 ∧
      ∀ x v, viewK m a e lv w used x = some v → R x = some v := by
  have := dD_lt m a
  have dlt := (refL_lt h.st).1
  obtain ⟨A0, R0⟩ := r35a ent adm hb h
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 80) (by omega) (by omega) (ad := sp1 e + 0x50) rfl
  obtain ⟨s3a, s3c, s3q⟩ := st_fr adm hb h.auth (k := 64) (by omega) (by omega) (ad := sp1 e + 0x40) rfl
  obtain ⟨s4a, s4c, s4q⟩ := st_fr adm hb h.auth (k := 72) (by omega) (by omega) (ad := sp1 e + 0x48) rfl
  have R := (((((R0.trans (q1 hfq (brF at_174 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' dlt]; exact decide_eq_false (fun h' => hd (h'.trans (by unfold depthSpine; decide))))))).trans
    (q2 hfq (store at_178 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (subRv at_17a (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of h.usedLe (by omega))))).trans
    (q2 hfq (store at_17e (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (storeZ at_180 (by imgB) (by decide) rfl s3a s3c) s3q)).trans
    (q2 hfq (storeZ at_182 (by imgB) (by decide) rfl s4a s4c) s4q)
  exact ⟨_, _, RQ.congrW R rfl, by unfold r35R viewK; wkr⟩

/-- Label 35 to label 36 for a bounded depth. -/
theorem tree_entry (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a P lv w i s used acc u) (pc : u.pc = e.base + ofN 0xc78) (hl : P = 1 → acc.length = used)
    (hd : (refL m a i s).depth ≠ depthSpine) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 10 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      At36 b e m a P lv w i s used acc 0 (refL m a i s).depth (dD m a - used) 0 0 [] t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have d64 := depth64 m a i s
  obtain ⟨A, R, R0, hR⟩ := r35 ent adm hb h hd
  obtain ⟨t, g, q, st, cr⟩ := h.run ent adm hb hs pc R0 hR (fun y hy => by
    simp only [entW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨96, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩
    · exact ⟨80, by omega, by omega, by omega, rfl⟩
    · exact ⟨64, by omega, by omega, by omega, rfl⟩
    · exact ⟨72, by omega, by omega, by omega, rfl⟩)
  have hm : t.mem = writes u.mem (entW e (dD m a - used) (refL m a i s).depth) := st.mem
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 208) (hk' : k + 8 ≤ 208) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  refine ⟨t, A, g, q, ⟨by rw [List.append_nil]; exact cr, st.pc, ?_, ?_, ?_, ?_, ?_, rfl, Nat.zero_le _,
    Nat.zero_le _, d64, Nat.le_refl _, Or.inl (Nat.zero_mod _), by decide, by decide, rfl, fun hP => by rw [List.append_nil]; exact hl hP⟩⟩
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 72) 72 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 64) 64 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_hit]
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 72) 72 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 64) 64 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 80) 80 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_hit]
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 72) 72 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 64) 64 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 80) 80 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 88) 88 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 88) 88 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_hit]; rfl
  · rw [hm]; unfold entW
    rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 72) 72 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]; rfl
  · rw [hm]; unfold entW
    rw [snoc_hit]; rfl

end

end Ssz.RISCV64.ssz_build_proof
