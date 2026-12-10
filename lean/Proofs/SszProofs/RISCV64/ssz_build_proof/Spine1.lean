import SszProofs.RISCV64.ssz_build_proof.Level

/-! `ssz_build_proof`: the spine loop of a level of depth 64, the machine steps: label 37 to label 36
(`tree37`), the head of the loop at 0xd74 (`spHead`) and its two refusals. -/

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

/-- The stores of label 37. -/
def w37 (e : Env) (T : Nat) : List (Addr × Addr) :=
  [] ++ [(sp1 e + 0x50, ofN T)] ++ [(sp1 e + 0x40, 0)] ++ [(sp1 e + 0x48, 0)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
/-- Label 37 to label 36: the stores of `T`, `q` and `step`. -/
theorem r37 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a P lv w i s used acc u) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xc8a [] (viewK m a e lv w used) 0xc94 (w37 e (dD m a - used)) R A 4 ∧
      ∀ x v, viewK m a e lv w used x = some v → R x = some v := by
  have := dD_lt m a
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 80) (by omega) (by omega) (ad := sp1 e + 0x50) rfl
  obtain ⟨s3a, s3c, s3q⟩ := st_fr adm hb h.auth (k := 64) (by omega) (by omega) (ad := sp1 e + 0x40) rfl
  obtain ⟨s4a, s4c, s4q⟩ := st_fr adm hb h.auth (k := 72) (by omega) (by omega) (ad := sp1 e + 0x48) rfl
  have R : RQ Tr e.base u (Q b e m a) 0xc8a [] (viewK m a e lv w used) _ _ _ _ _ := (((q1 hfq (subRv (base := e.base) (c0 := u) (R := viewK m a e lv w used) at_17a (by imgB) (by decide) rfl
      (by decide) rfl rfl (sub_of h.usedLe (by omega)))).trans
    (q2 hfq (store at_17e (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (storeZ at_180 (by imgB) (by decide) rfl s3a s3c) s3q)).trans
    (q2 hfq (storeZ at_182 (by imgB) (by decide) rfl s4a s4c) s4q)
  exact ⟨_, _, RQ.congrW R rfl, by unfold viewK; wkr⟩

set_option maxRecDepth 100000 in
/-- Label 37 with the tree of depth `d` from leaf `lo` in the frame: the state at label 36. -/
theorem tree37 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a P lv w i s used acc u) (pc : u.pc = e.base + ofN 0xc8a) (hl : P = 1 → acc.length = used)
    {lo d : Nat} (loW : u.mem.read64 (sp1 e + 0x60) = ofN lo) (dW : u.mem.read64 (sp1 e + 0x58) = ofN d)
    (hd : d ≤ 64) (hdd : d ≤ (refL m a i s).depth)
    (rs : Ssz.Contract.L0.RangeStart (refL m a i s).depth lo d) (b64 : lo < 2 ^ 64) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 4 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      At36 b e m a P lv w i s used acc lo d (dD m a - used) 0 0 [] t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨A, R, R0, hR⟩ := r37 ent adm hb h
  obtain ⟨t, g, q, st, cr⟩ := h.run ent adm hb hs pc R0 hR (fun y hy => by
    simp only [w37, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨80, by omega, by omega, by omega, rfl⟩
    · exact ⟨64, by omega, by omega, by omega, rfl⟩
    · exact ⟨72, by omega, by omega, by omega, rfl⟩)
  have hm : t.mem = writes u.mem (w37 e (dD m a - used)) := st.mem
  have S := fun (y x : Addr) (j k : Nat) (hy : y = sp1 e + ofN k) (hx : x = sp1 e + ofN j) (hj : j % 8 = 0)
    (hk : k % 8 = 0) (hjk : j ≠ k) (hj' : j + 8 ≤ 208) (hk' : k + 8 ≤ 208) =>
    fr_sepL (e := e) big hy hx hj hk hjk hj' hk'
  refine ⟨t, A, g, q, ⟨by rw [List.append_nil]; exact cr, st.pc, ?_, ?_, ?_, ?_, ?_, rfl, Nat.zero_le _,
    Nat.zero_le _, hd, hdd, rs, b64, by decide, rfl, fun hP => by rw [List.append_nil]; exact hl hP⟩⟩
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 72) 72 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 80) (sp1 e + 64) 64 80 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_hit]
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 72) 72 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 64) 64 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 88) (sp1 e + 80) 80 88 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]
    exact dW
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 72) 72 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 64) 64 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)),
      snoc_miss _ _ (S (sp1 e + 96) (sp1 e + 80) 80 96 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide))]
    exact loW
  · rw [hm]; unfold w37
    rw [snoc_miss _ _ (S (sp1 e + 64) (sp1 e + 72) 72 64 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)), snoc_hit]; rfl
  · rw [hm]; unfold w37
    rw [snoc_hit]; rfl

end

end Ssz.RISCV64.ssz_build_proof
