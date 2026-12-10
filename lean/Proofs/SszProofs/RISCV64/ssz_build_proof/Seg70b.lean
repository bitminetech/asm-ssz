import SszProofs.RISCV64.ssz_build_proof.Seg70

/-! `ssz_build_proof` at label 70 of pass 0 when the branch is large enough (`seg70_next`):
`offset` := 24, `count` := D, `pass` := 1, and the jump back to label 30. -/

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

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- A store of a writable word outside the `Ctx` words and the size words. -/
theorem stW (ent : entry m a) (adm : Adm b e m a) (hs : 144 ≤ scr m a) {M : Memory} (au : Auth e.cpu.mem M) {x : Nat}
    (hx : (a.scratch + 160 ≤ x ∧ x + 8 ≤ a.scratch + scratchSize m a.scratch) ∨
      (a.branch + 8 ≤ x ∧ x + 8 ≤ a.branch + branchSize m a.branch)) (h8 : x % 8 = 0) {ad : Addr} (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ M.canWrite ad 8 = true ∧ Q b e m a (.write ad .double) ∧
      ∀ j < 8, CallW m a (ad + ofN j) := by
  subst hd
  have hw := wr_range ent (x := x) (n := 8) (by omega)
  obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, bF⟩, hBS, -⟩ := id ent
  unfold Fits at sF bF
  unfold Apart at hBS
  have hs' : 144 ≤ scratchSize m a.scratch := hs
  have cw : ∀ j < 8, CallW m a (ofN x + ofN j) := by
    intro j hj
    rw [← BitVec.ofNat_add]
    refine ⟨hw j hj, ?_, ?_, ?_⟩
    · unfold InCtx Within; rw [toNat_of (by omega)]; omega
    · unfold Within; rw [toNat_of (by omega)]; omega
    · unfold Within; rw [toNat_of (by omega)]; omega
  refine ⟨by rw [toNat_of (by omega)]; exact h8, ?_, ?_, cw⟩
  · apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro j hj
    exact (Ssz.RISCV64.Bytes.canWrite_of_auth au _ _).trans (adm.writePerm _ (cw j hj).1).2
  · apply Footprint.ok_write
    intro j hj _ _
    exact (cw j hj).1

theorem word_sep (X : Addr) {j : Nat} (hj : j < 8) : 8 ≤ (X + 0x8 + ofN j - (X + 0x10)).toNat := by
  bv_omega

/-- The stores of label 70 in pass 0. -/
def hdW (e : Env) (m : Bytes) (a : Args) : List (Addr × Addr) :=
  [] ++ [(ofN a.branch + 0x8, 0x18)] ++ [(ofN a.branch + 0x10, ofN (dD m a))] ++ [(sp1 e + 0x38, 0x1)]

theorem hdW_eq1 (e : Env) (m : Bytes) (a : Args) :
    hdW e m a = [] ++ ((ofN a.branch + 0x8, 0x18) :: [(ofN a.branch + 0x10, ofN (dD m a)), (sp1 e + 0x38, 0x1)]) := by
  simp [hdW]

theorem hdW_eq2 (e : Env) (m : Bytes) (a : Args) :
    hdW e m a = [(ofN a.branch + 0x8, 0x18)] ++ ((ofN a.branch + 0x10, ofN (dD m a)) :: [(sp1 e + 0x38, 0x1)]) := by
  simp [hdW]

theorem hdW_w1 (M : Memory) (e : Env) (m : Bytes) (a : Args)
    (h1 : ∀ j < 8, 8 ≤ (ofN a.branch + 0x8 + ofN j - (ofN a.branch + 0x10)).toNat)
    (h2 : ∀ j < 8, 8 ≤ (ofN a.branch + 0x8 + ofN j - (sp1 e + 0x38)).toNat) :
    (writes M (hdW e m a)).read64 (ofN a.branch + 0x8) = 0x18 := by
  rw [hdW_eq1]
  refine Ssz.RISCV64.Mem.writes_read64_at M []
    [(ofN a.branch + 0x10, ofN (dD m a)), (sp1 e + 0x38, 0x1)] (ofN a.branch + 0x8) 0x18 ?_
  intro x hx j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact h1 j hj
  · exact h2 j hj

theorem hdW_w2 (M : Memory) (e : Env) (m : Bytes) (a : Args)
    (h2 : ∀ j < 8, 8 ≤ (ofN a.branch + 0x10 + ofN j - (sp1 e + 0x38)).toNat) :
    (writes M (hdW e m a)).read64 (ofN a.branch + 0x10) = ofN (dD m a) := by
  rw [hdW_eq2]
  refine Ssz.RISCV64.Mem.writes_read64_at M [(ofN a.branch + 0x8, 0x18)]
    [(sp1 e + 0x38, 0x1)] (ofN a.branch + 0x10) (ofN (dD m a)) ?_
  intro x hx j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact h2 j hj

set_option maxRecDepth 100000 in
theorem r70next (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) (h : Cr b e m a 0 lv w i s used acc u)
    (hbig : ¬branchSize m a.branch < 24 + 32 * dD m a) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xe1c [] (viewK m a e lv w used) 0xbba (hdW e m a) R A 12 ∧
      ∀ x v, viewK m a e lv w used x = some v → R x = some v := by
  obtain ⟨A0, R0⟩ := r70 ent adm hb h
  have := dD_lt m a
  have b8 := (facts ent adm).bA
  obtain ⟨s1a, s1c, s1q, -⟩ := stW ent adm hs h.auth (x := a.branch + 8) (Or.inr ⟨by omega, by omega⟩) (by omega)
    (ad := ofN a.branch + 0x8) (BitVec.ofNat_add _ _).symm
  obtain ⟨s2a, s2c, s2q, -⟩ := stW ent adm hs h.auth (x := a.branch + 16) (Or.inr ⟨by omega, by omega⟩) (by omega)
    (ad := ofN a.branch + 0x10) (BitVec.ofNat_add _ _).symm
  obtain ⟨s3a, s3c, s3q⟩ := st_fr adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have R := (((((((R0.trans (q1 hfq (brF at_31c (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ltu (x := branchSize m a.branch) (y := 32 * dD m a + 24) (u64_lt _ _) (by omega)]; exact decide_eq_false (by omega))))).trans
    (q1 hfq (liR at_320 (by imgB) (by decide) rfl (by decide)))).trans
    (q2 hfq (store at_322 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (store at_326 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (liR at_32a (by imgB) (by decide) rfl (by decide)))).trans
    (q2 hfq (store at_32c (by imgB) (by decide) rfl rfl s3a s3c) s3q)).trans
    (q1 hfq (jumpR at_32e (by imgB) (by decide) (T := 0xbba) (by decide))))
  exact ⟨_, _, R, by unfold viewK; wkr⟩

set_option maxHeartbeats 2000000 in
/-- Pass 0 at label 70, the branch is large enough: the header words, `pass` := 1, label 30. -/
theorem seg70_next (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a 0 lv w i s used acc u) (pc : u.pc = e.base + ofN 0xe1c)
    (hbig : ¬branchSize m a.branch < 24 + 32 * dD m a) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 12 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ At30 b e m a 1 t := by
  obtain ⟨A, R, RQ0, hR⟩ := r70next ent adm hb hs h hbig
  obtain ⟨t, g, st⟩ := RQ0.1 h.placed u (h.start pc)
  have hm : t.mem = writes u.mem (hdW e m a) := st.mem
  have K : ∀ x v, viewK m a e lv w used x = some v → t.reg x = v := fun x v hx => st.known x v (hR x v hx)
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have b8 := (facts ent adm).bA
  have bF := (facts ent adm).bF
  obtain ⟨-, -, -, w1⟩ := stW ent adm hs h.auth (x := a.branch + 8) (Or.inr ⟨by omega, by omega⟩) (by omega)
    (ad := ofN a.branch + 0x8) (BitVec.ofNat_add _ _).symm
  obtain ⟨-, -, -, w2⟩ := stW ent adm hs h.auth (x := a.branch + 16) (Or.inr ⟨by omega, by omega⟩) (by omega)
    (ad := ofN a.branch + 0x10) (BitVec.ofNat_add _ _).symm
  have hW : ∀ x ∈ hdW e m a, ∀ j < 8, CallW m a (x.1 + ofN j) ∨ Machine.stack b e (x.1 + ofN j) := by
    intro x hx j hj
    simp only [hdW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (w1 j hj)
    · exact Or.inl (w2 j hj)
    · exact Or.inr (fr_stack hb big (k := 56) (by omega) hj)
  have chg : Chg b e (writable m a) m t.mem := by
    rw [hm]; exact Chg.writesW h.chg fun x hx j hj => (hW x hx j hj).elim (fun c => Or.inr c.1) Or.inl
  have auth : Auth e.cpu.mem t.mem := LocalCallL.Auth.trans h.auth st.auth
  have sepS : ∀ x : Addr, (∀ j < 8, CallW m a (x + ofN j)) → ∀ j < 8,
      8 ≤ (x + ofN j - (sp1 e + 0x38)).toNat := fun x hx =>
    ssz_hash_tree_root.sep8 (CallW m a) (Machine.stack b e) hx
      (fun k hk => fr_stack hb big (k := 56) (by omega) hk) (fun p h1 h2 => (adm.stackApart p h2).2.2 h1.1)
  refine ⟨t, A, Seg.lift h.auth g, RQ0.2, ⟨st.pc, K 2 _ rfl, K 9 _ rfl, K 19 _ rfl, K 20 _ rfl, K 21 _ rfl,
    K 22 _ rfl, K 23 _ rfl, K 24 _ rfl, (st.frame 8 rfl).trans h.r8, (st.frame 27 rfl).trans h.r27, ?_, ?_,
    le_refl _, fun _ => ⟨?_, ?_, by omega⟩, auth, placed_of_chg adm auth chg, chg⟩⟩
  · rw [hm]
    refine h.inv.writes ent adm hb hs fun x hx j hj => ?_
    rcases hW x hx j hj with c | c
    · exact Or.inr c
    · simp only [hdW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (w1 j hj)
      · exact Or.inr (w2 j hj)
      · exact fr_safe hb big (k := 56) (by omega) hj
  · rw [hm]; exact Ssz.RISCV64.Mem.writes_read64_at _ _ [] _ _ (fun x hx => absurd hx List.not_mem_nil)
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ t.mem (fun _ => rfl), hm]
    have key : (writes u.mem (hdW e m a)).read64 (ofN (a.branch + 8)) = 0x18 := by
      rw [BitVec.ofNat_add]; exact hdW_w1 u.mem e m a (fun j hj => word_sep _ hj) (sepS _ w1)
    rw [key]; rfl
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ t.mem (fun _ => rfl), hm]
    have key : (writes u.mem (hdW e m a)).read64 (ofN (a.branch + 16)) = ofN (dD m a) := by
      rw [BitVec.ofNat_add]; exact hdW_w2 u.mem e m a (sepS _ w2)
    rw [key]; exact toNat_of (by omega)

end

end Ssz.RISCV64.ssz_build_proof
