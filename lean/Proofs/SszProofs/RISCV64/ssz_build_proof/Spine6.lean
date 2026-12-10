import SszProofs.RISCV64.ssz_build_proof.Spine5

/-! `ssz_build_proof`: the right turn of the spine loop in pass 1 (`stepR1`). -/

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

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- A right turn in pass 1 (bit 1): the node is `ssz_subtree_root` of `(lo, d)`; `lo` and `d` advance. -/
theorem stepR1 (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtSp b e m a 1 lv w i s used acc k u) (hu : used < dD m a) (hc : spM k < (refL m a i s).count)
    (hbit : bitM m a used = 1) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 12 + 14 + 12 + (1 + sub12) + 12 ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧
      AtSp b e m a 1 lv w i s (used + 1) (acc ++ [sibR m a i s (spM k) (2 * k)]) (k + 1) t := by
  have hk := k32_of_lt h hc
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  have hal := h.alen rfl
  have ix : index m a < 2 ^ 64 := u64_lt _ _
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  obtain ⟨A0, R0⟩ := spGo ent adm (by omega) h hu hc
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm (by omega) C.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm (by omega) C.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  have hn3 : 32 * (dD m a - (used + 1)) + a.branch < 2 ^ 64 := by unfold nodeAt at o2; omega
  have R : RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xdfa (rangeW e (spM k) (2 * k)) _ _ _ :=
    (((((((((((R0.trans (q1 hfq (brT (T := 0xde0) at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_true (by rw [hbit]; decide))
    (by decide)))).trans
    (q1 hfq (brF at_2d0 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (by omega)]; exact decide_eq_false (by decide))))).trans
    (q2 hfq (store at_2d4 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hfq (store at_2d6 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (subRv at_2d8 (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of (show used + 1 ≤ dD m a by omega)
      (by omega))))).trans
    (q1 hfq (slliR at_2dc (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_2de (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_2e0 (by imgB) (by decide) rfl (by decide) rfl (node_val3 hu (by omega) hn3)))).trans
    (q1 hfq (mvR at_2e2 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2e4 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_2e6 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2e8 (by imgB) (by decide) rfl (by decide) rfl))
  obtain ⟨AR, nR, R'⟩ : ∃ AR nR, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xdfa
      (rangeW e (spM k) (2 * k)) (viewCall m a e lv w used) AR nR ∧ nR = 23 :=
    ⟨_, _, RQ.weaken R (by unfold viewCall; wkr), rfl⟩
  obtain ⟨R', hnR⟩ := R'
  obtain ⟨t, g, st⟩ := R'.1 C.placed u (C.start h.pc)
  have cr := C.frame ent adm (by omega) hs st (used' := used + 1) (by unfold viewK viewCall; wkr) (fun y hy => by
    simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨32, by omega, by omega, by omega, rfl⟩
    · exact ⟨40, by omega, by omega, by omega, rfl⟩) (by omega) (fun _ => by omega)
  have dsp := depthSpine_eq
  have S2 := fr_sepL (e := e) big (y := sp1 e + 0x20) (x := sp1 e + 0x28) (j := 40) (k := 32) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have AS : AtS b e m a lv w i s used acc (spM k) (2 * k) 0xdfa t :=
    ⟨cr, st.pc, st.known 10 _ (by unfold viewCall; rfl), st.known 11 _ (by unfold viewCall; rfl),
      st.known 12 _ (by unfold viewCall; rfl), st.known 13 _ (by unfold viewCall; rfl),
      st.known 14 _ (by unfold viewCall; rfl),
      by rw [st.mem]; unfold rangeW; rw [snoc_miss _ _ S2, snoc_hit],
      by rw [st.mem]; unfold rangeW; rw [snoc_hit],
      spM_lt k, by rw [h.hd, dsp]; omega, Or.inr ⟨h.hd, k, inSp hk⟩, hal⟩
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, cr1, fw⟩ := callS ent adm hb hbig AS at_2ea (by imgB) (by decide)
    (by decide)
  have opc' : out.pc = e.base + ofN 0xdfe := by
    rw [opc, AS.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have hap : ∀ y : Nat, y % 8 = 0 → y + 8 ≤ 208 → y ≠ 32 → y ≠ 40 →
      ∀ w' ∈ rangeW e (spM k) (2 * k), ∀ i < 8, 8 ≤ (sp1 e + ofN y + ofN i - w'.1).toNat := by
    intro y hy1 hy2 hy3 hy4 w' hw' i hi
    simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact fr_sep (e := e) big (j := 32) (k := y) (by omega) hy1 (by omega) (by omega) hy2 i hi
    · exact fr_sep (e := e) big (j := 40) (k := y) (by omega) hy1 (by omega) (by omega) hy2 i hi
  have wl : (writes out.mem []).read64 (sp1 e + 0x60) = ofN (spM k) := by
    have e1 := fw 96 (by omega)
    have e2 : t.mem.read64 (sp1 e + ofN 96) = ofN (spM k) := by
      rw [st.mem]
      exact rd_after u.mem (y := sp1 e + ofN 96) h.loW (hap 96 (by omega) (by omega) (by omega) (by omega))
    exact e1.trans e2
  have wd : (writes out.mem []).read64 (sp1 e + 0x58) = ofN (2 * k) := by
    have e1 := fw 88 (by omega)
    have e2 : t.mem.read64 (sp1 e + ofN 88) = ofN (2 * k) := by
      rw [st.mem]
      exact rd_after u.mem (y := sp1 e + ofN 88) h.dW (hap 88 (by omega) (by omega) (by omega) (by omega))
    exact e1.trans e2
  obtain ⟨t3, A3, n3, g3, q3, hn3', ap⟩ := spPost ent adm (by omega) hs cr1 opc'
    (by rw [List.length_append, List.length_singleton, hal]) wl wd hk h.hd
  exact ⟨t3, AR ++ A1 ++ A3, nR + n1 + n3, [] ++ cs1 ++ [], ((Seg.lift C.auth g).trans g1).trans g3, fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact R'.2 x hx
      · exact q1' x hx
      · exact q3 x hx,
    by omega, fun c hc => by simp only [List.nil_append, List.append_nil] at hc; exact hc1 c hc, ap⟩

end

end Ssz.RISCV64.ssz_build_proof
