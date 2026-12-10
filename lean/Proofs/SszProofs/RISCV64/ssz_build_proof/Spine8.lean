import SszProofs.RISCV64.ssz_build_proof.Spine7
import SszProofs.RISCV64.ssz_build_proof.CallP

/-! `ssz_build_proof`: the left turn of the spine loop in pass 1 below depth 64 (`stepL1`: the call of `ssz_progressive_root`). -/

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
open Ssz.Reference (idxBit treeLoop valueLevel proofLevels proofData proofSpine proofTree proofSpineRoot)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- A left turn in pass 1 at depth below 64: the node is `ssz_progressive_root` of `(lo + 2^d, d + 2)`, then the tree. -/
theorem stepL1 (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtSp b e m a 1 lv w i s used acc k u) (hu : used < dD m a) (hc : spM k < (refL m a i s).count)
    (hbit : bitM m a used = 0) (hk32 : k < 32) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 35 + sub12 ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧
      At36 b e m a 1 lv w i s (used + 1)
        (acc ++ [proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (spM (k + 1)) (2 * (k + 1))])
        (spM k) (2 * k) (dD m a - (used + 1)) 0 0 [] t := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  have hal := h.alen rfl
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have hn3 : 32 * (dD m a - (used + 1)) + a.branch < 2 ^ 64 := by unfold nodeAt at o2; omega
  have hd : 2 * k < 64 := by omega
  obtain ⟨A0, R0⟩ := spGo ent adm (by omega) h hu hc
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm (by omega) C.auth (k := 32) (by omega) (by omega) (ad := sp1 e + 0x20) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm (by omega) C.auth (k := 40) (by omega) (by omega) (ad := sp1 e + 0x28) rfl
  have R := (((((((((((((((((R0.trans (q1 hfq (brF at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_false (by rw [hbit]; decide))))).trans
    (q1 hfq (brF at_28a (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (by omega)]; exact decide_eq_false (by decide))))).trans
    (q1 hfq (subRv at_28e (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of (show used + 1 ≤ dD m a by omega)
      (by omega))))).trans
    (q1 hfq (slliR at_292 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addRv at_294 (by imgB) (by decide) rfl (by decide) rfl rfl
      (node_val (x := dD m a - (used + 1)) (br := a.branch) (by omega) (by omega))))).trans
    (q1 hfq (addiRv at_296 (by imgB) (by decide) rfl (by decide) rfl (node_val3 hu (by omega) hn3)))).trans
    (q1 hfq (liR at_298 (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (brT (T := 0xdc2) at_29c (by imgB) (by decide) rfl rfl
      (by rw [show (0x40 : Addr) = ofN 64 from rfl, ssz_value_level.tk_ltu (by omega) (by omega)]; exact decide_eq_true hd)
      (by decide)))).trans
    (q1 hfq (liR at_2b2 (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (aluRv at_2b4 (by imgB) (by decide) rfl (by decide) rfl rfl (sll1_val hd)))).trans
    (q1 hfq (addRv at_2b8 (by imgB) (by decide) rfl (by decide) rfl rfl (BitVec.ofNat_add _ _).symm))).trans
    (q2 hfq (store at_2ba (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q1 hfq (addiRv at_2bc (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add _ _).symm))).trans
    (q2 hfq (store at_2c0 (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q1 hfq (mvR at_2c2 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2c4 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (addiR at_2c6 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq (mvR at_2c8 (by imgB) (by decide) rfl (by decide) rfl))
  have e1 : spM (k + 1) = 2 ^ (2 * k) + spM k := by rw [spM_succ hk32]; omega
  have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
  have eW : rangeW e (spM (k + 1)) (2 * (k + 1)) =
      [] ++ [(sp1 e + 0x20, ofN (2 ^ (2 * k) + spM k))] ++ [(sp1 e + 0x28, ofN (2 * k + 2))] := by
    unfold rangeW; rw [e1, e2]
  obtain ⟨AR, nR, R', hnR⟩ : ∃ AR nR, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xdda
      (rangeW e (spM (k + 1)) (2 * (k + 1))) (viewCall m a e lv w used) AR nR ∧ nR = 29 := by
    rw [eW]; exact ⟨_, _, RQ.weaken R (by unfold viewCall; wkr), rfl⟩
  obtain ⟨t, g, st⟩ := R'.1 C.placed u (C.start h.pc)
  have cr := C.frame ent adm (by omega) hs st (used' := used + 1) (by unfold viewK viewCall; wkr) (fun y hy => by
    simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨32, by omega, by omega, by omega, rfl⟩
    · exact ⟨40, by omega, by omega, by omega, rfl⟩) (by omega) (fun _ => by omega)
  have S2 := fr_sepL (e := e) big (y := sp1 e + 0x20) (x := sp1 e + 0x28) (j := 40) (k := 32) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have AP : AtP b e m a lv w i s used acc (spM (k + 1)) (2 * (k + 1)) 0xdda t :=
    ⟨cr, st.pc, st.known 10 _ (by unfold viewCall; rfl), st.known 11 _ (by unfold viewCall; rfl),
      st.known 12 _ (by unfold viewCall; rfl), st.known 13 _ (by unfold viewCall; rfl),
      st.known 14 _ (by unfold viewCall; rfl),
      by rw [st.mem]; unfold rangeW; rw [snoc_miss _ _ S2, snoc_hit],
      by rw [st.mem]; unfold rangeW; rw [snoc_hit],
      spM_lt _, h.hd, ⟨k + 1, by omega, by omega, by unfold spM; rw [if_pos (by omega)]⟩, hal⟩
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, cr1, fw⟩ := callP ent adm hb hbig AP at_2ca (by imgB) (by decide)
    (by decide)
  have opc' : out.pc = e.base + ofN 0xdde := by
    rw [opc, AP.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have R2 : RQ Tr e.base out (Q b e m a) 0xdde [] (viewK m a e lv w (used + 1)) 0xc8a []
      (viewK m a e lv w (used + 1)) _ _ :=
    q1 hfq (jumpR (base := e.base) (c0 := out) (R := viewK m a e lv w (used + 1)) at_2ce (by imgB) (by decide)
      (T := 0xc8a) (by decide))
  obtain ⟨t2, g2, st2⟩ := R2.1 cr1.placed out (cr1.start opc')
  have cr2 := cr1.frame ent adm (by omega) hs st2 (used' := used + 1) (fun x v hx => hx)
    (fun y hy => absurd hy List.not_mem_nil) (by omega)
    (fun _ => by rw [List.length_append, List.length_singleton, hal]; omega)
  have hap : ∀ y : Nat, y % 8 = 0 → y + 8 ≤ 208 → y ≠ 32 → y ≠ 40 →
      ∀ w' ∈ rangeW e (spM (k + 1)) (2 * (k + 1)), ∀ i < 8, 8 ≤ (sp1 e + ofN y + ofN i - w'.1).toNat := by
    intro y hy1 hy2 hy3 hy4 w' hw' i hi
    simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact fr_sep (e := e) big (j := 32) (k := y) (by omega) hy1 (by omega) (by omega) hy2 i hi
    · exact fr_sep (e := e) big (j := 40) (k := y) (by omega) hy1 (by omega) (by omega) hy2 i hi
  have wl : t2.mem.read64 (sp1 e + 0x60) = ofN (spM k) := by
    have e1 := fw 96 (by omega)
    have e2 : t.mem.read64 (sp1 e + ofN 96) = ofN (spM k) := by
      rw [st.mem]
      exact rd_after u.mem (y := sp1 e + ofN 96) h.loW (hap 96 (by omega) (by omega) (by omega) (by omega))
    rw [st2.mem]
    exact e1.trans e2
  have wd : t2.mem.read64 (sp1 e + 0x58) = ofN (2 * k) := by
    have e1 := fw 88 (by omega)
    have e2 : t.mem.read64 (sp1 e + ofN 88) = ofN (2 * k) := by
      rw [st.mem]
      exact rd_after u.mem (y := sp1 e + ofN 88) h.dW (hap 88 (by omega) (by omega) (by omega) (by omega))
    rw [st2.mem]
    exact e1.trans e2
  obtain ⟨t3, A3, g3, q3, h36⟩ := tree37 ent adm (by omega) hs cr2 st2.pc
    (fun _ => by rw [List.length_append, List.length_singleton, hal]) wl wd (by omega)
    (by rw [h.hd, depthSpine_eq]; omega) (Or.inr ⟨h.hd, k, inSp (by omega)⟩) (spM_lt k)
  exact ⟨t3, _, nR + n1 + 1 + 4, _, (((Seg.lift C.auth g).trans g1).trans (Seg.lift cr1.auth g2)).trans g3,
    fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact R'.2 x hx
      · exact q1' x hx
      · exact R2.2 x hx
      · exact q3 x hx,
    by omega, fun c hc => by first | exact hc1 c hc | (simp at hc; exact hc1 c hc), h36⟩

end

end Ssz.RISCV64.ssz_build_proof
