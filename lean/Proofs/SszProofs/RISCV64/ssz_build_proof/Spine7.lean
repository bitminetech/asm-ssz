import SszProofs.RISCV64.ssz_build_proof.Spine6

/-! `ssz_build_proof`: the left turns of the spine loop in pass 0 (`stepL0`) and the zero node at depth 64 (`stepL1z`). -/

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

open EthLib.Serialization.Ssz (lengthWord)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxHeartbeats 2000000 in
/-- After the length word of turn `used` in pass 1. -/
theorem Cr.nodeL (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (len : Nat) (hlen : len < 2 ^ 64) (h : Cr b e m a 1 lv w i s used acc u) (hl : acc.length = used) (hu : used < dD m a) {N : Nat} {R : Regs}
    {t : CPU} (st : St Tr e.base u N (lenW (nodeAt m a used) len) R t)
    (hR : ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v) :
    Cr b e m a 1 lv w i s (used + 1) (acc ++ [lengthWord len]) t := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hm : t.mem = writes u.mem (lenW (nodeAt m a used) len) := st.mem
  obtain ⟨-, -, hbr⟩ := h.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have hx : nodeAt m a used + 32 ≤ 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  have hin := lenW_in (nodeAt m a used) len hx
  have cw : ∀ y ∈ lenW (nodeAt m a used) len, ∀ j < 8, CallW m a (y.1 + ofN j) :=
    fun y hy j hj => callW_br ent hs o1 o2 (hin y hy j hj)
  have keep : ∀ p, ¬Within (nodeAt m a used) 32 p → t.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [hm]
    exact writes_read8_keep fun y hy j hj he => hp (he ▸ hin y hy j hj)
  have K : ∀ x v, viewK m a e lv w (used + 1) x = some v → t.reg x = v := fun x v hx => st.known x v (hR x v hx)
  obtain ⟨-, -, ⟨-, s8, -⟩, ⟨-, b24, -⟩, hBS, -⟩ := id ent
  have chg : Chg b e (writable m a) m t.mem := by
    rw [hm]; exact Chg.writesW h.chg fun y hy j hj => Or.inr (cw y hy j hj).1
  have auth : Auth e.cpu.mem t.mem := LocalCallL.Auth.trans h.auth st.auth
  refine ⟨K 2 _ rfl, K 9 _ rfl, K 18 _ rfl, K 19 _ rfl, K 20 _ rfl, K 21 _ rfl, K 22 _ rfl, K 23 _ rfl,
    K 24 _ rfl, K 25 _ rfl, K 26 _ rfl, (st.frame 8 rfl).trans h.r8, (st.frame 27 rfl).trans h.r27,
    ?_, ?_, h.p01, fun hP => ?_, auth, placed_of_chg adm auth chg, chg, ?_, by omega,
    fun _ => by rw [List.length_append, List.length_singleton, hl]; omega, fun _ => ?_⟩
  · rw [hm]; exact h.inv.writes ent adm hb hs fun y hy j hj => Or.inr (cw y hy j hj)
  · exact (Ssz.RISCV64.Bytes.read64_eq u.mem t.mem _ (fun j hj => keep _ fun hw =>
      (adm.stackApart _ (fr_stack hb big (k := 56) (by omega) hj)).2.2 (callW_br ent hs o1 o2 hw).1)).trans h.pass
  · obtain ⟨e1, e2, e3⟩ := h.head hP
    have hd : ∀ j, j + 8 ≤ 24 → u64At (fun p => t.mem.read8 p) (a.branch + j) =
        u64At (fun p => u.mem.read8 p) (a.branch + j) := fun j hj =>
      Ssz.Proofs.Reference.Frame.u64At_same fun c hc => keep _ (by
        unfold Within addr; rw [toNat_of (by omega)]; unfold nodeAt at o1 ⊢; omega)
    exact ⟨(hd 8 (by omega)).trans e1, (hd 16 (by omega)).trans e2, e3⟩
  · exact st_sameS ent h.st fun p hp => keep p fun hn => by
      unfold Within at hp hn; unfold Apart at hBS; omega
  · intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjk : j < acc.length
    · rw [List.getElem_append_left hjk, ← h.nodes rfl j hjk]
      apply Ssz.Proofs.Reference.Frame.rootAt_same
      intro c hc
      refine keep _ ?_
      unfold Within addr; rw [toNat_of (by unfold nodeAt at o1 o2 ⊢; omega)]
      have : 32 * (dD m a - 1 - j) = 32 * (dD m a - 1 - used) + 32 * (used - j) := by omega
      have : 32 * (dD m a - 1 - j) + 32 ≤ 32 * dD m a := by omega
      unfold nodeAt at o1 o2 ⊢; omega
    · have hjk' : j = acc.length := by omega
      subst hjk'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      rw [hl, hm]
      unfold lenW
      exact (rootAt_mixin_nested u.mem hx hlen (add0 _) rfl rfl rfl).trans
        (Ssz.Proofs.Reference.LevelWalk.mixinBytes_eq _ hlen)


theorem lw0 : lengthWord 0 = Ssz.Reference.zeroNode := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A left turn in pass 0 (bit 0): the tree of depth `d` from leaf `lo`. -/
theorem stepL0 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : AtSp b e m a 0 lv w i s used acc k u) (hu : used < dD m a) (hc : spM k < (refL m a i s).count)
    (hbit : bitM m a used = 0) (acc' : List ByteArray) :
    ∃ t A n, Seg e.base e.cpu.mem u 0 t 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 20 ∧
      At36 b e m a 0 lv w i s (used + 1) acc' (spM k) (2 * k) (dD m a - (used + 1)) 0 0 [] t := by
  have hk := k32_of_lt h hc
  have := dD_lt m a
  obtain ⟨A0, R0⟩ := spGo ent adm hb h hu hc
  have R := (R0.trans (q1 hfq (brF at_286 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; omega)]; exact decide_eq_false (by rw [hbit]; decide))))).trans
    (q1 hfq (brT (T := 0xc8a) at_28a (by imgB) (by decide) rfl rfl (by decide) (by decide)))
  obtain ⟨t, g, st⟩ := R.1 h.cr.placed u (h.cr.start h.pc)
  have cr := h.cr.frame ent adm hb hs st (used' := used + 1) (by unfold viewSp; wkr)
    (fun y hy => absurd hy List.not_mem_nil) (by omega) (fun h1 => absurd h1 (by decide))
  have hm : t.mem = writes u.mem [] := st.mem
  obtain ⟨t2, A2, g2, q2, h36⟩ := tree37 ent adm hb hs cr.any0 st.pc (fun h1 => absurd h1 (by decide))
    (acc := acc') (by rw [hm]; exact h.loW) (by rw [hm]; exact h.dW) (by have := h.hk; omega)
    (by rw [h.hd, depthSpine_eq]; omega) (Or.inr ⟨h.hd, k, inSp hk⟩) (spM_lt k)
  exact ⟨t2, _, 11 + 2 + 4, (Seg.lift h.cr.auth g).trans g2, fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact R.2 x hx
    · exact q2 x hx, by omega, h36⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The zero node of a left turn at depth 64 in pass 1, then the tree of depth 64 from leaf `spineLo 32`. -/
theorem stepL1z (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : AtSp b e m a 1 lv w i s used acc 32 u) (hu : used < dD m a) (hc : spM 32 < (refL m a i s).count)
    (hbit : bitM m a used = 0) :
    ∃ t A n, Seg e.base e.cpu.mem u 0 t 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 11 + 13 + 4 ∧
      At36 b e m a 1 lv w i s (used + 1) (acc ++ [Ssz.Reference.zeroNode]) (spM 32) 64 (dD m a - (used + 1)) 0 0 [] t := by
  have hk : (32 : Nat) ≤ 32 := le_refl _
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have := dD_lt m a
  have C := h.cr
  have hal := h.alen rfl
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have hn3 : 32 * (dD m a - (used + 1)) + a.branch < 2 ^ 64 := by unfold nodeAt at o2; omega
  obtain ⟨A0, R0⟩ := spGo ent adm hb h hu hc
  obtain ⟨sa0, sc0, sq0, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used) (Or.inr ⟨by omega, by omega⟩) o8
    (ad := ofN (nodeAt m a used) + 0x0) (add0 _)
  obtain ⟨sa1, sc1, sq1, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used + 8) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x8) (BitVec.ofNat_add _ _).symm
  obtain ⟨sa2, sc2, sq2, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used + 16) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x10) (BitVec.ofNat_add _ _).symm
  obtain ⟨sa3, sc3, sq3, -⟩ := stW ent adm hs C.auth (x := nodeAt m a used + 24) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x18) (BitVec.ofNat_add _ _).symm
  have R := ((((((((((((R0.trans (q1 hfq (brF at_286 (by imgB) (by decide) rfl rfl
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
    (q1 hfq (brF at_29c (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q2 hfq (storeZ at_2a0 (by imgB) (by decide) rfl sa0 sc0) sq0)).trans
    (q2 hfq (storeZ at_2a4 (by imgB) (by decide) rfl sa1 sc1) sq1)).trans
    (q2 hfq (storeZ at_2a8 (by imgB) (by decide) rfl sa2 sc2) sq2)).trans
    (q2 hfq (storeZ at_2ac (by imgB) (by decide) rfl sa3 sc3) sq3)).trans
    (q1 hfq (jumpR at_2b0 (by imgB) (by decide) (T := 0xc8a) (by decide)))
  obtain ⟨AR, nR, R', hnR⟩ : ∃ AR nR, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xc8a
      (lenW (nodeAt m a used) 0) (viewK m a e lv w (used + 1)) AR nR ∧ nR = 24 :=
    ⟨_, _, RQ.weaken R (by unfold viewK; wkr), rfl⟩
  obtain ⟨t, g, st⟩ := R'.1 C.placed u (C.start h.pc)
  have cr := Cr.nodeL ent adm hb hs 0 (by decide) C hal hu st (fun x v hx => hx)
  have hm : t.mem = writes u.mem (lenW (nodeAt m a used) 0) := st.mem
  have hx : nodeAt m a used + 32 ≤ 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  have hin := lenW_in (nodeAt m a used) 0 hx
  have keep : ∀ p, ¬Within (nodeAt m a used) 32 p → t.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [hm]
    exact writes_read8_keep fun y hy j hj he => hp (he ▸ hin y hy j hj)
  have fk : ∀ kk, kk + 8 ≤ 112 → t.mem.read64 (sp1 e + ofN kk) = u.mem.read64 (sp1 e + ofN kk) := fun kk hkk =>
    Ssz.RISCV64.Bytes.read64_eq u.mem t.mem _ (fun j hj => keep _ fun hw =>
      (adm.stackApart _ (fr_stack hb big (k := kk) hkk hj)).2.2 (callW_br ent hs o1 o2 hw).1)
  have loW : t.mem.read64 (sp1 e + 0x60) = ofN (spM 32) := (fk 96 (by omega)).trans h.loW
  have dW : t.mem.read64 (sp1 e + 0x58) = ofN (2 * 32) := (fk 88 (by omega)).trans h.dW
  obtain ⟨t2, A2, g2, q2, h36⟩ := tree37 ent adm hb hs cr st.pc (fun _ => by rw [List.length_append]; simp [hal])
    (lo := spM 32) (d := 64) loW dW (by omega)
    (by rw [h.hd, depthSpine_eq]) (Or.inr ⟨h.hd, 32, inSp hk⟩) (spM_lt 32)
  rw [lw0] at h36
  exact ⟨t2, _, _, (Seg.lift C.auth g).trans g2, fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact R'.2 x hx
    · exact q2 x hx, by omega, h36⟩

end

end Ssz.RISCV64.ssz_build_proof
