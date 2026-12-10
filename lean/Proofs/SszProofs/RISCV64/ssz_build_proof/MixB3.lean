import SszProofs.RISCV64.ssz_build_proof.MixB2
import SszProofs.RISCV64.ssz_build_proof.Seg70b

/-! `ssz_build_proof`: the state after the length word of a left mixin turn in pass 1
(`Cr.node`), and the run of the turn (`mixL1`, label 31 to label 35). -/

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
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxHeartbeats 2000000 in
/-- After the length word of turn `used` in pass 1. -/
theorem Cr.node (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (hl : acc.length = used) (hu : used < dD m a) {N : Nat} {R : Regs}
    {t : CPU} (st : St Tr e.base u N (lenW (nodeAt m a used) (refL m a i s).length) R t)
    (hR : ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v) :
    Cr b e m a 1 lv w i s (used + 1) (acc ++ [lengthWord (refL m a i s).length]) t := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hm : t.mem = writes u.mem (lenW (nodeAt m a used) (refL m a i s).length) := st.mem
  obtain ⟨-, -, hbr⟩ := h.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  have hx : nodeAt m a used + 32 ≤ 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  have hin := lenW_in (nodeAt m a used) (refL m a i s).length hx
  have cw : ∀ y ∈ lenW (nodeAt m a used) (refL m a i s).length, ∀ j < 8, CallW m a (y.1 + ofN j) :=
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
      exact (rootAt_mixin_nested u.mem hx (refL_lt h.st).2.2.1 (add0 _) rfl rfl rfl).trans
        (Ssz.Proofs.Reference.LevelWalk.mixinBytes_eq _ (refL_lt h.st).2.2.1)

set_option maxRecDepth 100000 in
/-- The left turn in pass 1: the length word, to label 35. -/
theorem mixL1 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (hl : acc.length = used)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hml : (refL m a i s).mixin = mixinLength)
    (hbit : bitM m a used = 0) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xc78
      (lenW (nodeAt m a used) (refL m a i s).length) R A 23 ∧
      ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v := by
  obtain ⟨A0, R0⟩ := r31m ent adm h hu hmx
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 1 := h.pass
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l2, c2, v2, q2'⟩ := ldS ent adm h.auth (x := lv + 56) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x38) (BitVec.ofNat_add _ _).symm
  rw [(lvF h.st).2.2.2.2] at v2
  obtain ⟨-, -, hbr⟩ := h.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  obtain ⟨sa0, sc0, sq0, -⟩ := stW ent adm hs h.auth (x := nodeAt m a used) (Or.inr ⟨by omega, by omega⟩) o8
    (ad := ofN (nodeAt m a used) + 0x0) (add0 _)
  obtain ⟨sa1, sc1, sq1, -⟩ := stW ent adm hs h.auth (x := nodeAt m a used + 8) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x8) (BitVec.ofNat_add _ _).symm
  obtain ⟨sa2, sc2, sq2, -⟩ := stW ent adm hs h.auth (x := nodeAt m a used + 16) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x10) (BitVec.ofNat_add _ _).symm
  obtain ⟨sa3, sc3, sq3, -⟩ := stW ent adm hs h.auth (x := nodeAt m a used + 24) (Or.inr ⟨by omega, by omega⟩)
    (by omega) (ad := ofN (nodeAt m a used) + 0x18) (BitVec.ofNat_add _ _).symm
  have R := (((((((((((R0.trans (q1 hfq (brF at_102 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; unfold bitM at this; omega)]; exact decide_eq_false (by have : idxBit (index m a) (dD m a - used - 1) = 0 := hbit; rw [this]; decide))))).trans
    (q2 hfq (load at_106 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brF at_108 (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q1 hfq (liR at_10c (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (brF at_10e (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_ne' (refL_lt h.st).2.1]; exact decide_eq_false (by rw [hml]; decide))))).trans
    (q2 hfq (load at_112 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q2 hfq (store at_116 (by imgB) (by decide) rfl rfl sa0 sc0) sq0)).trans
    (q2 hfq (storeZ at_11a (by imgB) (by decide) rfl sa1 sc1) sq1)).trans
    (q2 hfq (storeZ at_11e (by imgB) (by decide) rfl sa2 sc2) sq2)).trans
    (q2 hfq (storeZ at_122 (by imgB) (by decide) rfl sa3 sc3) sq3)).trans
    (q1 hfq (jumpR at_126 (by imgB) (by decide) (T := 0xc78) (by decide))))
  exact ⟨_, _, R, by unfold viewK; wkr⟩

end

end Ssz.RISCV64.ssz_build_proof
