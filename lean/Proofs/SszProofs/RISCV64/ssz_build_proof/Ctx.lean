import SszProofs.RISCV64.ssz_build_proof.Fin

/-! `ssz_build_proof` after the scratch check (offsets 0x18ce to 0x1918): SETUP_CTX fills the
`Ctx` at `scratch + 96` and the `sha` header at `scratch + 8`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.VL2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The scratch passes the check only when it has at least 256 bytes. -/
theorem big_scr {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) (h : ¬scr m a < nScr m a) : 256 ≤ scr m a := by
  have e1 := need_eq hv
  have e2 := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type hv
  unfold scrWork at e2
  omega

/-- The zero table address that `lla` computes. -/
def zvB (base : Addr) : Addr := base + ofN 0x190c + 0x0 + 0x354

theorem zvB_eq (base : Addr) : zvB base = ssz_hash_tree_root.zv base := by
  unfold zvB ssz_hash_tree_root.zv; bv_omega

/-- The stores of SETUP_CTX. -/
def scrW (base : Addr) (m : Bytes) (a : Args) : List (Addr × Addr) :=
  [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)), (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a)),
    (ofN (a.scratch + 96) + 0x10, 0), (ofN (a.scratch + 96) + 0x18, 0), (ofN (a.scratch + 96) + 0x20, ofN (a.scratch + 8)),
    (ofN (a.scratch + 8) + 0x0, 0x58), (ofN (a.scratch + 8) + 0x8, 0x18), (ofN (a.scratch + 8) + 0x10, 0x40),
    (ofN (a.scratch + 96) + 0x28, zvB base)]

/-- The registers SETUP_CTX keeps, and the `Ctx` address. -/
def viewX (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)),
    (10, ofN a.type), (23, ofN (nd m a)), (9, ofN (a.scratch + 96))]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The bytes `[scratch + 8, scratch + 144)` that SETUP_CTX writes. -/
def InScr (a : Args) (p : Address) : Prop := Within (a.scratch + 8) 136 p

theorem inScr_of (hF : a.scratch + 144 ≤ 2 ^ 64) {j : Nat} (hj : 8 ≤ j) (hj' : j + 8 ≤ 144) {ad : Addr}
    (had : ad = ofN (a.scratch + j)) {i : Nat} (hi : i < 8) : InScr a (ad + ofN i) := by
  subst had
  unfold InScr Within
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem scrW_in (hF : a.scratch + 144 ≤ 2 ^ 64) (base : Addr) : ∀ w ∈ scrW base m a, ∀ i < 8, InScr a (w.1 + ofN i) := by
  intro w hw i hi
  simp only [scrW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inScr_of hF (j := 96) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 104) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 112) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 120) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 128) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 8) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 16) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 24) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 136) (by omega) (by omega) (by addrEqH) hi

/-- A scratch byte of SETUP_CTX is writable once the check passes. -/
theorem inScr_w (hs : 144 ≤ scr m a) {p : Address} (h : InScr a p) : writable m a p := by
  right; unfold scratchBytes Within scratchSize; unfold InScr Within at h; unfold scr at hs; omega

/-- A store of SETUP_CTX: aligned, writable, passing the footprint check. -/
theorem st_scr (ent : entry m a) (adm : Adm b e m a) (hs : 144 ≤ scr m a) {j : Nat} (hj8 : 8 ≤ j)
    (hj : j + 8 ≤ 144) (hjA : j % 8 = 0) {ad : Addr} (had : ad = ofN (a.scratch + j)) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canWrite ad 8 = true ∧ Q b e m a (.write ad .double) := by
  have F := facts ent adm
  have sF := F.sF
  have sA := F.sA
  have wr : ∀ i < 8, writable m a (ad + ofN i) := fun i hi => inScr_w hs (inScr_of (by omega) hj8 hj had hi)
  subst had
  refine ⟨by rw [toNat_of (by omega)]; omega, ?_, ?_⟩
  · apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    exact (adm.writePerm _ (wr i hi)).2
  · apply Footprint.ok_write
    intro i hi _ _
    exact wr i hi

/-- A word of the descriptor is neither a stack byte nor a SETUP_CTX byte. -/
theorem desc_away (ent : entry m a) (adm : Adm b e m a) (hs144 : 144 ≤ scr m a) {x : Nat} (h : ReadOk m a x)
    (hd : ∀ i < 8, descriptorBytes m a.type (ofN (x + i))) {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i) ∨ InScr a (w.1 + ofN i)) : Away W (ofN x) := by
  apply away_of (fun p => Machine.stack b e p ∨ InScr a p) hW
  intro i hi hc
  rw [← BitVec.ofNat_add] at hc
  rcases hc with hc | hc
  · exact (adm.stackApart _ hc).2.1 (h.rd i hi)
  · have h1 := hd i hi
    have hS := ent.2.2.2.2.2.2.1.1
    unfold descriptorBytes Within at h1
    unfold InScr Within at hc
    unfold Apart scratchSize at hS
    unfold scr at hs144
    omega

theorem desc_in (hv : DescriptorValid m a.type) {k : Nat} (hk : k ≤ 40) (hk8 : k % 8 = 0) :
    ∀ i < 8, descriptorBytes m a.type (ofN (a.type + k + i)) := by
  obtain ⟨tA, tF, no, -, -, -, s48⟩ := desc_facts hv
  intro i hi
  unfold descriptorBytes Within
  rw [toNat_of (by omega)]
  simp only [descriptorAt]
  omega

set_option maxRecDepth 100000 in
theorem ctxA (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (hbig : ¬scr m a < nScr m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x18ce (enterWrites e.cpu) (viewC m a e) 0x18e6
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewX m a e) A 7 := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have eS := ssz_hash_tree_root.enter_stack (e := e) (by omega) big
  obtain ⟨l1, c1, v1, q1'⟩ := ldOk adm (rd_desc hv (k := 8) (by omega) rfl)
    (desc_away ent adm (by omega) (rd_desc hv (k := 8) (by omega) rfl) (desc_in hv (k := 8) (by omega) rfl)
      (fun w hw i hi => Or.inl (eS w hw i hi)))
    (ad := ofN a.type + 0x8) (by addrEqH)
  have hW2 : ∀ w ∈ enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a))], ∀ i < 8,
      Machine.stack b e (w.1 + ofN i) ∨ InScr a (w.1 + ofN i) := by
    intro w hw i hi
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact Or.inl (eS w hw i hi)
    · exact Or.inr (inScr_of (by omega) (j := 96) (by omega) (by omega) (by addrEqH) hi)
  obtain ⟨l2, c2, v2, q2'⟩ := ldOk adm (rd_desc hv (k := 24) (by omega) rfl)
    (desc_away ent adm (by omega) (rd_desc hv (k := 24) (by omega) rfl) (desc_in hv (k := 24) (by omega) rfl) hW2)
    (ad := ofN a.type + 0x18) (by addrEqH)
  obtain ⟨s1a, s1c, s1q⟩ := st_scr ent adm (by omega) (j := 96) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x0) (by addrEqH)
  obtain ⟨s2a, s2c, s2q⟩ := st_scr ent adm (by omega) (j := 104) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x8) (by addrEqH)
  have C0 : RQ Tr e.base e.cpu (Q b e m a) 0x18ce (enterWrites e.cpu) (viewC m a e) 0x18ce (enterWrites e.cpu)
      (viewC m a e) [] 0 := ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((((((C0.trans (q1 hf (addiRv at_4e (by imgB) (by decide) rfl (by decide) (v := ofN a.scratch) rfl
      (val := ofN (a.scratch + 96)) (by addrEqH)))).trans
    (q2 hf (load at_52 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hf (addRv at_56 (by imgB) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + nOff m a))
      (by unfold nOff; addrEqH)))).trans
    (q2 hf (store at_58 (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hf (load at_5c (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q1 hf (addRv at_60 (by imgB) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + fOff m a))
      (by unfold fOff; addrEqH)))).trans
    (q2 hf (store at_62 (by imgB) (by decide) rfl rfl s2a s2c) s2q))
  refine ⟨_, RQ.congrW (RQ.weaken C (by unfold viewX; wkr)) ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]

set_option maxRecDepth 100000 in
theorem ctxB (ent : entry m a) (adm : Adm b e m a) (hbig : ¬scr m a < nScr m a) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x18e6
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewX m a e) 0x1918
      (enterWrites e.cpu ++ scrW e.base m a) (viewX m a e) A 13 := by
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  obtain ⟨s3a, s3c, s3q⟩ := st_scr ent adm (by omega) (j := 112) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x10) (by addrEqH)
  obtain ⟨s4a, s4c, s4q⟩ := st_scr ent adm (by omega) (j := 120) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x18) (by addrEqH)
  obtain ⟨s5a, s5c, s5q⟩ := st_scr ent adm (by omega) (j := 128) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x20) (by addrEqH)
  obtain ⟨s6a, s6c, s6q⟩ := st_scr ent adm (by omega) (j := 8) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 8) + 0x0) (by addrEqH)
  obtain ⟨s7a, s7c, s7q⟩ := st_scr ent adm (by omega) (j := 16) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 8) + 0x8) (by addrEqH)
  obtain ⟨s8a, s8c, s8q⟩ := st_scr ent adm (by omega) (j := 24) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 8) + 0x10) (by addrEqH)
  obtain ⟨s9a, s9c, s9q⟩ := st_scr ent adm (by omega) (j := 136) (by omega) (by omega) (by omega)
    (ad := ofN (a.scratch + 96) + 0x28) (by addrEqH)
  have C0 : RQ Tr e.base e.cpu (Q b e m a) 0x18e6
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewX m a e) 0x18e6
      (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)),
        (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a))]) (viewX m a e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C1 := ((((C0.trans (q2 hf (storeZ at_66 (by imgB) (by decide) rfl s3a s3c) s3q)).trans
    (q2 hf (storeZ at_6a (by imgB) (by decide) rfl s4a s4c) s4q)).trans
    (q1 hf (addiRv at_6e (by imgB) (by decide) rfl (by decide) rfl (val := ofN (a.scratch + 8)) (by addrEqH)))).trans
    (q2 hf (store at_72 (by imgB) (by decide) rfl rfl s5a s5c) s5q))
  have C1w := RQ.weaken C1 (R2 := regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (10, ofN a.type), (23, ofN (nd m a)), (9, ofN (a.scratch + 96)),
    (5, ofN (a.scratch + 8))]) (by unfold viewX; wkr)
  have C := (((((((((C1w.trans (q1 hf (liR at_76 (by imgB) (by decide) rfl (by decide)))).trans
    (q2 hf (store at_7a (by imgB) (by decide) rfl rfl s6a s6c) s6q)).trans
    (q1 hf (liR at_7e (by imgB) (by decide) rfl (by decide)))).trans
    (q2 hf (store at_80 (by imgB) (by decide) rfl rfl s7a s7c) s7q)).trans
    (q1 hf (liR at_84 (by imgB) (by decide) rfl (by decide)))).trans
    (q2 hf (store at_88 (by imgB) (by decide) rfl rfl s8a s8c) s8q)).trans
    (q1 hf (auipcR at_8c (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hf (addiR at_90 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_94 (by imgB) (by decide) rfl rfl s9a s9c) s9q))
  refine ⟨_, RQ.congrW (RQ.weaken C (by unfold viewX; wkr)) ?_⟩
  simp only [scrW, zvB, List.append_assoc, List.cons_append, List.nil_append]

end

end Ssz.RISCV64.ssz_build_proof
