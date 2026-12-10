import SszProofs.RISCV64.ssz_build_proof.Spine1

/-! `ssz_build_proof`: the head of the spine loop at 0xd74 (`AtSp`, `spGo`, `spEnd`, `spPast`). -/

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

/-- The machine's `lo` at spine level `k`: `spineLo k`, and `2^64 - 1` after the last level. -/
def spM (k : Nat) : Nat := if k ≤ 32 then Ssz.Reference.spineLo k else 2 ^ 64 - 1

theorem spM_lt (k : Nat) : spM k < 2 ^ 64 := by
  unfold spM
  split
  · rename_i h
    have h1 : Ssz.Reference.spineLo k ≤ Ssz.Reference.spineLo 32 := Ssz.Reference.spineLo_mono h
    have h2 : Ssz.Reference.spineLo 32 < 2 ^ 64 := by unfold Ssz.Reference.spineLo; decide
    omega
  · omega

/-- The state at the head of the spine loop (0xd74), spine level `k`: `lo` in slot 0x60, `d` in 0x58. -/
structure AtSp (b : Nat) (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (k : Nat) (u : CPU) : Prop where
  cr : Cr b e m a P lv w i s used acc u
  pc : u.pc = e.base + ofN 0xd74
  loW : u.mem.read64 (sp1 e + 0x60) = ofN (spM k)
  dW : u.mem.read64 (sp1 e + 0x58) = ofN (2 * k)
  hd : (refL m a i s).depth = depthSpine
  hk : k ≤ 33
  alen : P = 1 → acc.length = used

/-- The registers after the head of a turn (0xd74 to 0xd96). -/
def viewSp (m : Bytes) (a : Args) (e : Env) (lv w used lo d cnt bit P : Nat) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (18, ofN lv), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a)), (25, ofN (used + 1)),
    (26, ofN w), (5, ofN (dD m a - used - 1)), (6, ofN lo), (7, ofN cnt), (28, ofN bit), (29, ofN d), (30, ofN P)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxRecDepth 100000 in
/-- `t` = 0: the end of the pass (0xd74 to 0xe1c). -/
theorem spEnd (h : Cr b e m a P lv w i s used acc u) (ht : dD m a - used = 0) :
    RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xe1c []
      (Function.update (viewK m a e lv w used) 5 (some (ofN (dD m a - used)))) [.fetch (e.base + ofN 0xd74) 4, .fetch (e.base + ofN 0xd78) 4] 2 :=
  (q1 hfq (subRv (R := viewK m a e lv w used) at_264 (by imgB) (by decide) rfl (by decide) rfl rfl (sub_of h.usedLe (by have := dD_lt m a; omega)))).trans
    (q1 hfq (brT (T := 0xe1c) at_268 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (t_lt m a used)]; exact decide_eq_true (by rw [ht]; rfl)) (by decide)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The first five instructions of the head: `lo` and `count` are loaded. -/
theorem spLoad (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtSp b e m a P lv w i s used acc k u)
    (hu : used < dD m a) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xd82 []
      (Function.update (Function.update (Function.update (viewK m a e lv w used) 5 (some (ofN (dD m a - used))))
        6 (some (ofN (spM k)))) 7 (some (ofN (refL m a i s).count))) A 4 := by
  have C := h.cr
  obtain ⟨f1, f2, f3⟩ := st_fits ent C.st
  have lv8 : lv % 8 = 0 := by have := C.st.w8; have := C.st.wEq; unfold levelSize at *; omega
  have := dD_lt m a
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb C.auth (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x60) = ofN (spM k) := h.loW
  obtain ⟨l3, c3, v3, q3'⟩ := ldS ent adm C.auth (x := lv + 8) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x8) (BitVec.ofNat_add _ _).symm
  rw [(lvF C.st).2.1] at v3
  have R : RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) _ _ _ _ _ :=
    (((q1 hfq (subRv (base := e.base) (c0 := u) (R := viewK m a e lv w used) at_264 (by imgB) (by decide) rfl (by decide) rfl rfl
      (sub_of C.usedLe (by omega)))).trans
    (q1 hfq (brF at_268 (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (t_lt m a used)]; exact decide_eq_false (by simp; omega))))).trans
    (q2 hfq (load at_26c (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q2 hfq (load at_26e (by imgB) (by decide) rfl (by decide) rfl l3 c3 v3) q3')
  exact ⟨_, RQ.congrW R rfl⟩

set_option maxRecDepth 100000 in
/-- `count ≤ lo`: `SSZ_PATH_PAST_SPINE`. -/
theorem spPast (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtSp b e m a P lv w i s used acc k u)
    (hu : used < dD m a) (hc : (refL m a i s).count ≤ spM k) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xe60 [] R A 6 ∧
      R 2 = some (sp1 e) ∧ R 10 = some (ofN 0x20) := by
  obtain ⟨A0, R0⟩ := spLoad ent adm hb h hu
  have cl := (refL_lt h.cr.st).2.2.2.2
  have := spM_lt k
  have R1 := R0.trans (q1 hfq (brT (T := 0xe5c) at_272 (by imgB) (by decide) rfl rfl
    (by rw [tk_geu (by omega) cl]; exact decide_eq_true hc) (by decide)))
  refine ⟨_, _, R1.trans exPastG, ?_, ?_⟩
  · simp only [Function.update_of_ne (show (2 : Reg) ≠ 10 by decide), Function.update_of_ne (show (2 : Reg) ≠ 7 by decide),
      Function.update_of_ne (show (2 : Reg) ≠ 6 by decide), Function.update_of_ne (show (2 : Reg) ≠ 5 by decide)]
    unfold viewK; rfl
  · simp only [Function.update_self]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `lo < count`: the head up to the test of the bit (0xd96). -/
theorem spGo (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtSp b e m a P lv w i s used acc k u)
    (hu : used < dD m a) (hc : spM k < (refL m a i s).count) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) 0xd96 []
      (viewSp m a e lv w used (spM k) (2 * k) (refL m a i s).count (bitM m a used) P) A 11 := by
  obtain ⟨A0, R0⟩ := spLoad ent adm hb h hu
  have C := h.cr
  have cl := (refL_lt C.st).2.2.2.2
  have := spM_lt k
  have := dD_lt m a
  have ix : index m a < 2 ^ 64 := u64_lt _ _
  have hk := h.hk
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb C.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  obtain ⟨l2, c2, q2'⟩ := ldF adm hb C.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x58) = ofN (2 * k) := h.dW
  have v2 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN P := C.pass
  have R : RQ Tr e.base u (Q b e m a) 0xd74 [] (viewK m a e lv w used) _ _ _ _ _ :=
    ((((((R0.trans (q1 hfq (brF at_272 (by imgB) (by decide) rfl rfl
      (by rw [tk_geu (by omega) cl]; exact decide_eq_false (by omega))))).trans
    (q1 hfq (addiRv at_276 (by imgB) (by decide) rfl (by decide) rfl (BitVec.ofNat_add used 1).symm))).trans
    (q1 hfq (addiRv at_278 (by imgB) (by decide) rfl (by decide) rfl
      (dec1 (x := dD m a - used) (by omega) (by omega))))).trans
    (q1 hfq (aluRv at_27a (by imgB) (by decide) rfl (by decide) rfl rfl
      (srl_val (x := index m a) (n := dD m a - used - 1) ix (by omega))))).trans
    (q1 hfq (andiRv at_27e (by imgB) (by decide) rfl (by decide) rfl
      (and1_val (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ix))))).trans
    (q2 hfq (load at_282 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q2 hfq (load at_284 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')
  exact ⟨_, RQ.weaken R (by unfold viewSp bitM idxBit; wkr)⟩

end

end Ssz.RISCV64.ssz_build_proof
