import SszProofs.RISCV64.ssz_build_proof.Spine4

/-! `ssz_build_proof`: the right turn of the spine loop in pass 1 (`stepR1`: the call of `ssz_subtree_root`, `spPost`). -/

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

/-- The registers at the call of a spine turn. -/
def viewCall (m : Bytes) (a : Args) (e : Env) (lv w used : Nat) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (18, ofN lv), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a)), (25, ofN (used + 1)),
    (26, ofN w), (10, ofN (a.scratch + 96)), (11, ofN lv), (12, sp1 e + 0x20), (13, ofN w), (14, ofN (nodeAt m a used))]

theorem node_val3 {m : Bytes} {a : Args} {used : Nat} (hu : used < dD m a) (hbr : a.branch < 2 ^ 64)
    (hx : 32 * (dD m a - (used + 1)) + a.branch < 2 ^ 64) :
    ofN (32 * (dD m a - (used + 1)) + a.branch) + 0x18 = ofN (nodeAt m a used) := by
  have : nodeAt m a used = a.branch + 24 + 32 * (dD m a - (used + 1)) := by unfold nodeAt; omega
  rw [node_val2, this]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {k : Nat} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- After the call: the two frame words are reloaded and the loop advances. -/
theorem spPost (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) {acc' : List ByteArray}
    {out : CPU} (C : Cr b e m a 1 lv w i s (used + 1) acc' out) (pc : out.pc = e.base + ofN 0xdfe)
    (hl : acc'.length = used + 1) (loW : out.mem.read64 (sp1 e + 0x60) = ofN (spM k))
    (dW : out.mem.read64 (sp1 e + 0x58) = ofN (2 * k)) (hk : k ≤ 32)
    (hd : (refL m a i s).depth = depthSpine) :
    ∃ t A n, Seg e.base e.cpu.mem out 0 t 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 12 ∧
      AtSp b e m a 1 lv w i s (used + 1) acc' (k + 1) t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb C.auth (k := 96) (by omega) (by omega) (ad := sp1 e + 0x60) rfl
  obtain ⟨l2, c2, q2'⟩ := ldF adm hb C.auth (k := 88) (by omega) (by omega) (ad := sp1 e + 0x58) rfl
  obtain ⟨A1, R1, R1', hR⟩ := spAdv (W := []) (lv := lv) (w := w) (m := m) (a := a) adm hb C.auth (used' := used + 1) hk
  have v1 : (writes out.mem []).read64 (sp1 e + 0x60) = ofN (spM k) := loW
  have v2 : (writes out.mem []).read64 (sp1 e + 0x58) = ofN (2 * k) := dW
  have R1ld : RQ Tr e.base out (Q b e m a) 0xdfe [] (viewK m a e lv w (used + 1)) 0xe02 []
      (viewLo m a e lv w (used + 1) (spM k) (2 * k)) _ 2 :=
    (q2 hfq (load (base := e.base) (c0 := out) (R := viewK m a e lv w (used + 1)) at_2ee (by imgB) (by decide)
      rfl (by decide) rfl l1 c1 v1) q1').trans
    (q2 hfq (load at_2f0 (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')
  have R := R1ld.trans R1'
  obtain ⟨t, g, st⟩ := R.1 C.placed out (C.start pc)
  have cr := C.frame ent adm hb hs st (used' := used + 1) hR (fun y hy => by
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨96, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩) C.usedLe (fun _ => by omega)
  have hm := spMem big out.mem [] (ofN (spM (k + 1))) (ofN (2 * (k + 1)))
  rw [← st.mem] at hm
  exact ⟨t, _, 2 + (if k < 32 then 9 else 10), Seg.lift C.auth g, R.2, by split_ifs <;> omega, cr, st.pc, hm.1, hm.2, hd,
    by omega, fun _ => hl⟩

end

end Ssz.RISCV64.ssz_build_proof
