import SszProofs.RISCV64.ssz_build_proof.Spine9

/-! `ssz_build_proof`: label 35 at the spine depth: the spine loop is entered with `lo` = 0 and `d` = 0 (`spine_entry`). -/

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
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Label 35 when the depth is the spine depth: to the head of the spine loop. -/
theorem spine_entry (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a P lv w i s used acc u) (pc : u.pc = e.base + ofN 0xc78) (hl : P = 1 → acc.length = used)
    (hd : (refL m a i s).depth = depthSpine) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 5 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtSp b e m a P lv w i s used acc 0 t := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have dlt := (refL_lt h.st).1
  obtain ⟨A0, R0⟩ := r35a ent adm hb h
  have R := R0.trans (q1 hfq (brT (T := 0xd74) at_174 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_eq' dlt]; exact decide_eq_true (hd.trans (by unfold depthSpine; decide))) (by decide)))
  obtain ⟨t, g, st⟩ := R.1 h.placed u (h.start pc)
  have cr := h.frame ent adm hb hs st (used' := used) (by unfold r35R viewK; wkr) (fun y hy => by
    simp only [entWp, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨96, by omega, by omega, by omega, rfl⟩
    · exact ⟨88, by omega, by omega, by omega, rfl⟩) h.usedLe (fun hP => by rw [hl hP]; omega)
  have hm : t.mem.read64 (sp1 e + 0x60) = 0 ∧ t.mem.read64 (sp1 e + 0x58) = 0 := by
    rw [st.mem]; exact spMem big u.mem [] 0 0
  exact ⟨t, _, Seg.lift h.auth g, R.2, cr, st.pc, by rw [spM_eq (Nat.zero_le _), Ssz.Reference.spineLo_zero]; exact hm.1,
    hm.2, hd, by omega, hl⟩

end

end Ssz.RISCV64.ssz_build_proof
