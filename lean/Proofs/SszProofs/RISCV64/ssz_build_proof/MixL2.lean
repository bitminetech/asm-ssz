import SszProofs.RISCV64.ssz_build_proof.CallA
import SszProofs.RISCV64.ssz_build_proof.MixB3

/-! `ssz_build_proof`: the left turn at a level of mixin 2 in pass 1: the active fields word (`mixL2`, label 31 to label 35). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState afArgs activeFieldsWord_call)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (progStepsP progBody_mono)
open Ssz.Reference (walkMixinWord idxBit valueLevel)
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

open Ssz.Reference (subtreeRoot valueLevel)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The left turn at mixin 2 in pass 1: label 31 to the call of `ssz_active_fields_word` at 0xc40. -/
theorem mixL2a (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a 1 lv w i s used acc u)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hm2 : (refL m a i s).mixin = 2)
    (hbit : bitM m a used = 0) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xc40 [] R A 20 ∧
      (∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v) ∧
      R 10 = some (ofN (a.scratch + 96)) ∧ R 11 = some (ofN (u64At (fun p => u.mem.read8 p) (lv + 16))) ∧
      R 12 = some (ofN (nodeAt m a used)) := by
  obtain ⟨A0, R0⟩ := r31m ent adm h hu hmx
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 1 := h.pass
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  have lv8 : lv % 8 = 0 := by have := h.st.w8; have := h.st.wEq; unfold levelSize at *; omega
  obtain ⟨l2, c2, v2, q2'⟩ := ldS ent adm h.auth (x := lv + 16) (Or.inl ⟨by omega, by omega⟩) (by omega)
    (ad := ofN lv + 0x10) (BitVec.ofNat_add _ _).symm
  have R := (((((((R0.trans (q1 hfq (brF at_102 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; unfold bitM at this; omega)]; exact decide_eq_false (by have : idxBit (index m a) (dD m a - used - 1) = 0 := hbit; rw [this]; decide))))).trans
    (q2 hfq (load at_106 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brF at_108 (by imgB) (by decide) rfl rfl (by decide)))).trans
    (q1 hfq (liR at_10c (by imgB) (by decide) rfl (by decide)))).trans
    (q1 hfq (brT (T := 0xc38) at_10e (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_ne' (refL_lt h.st).2.1]; exact decide_eq_true (by rw [hm2]; decide)) (by decide)))).trans
    (q1 hfq (mvR at_128 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q2 hfq (load at_12a (by imgB) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
    (q1 hfq (mvR at_12e (by imgB) (by decide) rfl (by decide) rfl))
  refine ⟨_, _, RQ.congrW R rfl, ?_, ?_, ?_, ?_⟩
  · unfold viewK; wkr
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The left turn at mixin 2 in pass 1, as one segment: label 31 to label 35 with the active fields word written. -/
theorem mixL2 (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (pc : u.pc = e.base + ofN 0xbec) (hl : acc.length = used)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hm2 : (refL m a i s).mixin = 2)
    (hbit : bitM m a used = 0) :
    ∃ t A n cs, Seg e.base e.cpu.mem u 0 t 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 22 + afBb ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ t.pc = e.base + ofN 0xc78 ∧
      Cr b e m a 1 lv w i s (used + 1) (acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) t := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  obtain ⟨A0, R, R0, hR, r10, r11, r12⟩ := mixL2a ent adm (by omega) h hu hmx hm2 hbit
  obtain ⟨v, g0, st⟩ := R0.1 h.placed u (h.start pc)
  have cr := h.frame ent adm (by omega) hs st (used' := used + 1) hR (fun y hy => absurd hy List.not_mem_nil)
    (by omega) (fun _ => by omega)
  have hm : v.mem = writes u.mem [] := st.mem
  have AA : AtA b e m a lv w i s used acc 0xc40 v :=
    ⟨cr, st.pc, st.known 10 _ r10, by rw [st.known 11 _ r11, hm]; rfl, st.known 12 _ r12, hm2, hl⟩
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, cr1, -⟩ := callA ent adm (by omega) hbig AA at_130 (by imgB)
    (by decide) (by decide)
  have opc' : out.pc = e.base + ofN 0xc44 := by
    rw [opc, AA.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have R2 : RQ Tr e.base out (Q b e m a) 0xc44 [] (viewK m a e lv w (used + 1)) 0xc78 []
      (viewK m a e lv w (used + 1)) _ _ :=
    q1 hfq (jumpR (base := e.base) (c0 := out) (R := viewK m a e lv w (used + 1)) at_134 (by imgB) (by decide)
      (T := 0xc78) (by decide))
  obtain ⟨t2, g2, st2⟩ := R2.1 cr1.placed out (cr1.start opc')
  have cr2 := cr1.frame ent adm (by omega) hs st2 (used' := used + 1) (fun x v hx => hx)
    (fun y hy => absurd hy List.not_mem_nil) (by omega)
    (fun _ => by rw [List.length_append, List.length_singleton, hl]; omega)
  refine ⟨t2, A0 ++ A1 ++ _, _, _, ((Seg.lift h.auth g0).trans g1).trans (Seg.lift cr1.auth g2), fun x hx => ?_,
    by omega, fun c hc => ?_, st2.pc, cr2⟩
  · simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q1' x hx
    · exact R2.2 x hx
  · simp only [List.nil_append, List.append_nil] at hc
    exact hc1 c hc

end

end Ssz.RISCV64.ssz_build_proof
