import SszProofs.RISCV64.ssz_encode_value.Fields1b

/-! Pass 1 of label 40: one whole field, variable (a hole) or fixed (a call). -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The walk state after `k` fields of pass 1. -/
abbrev P1 (C : Call) (v k : Nat) : ByteArray := fixedPre (FW C) v (fsOf C) k .empty

/-- The steps of field `k` in pass 1. -/
def step1 (C : Call) (v k : Nat) : Nat :=
  if fieldVariable (fld C k) = true then 12
  else 25 + stepsFor (cbLen C (fld C k).node (fieldSlot v (fld C k)))
    (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) (fld C k).node)

theorem fixedPre_le_pass (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (out : ByteArray)
    (hg : ∀ o f, o.size ≤ (fixedStep child v o f).size) :
    (fixedPre child v fs k out).size ≤ (encFixedPass child v fs out).size := by
  unfold fixedPre encFixedPass
  conv => rhs; rw [← List.take_append_drop k fs, List.foldl_append]
  exact fold_mono _ hg _ _

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include IH hBl hBb href hb

theorem P1_le (k : Nat) : (P1 C v k).size ≤ encodedLength C.m C.a := by
  rw [len_fin href, Wfin, (step_fields hb .empty).1, Ssz.Proofs.Reference.EncodeWalk.fields_passes]
  have hc : ∀ j t o, o.size ≤ (FW C j t o).size := fun j t o => walk_size _ _ _ _ _ _
  refine Nat.le_trans (fixedPre_le_pass _ _ _ _ _ fun o f => ?_) ?_
  · unfold fixedStep; split
    · simp
    · exact hc _ _ _
  · unfold encVarPass
    exact fold_mono _ (fun o f => by
      split
      · exact Nat.le_trans (patch_size _ _ _) (hc _ _ _)
      · exact Nat.le_refl _) _ _

/-- One field of pass 1. -/
theorem iterP1 {n : Nat} (hn : (fsOf C).length = n) {k : Nat} (hk : k < (fsOf C).length) :
    RunG C 0x1190 (viewP1 C v n k) (fun e m' => Inv C e m' (P1 C v k) (holes1 C k))
      0x1190 (viewP1 C v n (k + 1)) (fun e m' => Inv C e m' (P1 C v (k + 1)) (holes1 C (k + 1)))
      (step1 C v k) := by
  subst hn
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  have sp := span_ge
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  have pre := p1pre IH hBl hBb href hb hk (M := fun e m' => Inv C e m' (P1 C v k) (holes1 C k)) Inv.any
  have hsucc : P1 C v (k + 1) = fixedStep (FW C) v (P1 C v k) (fld C k) := by
    rw [fld_eq hk]; exact fixedPre_succ _ _ _ _ hk _
  have hoff : (P1 C v k).size = (fld C k).sszOffset := by
    rw [fld_eq hk]; exact pass1_offset_entry href hb hk
  have hfl : (fld C k).flags < 2 ^ 64 := by
    rw [fld_rec hk]; exact ssz_child_level.u64_lt _ _
  have hle1 := P1_le IH hBl hBb href hb (k + 1)
  by_cases hv : fieldVariable (fld C k) = true
  · -- a variable field: a hole of 4 bytes
    have hf1 : (fld C k).flags % 2 = 1 := by
      have := hv; unfold fieldVariable at this; exact of_decide_eq_true this
    have hP : P1 C v (k + 1) = P1 C v k ++ holeBytes 4 := by rw [hsucc]; unfold fixedStep; rw [if_pos hv]
    have hsz : (P1 C v (k + 1)).size = (P1 C v k).size + 4 := by
      rw [hP, ByteArray.size_append]; rfl
    have S := (((pre.trans (G.brF at_194 (by omega) (by decide)
        (vx := fun _ _ => ofN ((fld C k).flags % 2)) (vy := fun _ _ => 0) (fun _ _ _ => by simp [viewP1a, upd])
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp only [Branch.taken, beq_eq_false_iff_ne, hf1]; decide))).trans
      (G.ld at_198 (by omega) (by decide) (by decide) (vb := ofN C.a.cursor)
        (val := fun _ _ => ofN (out C.m C.a + (P1 C v k).size))
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canRCur)
        (fun e m' g mem I => by rw [add0]; exact I.cur64 g) (fun e m' g => by rw [add0]; exact g.qCurR))).trans
      (G.addi at_19c (by omega) (by decide) (by decide) (v := fun _ _ => ofN (out C.m C.a + (P1 C v k).size))
        (val := fun _ _ => ofN (out C.m C.a + (P1 C v (k + 1)).size)) (fun _ _ _ => by simp [upd])
        (fun _ _ _ => by rw [hsz]; addrEq))).trans
      (G.sd at_19e (by omega) (by decide) (vb := ofN C.a.cursor)
        (vr := fun _ _ => ofN (out C.m C.a + (P1 C v (k + 1)).size))
        (M' := fun e m' => Inv C e m' (P1 C v (k + 1)) (holes1 C (k + 1))) (N' := 0x11b2)
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp [upd]) (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canWCur)
        (fun e m' g mem I => by
          rw [add0]
          refine I.stCur g hle1 fun i hi hh => ?_
          have hi' : i < (P1 C v k).size := by
            by_contra hc
            exact hh ⟨k, by omega, hv, by omega, by omega⟩
          refine ⟨hi', fun h => hh ?_, ?_⟩
          · obtain ⟨j, hj, h1, h2, h3⟩ := h; exact ⟨j, by omega, h1, h2, h3⟩
          · simp only [hP]; exact ByteArray.getElem_append_left hi')
        (fun e m' g => by rw [add0]; exact g.qCurW))
    have S2 := ((S.trans (G.jump at_1a2 (by omega) (by decide) (T := 0x11e4) (by decide))).trans
      (G.addi at_1d4 (by omega) (by decide) (by decide) (v := fun _ _ => ofN k) (val := fun _ _ => ofN (k + 1))
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by addrEq))).trans
      (G.jump at_1d6 (by omega) (by decide) (T := 0x1190) (by decide))
    refine (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)).le ?_
    · intro e m' _; unfold viewP1 coreL; wk
    · unfold step1; rw [if_pos hv]
  · -- a fixed field: a call
    have hv0 : fieldVariable (fld C k) = false := by simpa using hv
    have hf0 : (fld C k).flags % 2 = 0 := by
      have := hv0; unfold fieldVariable at this; simp at this; omega
    have hP : P1 C v (k + 1) = FW C (fld C k).node (fieldSlot v (fld C k)) (P1 C v k) := by
      rw [hsucc]; unfold fixedStep; rw [if_neg (by rw [hv0]; decide)]; try rfl
    have hpc : ParentCall C.m C.a (fld C k).node (fieldSlot v (fld C k)) (P1 C v k) := by
      have h0 := hv0; rw [fld_eq hk] at h0
      rw [fld_eq hk]; exact .fieldFixed hb hk h0
    have hfx' : v + (fld C k).memOffset < 2 ^ 64 := by
      have h0 := hv0; rw [fld_eq hk] at h0
      have h3 := ((fields_reads href hb hk).1 h0).1
      rw [fld_eq hk]; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
    obtain ⟨hdv, hsv⟩ := entry_parts href
    obtain ⟨cnode, hcn, hfv⟩ := field_node hdv.2.2.2.2.2.2.2.2.1 hsv.1 hb hk
    have hfv' : fieldVariable (fld C k) = decide (cnode.sszSize = 0) := by rw [fld_eq hk]; exact hfv
    have hcs : cnode.sszSize ≠ 0 := by
      intro hz; rw [hv0, hz] at hfv'; simp at hfv'
    have hfs : (nodeRec (D C.m C.a) (fld C k).node).sszSize ≠ 0 := by
      rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of (by rw [fld_eq hk]; exact hcn)]; exact hcs
    have hokF : okOf C (fld C k).node (fieldSlot v (fld C k)) = true := okOf_fixed href hpc hfs
    have hnode : (fld C k).node < (D C.m C.a).nodesCount := by
      rw [fld_eq hk]; exact Ssz.Proofs.Reference.MerkleReaders.node_lt hcn
    have hj : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + k < (D C.m C.a).fieldsCount := by omega
    have hfa : fa0 C + 32 * k + 32 ≤ 2 ^ 64 ∧ (fa0 C + 32 * k) % 8 = 0 := by
      obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout href
      have := fieldAddr_k C k
      unfold Descriptor.fieldAddr fieldStride D at *; simp only [descriptorAt] at *; constructor <;> omega
    have hmo : u64At C.m (fa0 C + 32 * k + 8) = (fld C k).memOffset := by rw [fld_rec hk, ← fieldAddr_k]; rfl
    have hnd : u64At C.m (fa0 C + 32 * k + 0) = (fld C k).node := by rw [fld_rec hk, ← fieldAddr_k]; rfl
    have hnd64 : (fld C k).node < 2 ^ 64 := by rw [← hnd]; exact ssz_child_level.u64_lt _ _
    have hpub8 := field_nc href hj (k := 8) (by omega)
    have hpub0 := field_nc href hj (k := 0) (by omega)
    rw [fieldAddr_k] at hpub8 hpub0
    obtain ⟨hcn8, hcf, -⟩ := ctx_facts href
    have hctxn : u64At C.m (C.a.ctx + 0) = C.a.desc + (D C.m C.a).nodesOffset := (ctx_tables href).1
    have hNA : ofN ((fld C k).node * 72) + ofN (u64At C.m (C.a.ctx + 0)) = ofN ((D C.m C.a).nodeAddr (fld C k).node) := by
      have e1 : (fld C k).node * 72 + (C.a.desc + (D C.m C.a).nodesOffset) = (D C.m C.a).nodeAddr (fld C k).node := by
        have hb' : (D C.m C.a).base = C.a.desc := rfl
        unfold Descriptor.nodeAddr nodeStride; omega
      rw [hctxn, ← BitVec.ofNat_add, e1]
    have S := (((pre.trans (G.brT at_194 (by omega) (by decide) (T := 0x11b4)
        (vx := fun _ _ => ofN ((fld C k).flags % 2)) (vy := fun _ _ => 0) (fun _ _ _ => by simp [viewP1a, upd])
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp [Branch.taken, hf0]) (by decide))).trans
      (G.ldp at_1a4 (by omega) (by decide) (by decide) (vb := ofN (fa0 C + 32 * k)) (x := fa0 C + 32 * k + 8)
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]) (by addrEq)
        (by omega) (by omega) hpub8 Inv.any)).trans
      (G.add at_1a8 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (fa0 C + 32 * k + 8)))
        (vy := fun _ _ => ofN v) (val := fun _ _ => ofN (v + (fld C k).memOffset)) (fun _ _ _ => by simp [upd])
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by rw [hmo, Nat.add_comm, BitVec.ofNat_add]))).trans
      (G.ldp at_1aa (by omega) (by decide) (by decide) (vb := ofN (fa0 C + 32 * k)) (x := fa0 C + 32 * k + 0)
        (N' := 0x11be) (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply])
        (by rw [add0]; rfl) (by omega) (by omega) hpub0 Inv.any)
    have S2 := (((S.trans (G.ldp at_1ae (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 0)
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (by rw [add0]; rfl) (by omega) (by omega) (ctx_pub href (k := 0) (by omega)) Inv.any)).trans
      (G.li at_1b2 (by omega) (by decide) (by decide))).trans
      (G.mul at_1b6 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (fa0 C + 32 * k + 0)))
        (vy := fun _ _ => 0x48)
        (val := fun _ _ => ofN ((fld C k).node * 72)) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
        (fun _ _ _ => by simp [upd]) (fun _ _ _ => by rw [toNat_of (ssz_child_level.u64_lt _ _), hnd]; rfl))).trans
      (G.add at_1ba (by omega) (by decide) (by decide) (vx := fun _ _ => ofN ((fld C k).node * 72))
        (vy := fun _ _ => ofN (u64At C.m (C.a.ctx + 0))) (val := fun _ _ => ofN ((D C.m C.a).nodeAddr (fld C k).node))
        (N' := 0x11cc) (fun _ _ _ => by simp [upd])
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]) (fun _ _ _ => hNA))
    have S3 := S2.trans (serGok IH hBl hBb call1b6 (t := fieldSlot v (fld C k)) hpc
      ⟨show v + (fld C k).memOffset < 2 ^ 64 by omega, show v < 2 ^ 64 by omega, show 0 < 2 ^ 64 by decide⟩
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]) (by decide) hokF)
    have S4 := ((S3.trans (G.brF at_1d0 (by omega) (by decide) (vx := fun _ _ => 0) (vy := fun _ _ => 0)
        (fun _ _ _ => by simp [okV, upd])
        (fun _ _ _ => by rw [okV_of (by decide) (by decide)]; simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp [Branch.taken]))).trans
      (G.addi at_1d4 (by omega) (by decide) (by decide) (v := fun _ _ => ofN k)
        (val := fun _ _ => ofN (k + 1))
        (fun _ _ _ => by rw [okV_of (by decide) (by decide)]; simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by addrEq))).trans
      (G.jump at_1d6 (by omega) (by decide) (T := 0x1190) (by decide))
    refine (RunG.mono S4 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
    · intro e m' _; unfold viewP1 coreL; wk
    · intro e m' g mem I
      rw [hP]
      exact I.holes fun i h => by
        obtain ⟨j, hj, h1, h2, h3⟩ := h
        exact ⟨j, by omega, h1, h2, h3⟩
    · unfold step1; rw [if_neg hv]; omega

end

end Ssz.RISCV64.ssz_encode_value
