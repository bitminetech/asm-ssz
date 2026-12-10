import SszProofs.RISCV64.ssz_encode_value.Fields2b

/-! Pass 2 of label 40: a variable field (its offset in write mode, then its call). -/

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

/-- The view at label 47: the pass-1 view and s6 = the field record. -/
def viewP2t (C : Call) (v n k : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(20, ofN v), (23, ofN (fa0 C)), (24, ofN n), (25, ofN (out C.m C.a)), (26, ofN k),
    (22, ofN (fa0 C + 32 * k))])

/-- The view at the call of a variable field: the label 47 view, `t1 = v + mem_offset`, `t3 = node`. -/
def viewP2c (C : Call) (v n k : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(20, ofN v), (23, ofN (fa0 C)), (24, ofN n), (25, ofN (out C.m C.a)), (26, ofN k),
    (22, ofN (fa0 C + 32 * k)), (6, ofN (v + (fld C k).memOffset)), (28, ofN ((D C.m C.a).nodeAddr (fld C k).node))])

theorem varPre_eq (C : Call) (v k : Nat) :
    varPre (FW C) v (fsOf C) k .empty = patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size := by
  unfold varPre; simp [fld]

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include IH hBl hBb href hb

/-- Label 47 to the loop head: the call of variable field `k`. -/
theorem p2tail {k : Nat} (hk : k < (fsOf C).length) (hv : fieldVariable (fld C k) = true) {H : Nat → Prop} :
    RunO C (okOf C (fld C k).node (fieldSlot v (fld C k)) = true) 0x123c (viewP2t C v (fsOf C).length k)
      (fun e m' => Inv C e m' (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) H)
      0x11ea (viewP1 C v (fsOf C).length (k + 1)) (fun e m' => Inv C e m' (P2 C v (k + 1)) H)
      (30 + stepsFor (cbLen C (fld C k).node (fieldSlot v (fld C k)))
        (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) (fld C k).node)) := by
  have sp := span_ge
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  have hP : P2 C v (k + 1) = FW C (fld C k).node (fieldSlot v (fld C k))
      (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) := by
    show varBefore _ _ _ (k + 1) _ = _
    rw [varBefore_succ _ _ _ _ hk, ← fld_eq hk]; unfold varStep; rw [if_pos hv]; simp; try rfl
  have hpc : ParentCall C.m C.a (fld C k).node (fieldSlot v (fld C k))
      (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) := by
    rw [← varPre_eq]
    have h1 := hv; rw [fld_eq hk] at h1
    have := EncCall.fieldVar (D := D C.m C.a) (m := C.m) (child := FW C) (i := nodeIndex C.m C.a)
      (s := slotRef C.m C.a) (out := .empty) hb hk h1
    rw [← fld_eq hk] at this; exact this
  have hfx' : v + (fld C k).memOffset < 2 ^ 64 := by
    have h1 := hv; rw [fld_eq hk] at h1
    have h3 := ((fields_reads href hb hk).2 h1).1
    rw [fld_eq hk]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 16)) h3
  obtain ⟨hdv, hsv⟩ := entry_parts href
  obtain ⟨cnode, hcn, -⟩ := field_node hdv.2.2.2.2.2.2.2.2.1 hsv.1 hb hk
  have hnode : (fld C k).node < (D C.m C.a).nodesCount := by
    rw [fld_eq hk]; exact Ssz.Proofs.Reference.MerkleReaders.node_lt hcn
  have hj : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + k < (D C.m C.a).fieldsCount := by omega
  have hfa : fa0 C + 32 * k + 32 ≤ 2 ^ 64 ∧ (fa0 C + 32 * k) % 8 = 0 := by
    obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout href
    have := fieldAddr_k C k
    unfold Descriptor.fieldAddr fieldStride D at *; simp only [descriptorAt] at *; constructor <;> omega
  have hmo : u64At C.m (fa0 C + 32 * k + 8) = (fld C k).memOffset := by rw [fld_rec hk, ← fieldAddr_k]; rfl
  have hnd : u64At C.m (fa0 C + 32 * k + 0) = (fld C k).node := by rw [fld_rec hk, ← fieldAddr_k]; rfl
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
  have S := (((G.ldp at_22c (by omega) (by decide) (by decide) (C := C) (R := viewP2t C v (fsOf C).length k)
      (M := fun e m' => Inv C e m' (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) H)
      (vb := ofN (fa0 C + 32 * k)) (x := fa0 C + 32 * k + 8)
      (fun _ _ _ => rfl) (by addrEq) (by omega) (by omega) hpub8 Inv.any).trans
    (G.add at_230 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (fa0 C + 32 * k + 8)))
      (vy := fun _ _ => ofN v) (val := fun _ _ => ofN (v + (fld C k).memOffset)) (fun _ _ _ => by simp [upd])
      (fun _ _ _ => by simp (config := {decide := true}) [viewP2t, upd, Function.update_apply]; try rfl)
      (fun _ _ _ => by rw [hmo, Nat.add_comm, BitVec.ofNat_add]))).trans
    (G.ldp at_232 (by omega) (by decide) (by decide) (vb := ofN (fa0 C + 32 * k)) (x := fa0 C + 32 * k + 0)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP2t, upd, Function.update_apply]; try rfl)
      (by rw [add0]; rfl) (by omega) (by omega) hpub0 Inv.any)).trans
    (G.ldp at_236 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 0) (N' := 0x124a)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP2t, upd, Function.update_apply]; try rfl)
      (by rw [add0]; rfl) (by omega) (by omega) (ctx_pub href (k := 0) (by omega)) Inv.any)
  have S2 := ((S.trans (G.li at_23a (by omega) (by decide) (by decide))).trans
      (G.mul at_23e (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (fa0 C + 32 * k + 0)))
        (vy := fun _ _ => 0x48) (val := fun _ _ => ofN ((fld C k).node * 72))
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
        (fun _ _ _ => by simp [upd]) (fun _ _ _ => by rw [toNat_of (ssz_child_level.u64_lt _ _), hnd]; rfl))).trans
      (G.add at_242 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN ((fld C k).node * 72))
        (vy := fun _ _ => ofN (u64At C.m (C.a.ctx + 0))) (val := fun _ _ => ofN ((D C.m C.a).nodeAddr (fld C k).node))
        (N' := 0x1254) (fun _ _ _ => by simp [upd])
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]) (fun _ _ _ => hNA))
  have S2' := RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (R0 := viewP2c C v (fsOf C).length k)
    (fun e m' _ => by unfold viewP2c coreL; wk) (fun _ _ _ _ h => h)
  have S3 := S2'.trans (serG IH hBl hBb call232 (t := fieldSlot v (fld C k)) hpc (R := viewP2c C v (fsOf C).length k)
    (H := H)
    ⟨show v + (fld C k).memOffset < 2 ^ 64 by omega, show v < 2 ^ 64 by omega, show 0 < 2 ^ 64 by decide⟩
    (fun _ _ _ => by simp (config := {decide := true}) [viewP2c, coreL, regsOf, List.lookup]; try rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [viewP2c, coreL, regsOf, List.lookup]; try rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [viewP2c, coreL, regsOf, List.lookup]; try rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [viewP2c, coreL, regsOf, List.lookup]; try rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [viewP2c, coreL, regsOf, List.lookup]; try rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [viewP2c, coreL, regsOf, List.lookup]; try rfl) (by decide))
  have T1 : Tail C (afterV C (keepV (viewP2c C v (fsOf C).length k)) (fld C k).node (fieldSlot v (fld C k))) :=
    (Tail.keepV (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩ : Tail C (viewP2c C v (fsOf C).length k))).upd
      (by decide) (by decide) (by decide) (by decide) (by decide) _
  have S4 := brNe280 (C := C) at_258 (by omega) (by decide) (by decide) T1
    (M := afterM C (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) H (fld C k).node (fieldSlot v (fld C k)))
    afterM_any (v := statusOf C (fld C k).node (fieldSlot v (fld C k))) (fun _ _ _ => by simp [afterV, upd])
    (by unfold statusOf; split <;> decide) (ok := okOf C (fld C k).node (fieldSlot v (fld C k)) = true)
    (fun h => by unfold statusOf; rw [if_pos h]; rfl) (fun h => by unfold statusOf; rw [if_neg h]) (N' := 0x1010 + 0x25a) (by omega)
  have Dg := (G.addi at_25a (by omega) (by decide) (by decide) (C := C)
      (R := afterV C (keepV (viewP2c C v (fsOf C).length k)) (fld C k).node (fieldSlot v (fld C k)))
      (M := fun e m' => Inv C e m' (P2 C v (k + 1)) H) (v := fun _ _ => ofN k)
      (val := fun _ _ => ofN (k + 1))
      (fun _ _ _ => by simp (config := {decide := true}) [afterV, keepV_of, viewP2c, upd, Function.update_apply, coreL, regsOf, List.lookup]; try rfl)
      (fun _ _ _ => by addrEq)).trans
    (G.jump at_25c (by omega) (by decide) (T := 0x11ea) (by decide))
  refine (RunO.snoc (RunO.cons S3 S4) (fun hok => RunG.mono Dg (R := afterV C (keepV (viewP2c C v (fsOf C).length k)) (fld C k).node (fieldSlot v (fld C k))) (M := afterM C (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) H (fld C k).node (fieldSlot v (fld C k))) (fun _ _ _ _ _ h => h)
    (fun e m' g mem I => by rw [hP]; exact I.1 hok)
    (fun e m' _ => by unfold viewP1 coreL; wk) (fun _ _ _ _ h => h))).le ?_
  omega

end

end Ssz.RISCV64.ssz_encode_value
