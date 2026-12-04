import SszProofs.RISCV64.ssz_encode_value.Fields2c

/-! Pass 2 of label 40: a variable field from the loop head, write and measure mode. -/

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

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include IH hBl hBb href hb

/-- A variable field of pass 2. -/
theorem iterP2var {n : Nat} (hn : (fsOf C).length = n) {k : Nat} (hk : k < (fsOf C).length) (hv : fieldVariable (fld C k) = true) :
    RunG C 0x1d0 (viewP1 C v n k) (fun e m' => Inv C e m' (P2 C v k) (holes2 C k))
      0x1d0 (viewP1 C v n (k + 1)) (fun e m' => Inv C e m' (P2 C v (k + 1)) (holes2 C (k + 1)))
      (step2 C v k (writes C.m C.a)) := by
  subst hn
  have sp := span_ge
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  have pre := p2pre IH hBl hBb href hb hk (M := fun e m' => Inv C e m' (P2 C v k) (holes2 C k)) Inv.any
  have tail := p2tail IH hBl hBb href hb hk hv (H := holes2 C (k + 1))
  have hf1 : (fld C k).flags % 2 = 1 := by
    have := hv; unfold fieldVariable at this; exact of_decide_eq_true this
  have hhole : (fld C k).sszOffset + 4 ≤ (P2 C v k).size := by
    have h1 := hv; rw [fld_eq hk] at h1
    have h2 := pass1_hole_entry href hb hk h1
    have h3 := P2_ge IH hBl hBb href hb (v := v) k
    rw [fld_eq hk]; exact Nat.le_trans h2 h3
  have hle := P2_le IH hBl hBb href hb (v := v) k
  have hwv := wr_val href
  have hsub : ∀ i, holes2 C k i → ¬((fld C k).sszOffset ≤ i ∧ i < (fld C k).sszOffset + 4) → holes2 C (k + 1) i := by
    intro i h hn
    obtain ⟨j, hj, hjn, h1, h2, h3⟩ := h
    refine ⟨j, ?_, hjn, h1, h2, h3⟩
    rcases Nat.lt_or_ge k j with h | h
    · omega
    · have : j = k := by omega
      subst this; exact absurd ⟨h2, h3⟩ hn
  have hholes : ∀ i, (fld C k).sszOffset ≤ i → i < (fld C k).sszOffset + 4 → holes2 C k i :=
    fun i h1 h2 => ⟨k, le_refl _, hk, hv, h1, h2⟩
  have L1 := (pre.trans (G.brF at_1e4 (by omega) (by decide)
      (vx := fun _ _ => ofN ((fld C k).flags % 2)) (vy := fun _ _ => 0) (fun _ _ _ => by simp [viewP1a, upd])
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp only [Branch.taken, beq_eq_false_iff_ne, hf1]; decide))).trans
    (G.ldp at_1e8 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 16) (N' := 0x1ec)
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (by addrEq) (by have := ctx_facts href; omega) (by have := ctx_facts href; omega)
      (ctx_pub href (k := 16) (by omega)) Inv.any)
  cases hw : writes C.m C.a
  · -- measure mode: no offset
    rw [hw] at hwv
    have S := (RunG.mono (L1.trans (G.brT at_1ec (by omega) (by decide) (T := 0x21a)
        (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0) (fun _ _ _ => by simp [upd]; rfl)
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp [hwv, Branch.taken]) (by decide)))
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun e m' _ => by unfold viewP2t coreL; wk)
      (fun e m' g mem I => (((I.measure hw (holes2 C k)).patch hhole hholes).measure hw _))).trans tail
    refine S.le ?_
    unfold step2; rw [if_pos hv]; simp only [Bool.false_eq_true, if_false]; omega
  · -- write mode: the offset, then the call
    rw [hw] at hwv
    have hoff : u64At C.m (fa0 C + 32 * k + 16) = (fld C k).sszOffset := by rw [fld_rec hk, ← fieldAddr_k]; rfl
    have hj : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + k < (D C.m C.a).fieldsCount := by omega
    have hpub16 := field_nc href hj (k := 16) (by omega)
    rw [fieldAddr_k] at hpub16
    have hfa : fa0 C + 32 * k + 32 ≤ 2 ^ 64 ∧ (fa0 C + 32 * k) % 8 = 0 := by
      obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout href
      have := fieldAddr_k C k
      unfold Descriptor.fieldAddr fieldStride D at *; simp only [descriptorAt] at *; constructor <;> omega
    have L2 := ((L1.trans (G.brF at_1ec (by omega) (by decide)
        (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0) (fun _ _ _ => by simp [upd]; rfl)
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp [hwv, Branch.taken]))).trans
      (G.ld at_1f0 (by omega) (by decide) (by decide) (vb := ofN C.a.cursor)
        (val := fun _ _ => ofN (out C.m C.a + (P2 C v k).size))
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canRCur)
        (fun e m' g mem I => by rw [add0]; exact I.cur64 g) (fun e m' g => by rw [add0]; exact g.qCurR))).trans
      (G.sub at_1f4 (by omega) (by decide) (by decide) (N' := 0x1f8)
        (vx := fun _ _ => ofN (out C.m C.a + (P2 C v k).size)) (vy := fun _ _ => ofN (out C.m C.a))
        (val := fun _ _ => ofN (P2 C v k).size)
        (fun _ _ _ => by simp [upd]) (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => ofN_sub_add _ _))
    have L3 := ((L2.trans (G.ldp at_1f8 (by omega) (by decide) (by decide) (vb := ofN (fa0 C + 32 * k))
        (x := fa0 C + 32 * k + 16)
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply])
        (by addrEq) (by omega) (by omega) hpub16 Inv.any)).trans
      (G.add at_1fc (by omega) (by decide) (by decide) (N' := 0x1fe)
        (vx := fun _ _ => ofN (u64At C.m (fa0 C + 32 * k + 16))) (vy := fun _ _ => ofN (out C.m C.a))
        (val := fun _ _ => ofN (out C.m C.a + (fld C k).sszOffset)) (fun _ _ _ => by simp [upd])
        (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
        (fun _ _ _ => by rw [hoff, Nat.add_comm, BitVec.ofNat_add])))
    have L4 := (RunG.mono L3 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
        (M0 := fun e m' => Inv C e m' (patchOffset (P2 C v k) (fld C k).sszOffset (P2 C v k).size) (holes2 C k))
        (fun e m' g mem I => I.patch hhole hholes)).trans
      (store32 st1fe href hw hhole hle (by omega)
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
        (fun _ _ _ => by simp [upd]))
    have S := (RunG.mono L4 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun e m' _ => by unfold viewP2t coreL; wk)
      (fun e m' g mem I => I.holes fun i h => hsub i h.1 h.2)).trans tail
    refine S.le ?_
    unfold step2; rw [if_pos hv]; simp only [if_true]; omega

end

end Ssz.RISCV64.ssz_encode_value
