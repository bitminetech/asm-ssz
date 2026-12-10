import SszProofs.RISCV64.ssz_encode_value.Fields1

/-! Pass 1 of label 40: one field (prefix 0x1190 to 0x11a4, the hole of a variable field,
the call of a fixed field, the join at 0x11e4). -/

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

theorem fixedPre_succ (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (hk : k < fs.length)
    (out : ByteArray) : fixedPre child v fs (k + 1) out = fixedStep child v (fixedPre child v fs k out) fs[k] := by
  unfold fixedPre
  rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]; rfl

/-- The view after the prefix of field `k`. -/
def viewP1a (C : Call) (v n k : Nat) : V :=
  upd (upd (upd (viewP1 C v n k) 5 fun _ _ => ofN (32 * k)) 22 fun _ _ => ofN (fa0 C + 32 * k))
    6 fun _ _ => ofN ((fld C k).flags % 2)

/-- The `SER_CHILD` of pass 1. -/
theorem call1b6 : CallAt 0x11cc 6 20 28 (ofN formPlace) 0xfffffffffffffe34 where
  l0 := at_1bc
  l1 := at_1be
  l2 := at_1c0
  l3 := at_1c2
  l4 := at_1c4
  l5 := at_1c6
  l6 := at_1c8
  l7 := at_1ca
  l8 := at_1cc
  target := by decide
  span := by have := span_ge; omega
  even := by decide
  small := by decide

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include IH hBl hBb href hb

theorem fields_facts : (fsOf C).length = (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length ∧
    (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + (fsOf C).length ≤ (D C.m C.a).fieldsCount ∧
    (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length < 2 ^ 59 := by
  have h1 : (fsOf C).length = (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length := (fields_count_entry href hb).1
  have h2 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + (fsOf C).length ≤ (D C.m C.a).fieldsCount :=
    (fields_count_entry href hb).2
  refine ⟨h1, h2, ?_⟩
  obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout href
  unfold D at *; omega

/-- The prefix of field `k`: its record and its flag. -/
theorem p1pre {k : Nat} (hk : k < (fsOf C).length) {M : Mp}
    (hM : ∀ e m' mem, M e m' mem → ∃ W H, Inv C e m' W H mem) :
    RunG C 0x1190 (viewP1 C v (fsOf C).length k) M 0x11a4 (viewP1a C v (fsOf C).length k) M 5 := by
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  have sp := span_ge
  have hj : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + k < (D C.m C.a).fieldsCount := by omega
  have hpub := field_nc href hj (k := 24) (by omega)
  rw [fieldAddr_k] at hpub
  have hflag : u64At C.m (fa0 C + 32 * k + 24) = (fld C k).flags := by
    rw [fld_rec hk, ← fieldAddr_k]; rfl
  have hfa : fa0 C + 32 * k + 32 ≤ 2 ^ 64 := by
    obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout href
    have := fieldAddr_k C k
    unfold Descriptor.fieldAddr fieldStride D at *; simp only [descriptorAt] at *; omega
  have hfa8 : (fa0 C + 32 * k) % 8 = 0 := by
    obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout href
    have := fieldAddr_k C k
    unfold Descriptor.fieldAddr fieldStride D at *; simp only [descriptorAt] at *; omega
  have S := ((((G.brF at_180 (by omega) (by decide) (C := C) (R := viewP1 C v (fsOf C).length k) (M := M)
      (vx := fun _ _ => ofN k) (vy := fun _ _ => ofN (fsOf C).length) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => geu_false hk (by omega))).trans
    (G.slli at_184 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN k) (val := fun _ _ => ofN (32 * k))
      (fun _ _ _ => rfl) (fun _ _ _ => ofN_shl5 (by omega)))).trans
    (G.add at_188 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (fa0 C)) (vy := fun _ _ => ofN (32 * k))
      (val := fun _ _ => ofN (fa0 C + 32 * k))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (fun _ _ _ => by simp [upd])
      (fun _ _ _ => (BitVec.ofNat_add _ _).symm))).trans
    (G.ldp at_18c (by omega) (by decide) (by decide) (vb := ofN (fa0 C + 32 * k)) (x := fa0 C + 32 * k + 24)
      (fun _ _ _ => by simp [upd]) (by addrEq) (by omega) (by omega) hpub hM)).trans
    (G.andi at_190 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (fa0 C + 32 * k + 24)))
      (val := fun _ _ => ofN ((fld C k).flags % 2)) (N' := 0x11a4) (fun _ _ _ => by simp [upd])
      (fun _ _ _ => by rw [andi1 _ (ssz_child_level.u64_lt _ _), hflag]))
  refine RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
  intro e m' _ x w hx
  simp only [viewP1a, upd, Function.update_apply] at hx ⊢
  split_ifs at hx ⊢ <;> simp_all

end

end Ssz.RISCV64.ssz_encode_value
