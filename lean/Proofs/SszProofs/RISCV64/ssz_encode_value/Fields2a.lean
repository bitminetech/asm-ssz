import SszProofs.RISCV64.ssz_encode_value.Fields1c

/-! Label 40 of `ssz_encode_value`, pass 2 (offsets 0x11ea to 0x126c): each variable field
writes its offset (write mode) at the container's start plus its `ssz_offset`, then is
encoded by a recursive call; fixed fields are skipped. The loop state before field `k` is
the reference's `varBefore … k`. -/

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

/-- The walk state before field `k` of pass 2. -/
abbrev P2 (C : Call) (v k : Nat) : ByteArray := varBefore (FW C) v (fsOf C) k .empty

/-- The holes of pass 2 before field `k`: the offsets of the variable fields from `k` on. -/
def holes2 (C : Call) (k : Nat) : Nat → Prop := fun i =>
  ∃ j, k ≤ j ∧ j < (fsOf C).length ∧ fieldVariable (fld C j) = true ∧ (fld C j).sszOffset ≤ i ∧
    i < (fld C j).sszOffset + 4

/-- The steps of field `k` in pass 2. -/
def step2 (C : Call) (v k : Nat) (w : Bool) : Nat :=
  if fieldVariable (fld C k) = true then
    (if w then 64 else 54) + stepsFor (cbLen C (fld C k).node (fieldSlot v (fld C k)))
      (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) (fld C k).node)
  else 8

theorem varBefore_succ (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (hk : k < fs.length)
    (out : ByteArray) :
    varBefore child v fs (k + 1) out = varStep child v out.size (varBefore child v fs k out) fs[k] := by
  unfold varBefore
  rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]; rfl

/-- The checked step of field `f` in pass 2: a variable field's offset must fit 4 bytes, then its child. -/
def varStepC (C : Call) (v : Nat) (o : ByteArray) (f : TypeField) : Except Nat ByteArray :=
  if fieldVariable f then
    if o.size - ByteArray.empty.size < 2 ^ 32 then
      encWalkC (D C.m C.a) C.m (fuelC (D C.m C.a)) f.node ⟨v + f.memOffset, v, formPlace⟩
        (patchOffset o (ByteArray.empty.size + f.sszOffset) (o.size - ByteArray.empty.size))
    else .error Status.RANGE
  else .ok o

theorem varStepC_f (C : Call) (v : Nat) :
    ∀ o f r, varStepC C v o f = .ok r → r = varStep (FW C) v ByteArray.empty.size o f := by
  intro o f r h
  unfold varStepC at h
  unfold varStep
  split at h
  · rename_i hv
    rw [if_pos hv]
    split at h
    · exact Ssz.Proofs.Reference.EncodeWalk.encWalkC_ok _ _ _ _ _ _ _ h
    · cases h
  · rename_i hv
    rw [if_neg hv]; simp only [Except.ok.injEq] at h; exact h.symm

/-- Acceptance of fields `k` and on of pass 2. -/
def AccP2 (C : Call) (v k : Nat) : Prop :=
  ∃ r, ((fsOf C).drop k).foldlM (varStepC C v) (P2 C v k) = .ok r

theorem accP2_end (C : Call) (v : Nat) : AccP2 C v (fsOf C).length :=
  ⟨P2 C v (fsOf C).length, by simp [List.drop_length, pure, Except.pure]⟩

theorem accP2_succ (C : Call) (v : Nat) {k : Nat} (hk : k < (fsOf C).length) :
    AccP2 C v k ↔ (∃ r, varStepC C v (P2 C v k) (fld C k) = .ok r) ∧ AccP2 C v (k + 1) := by
  unfold AccP2
  rw [List.drop_eq_getElem_cons hk, foldlM_cons_iff (varStepC C v) (varStep (FW C) v ByteArray.empty.size)
    (varStepC_f C v), fld_eq hk]
  have : P2 C v (k + 1) = varStep (FW C) v ByteArray.empty.size (P2 C v k) (fsOf C)[k] := by
    show varBefore _ _ _ (k + 1) _ = _
    rw [varBefore_succ _ _ _ _ hk]
  rw [this]

/-- The `SER_CHILD` of pass 2. -/
theorem call232 : CallAt 0x1254 6 20 28 (ofN formPlace) 0xfffffffffffffdac where
  l0 := at_244
  l1 := at_246
  l2 := at_248
  l3 := at_24a
  l4 := at_24c
  l5 := at_24e
  l6 := at_250
  l7 := at_252
  l8 := at_254
  target := by decide
  span := by have := span_ge; omega
  even := by decide
  small := by decide

/-- The `STORE32` of pass 2. -/
theorem st1fe : St32At 0x1220 where
  l0 := at_210
  l1 := at_214
  l2 := at_218
  l3 := at_21c
  l4 := at_220
  l5 := at_224
  l6 := at_228
  span := by have := span_ge; omega
  even := by decide
  small := by decide

theorem foldl_take_le {α : Type} (g : ByteArray → α → ByteArray) (hg : ∀ o x, o.size ≤ (g o x).size)
    (l : List α) (k : Nat) (x : ByteArray) : ((l.take k).foldl g x).size ≤ (l.foldl g x).size := by
  have h := fold_mono g hg (l.drop k) ((l.take k).foldl g x)
  rwa [← List.foldl_append, List.take_append_drop] at h

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include IH hBl hBb href hb

/-- The walk state of pass 2 grows to the walk's result. -/
theorem P2_le (k : Nat) : (P2 C v k).size ≤ encodedLength C.m C.a := by
  rw [len_fin href, Wfin, (step_fields hb .empty).1, Ssz.Proofs.Reference.EncodeWalk.fields_passes]
  have hc : ∀ j t o, o.size ≤ (FW C j t o).size := fun j t o => walk_size _ _ _ _ _ _
  have hg : ∀ o f, o.size ≤ (varStep (FW C) v ByteArray.empty.size o f).size := fun o f => by
    unfold varStep; split
    · exact Nat.le_trans (patch_size _ _ _) (hc _ _ _)
    · exact Nat.le_refl _
  show (varBefore (FW C) v (fsOf C) k .empty).size ≤
    (encVarPass (FW C) v ByteArray.empty.size (fsOf C) (encFixedPass (FW C) v (fsOf C) .empty)).size
  unfold varBefore encVarPass
  exact foldl_take_le _ hg _ _ _

theorem P2_ge (k : Nat) : (encFixedPass (FW C) v (fsOf C) .empty).size ≤ (P2 C v k).size := by
  have hc : ∀ j t o, o.size ≤ (FW C j t o).size := fun j t o => walk_size _ _ _ _ _ _
  show _ ≤ (varBefore (FW C) v (fsOf C) k .empty).size
  unfold varBefore
  exact fold_mono _ (fun o f => by
    unfold varStep; split
    · exact Nat.le_trans (patch_size _ _ _) (hc _ _ _)
    · exact Nat.le_refl _) _ _

theorem p2pre {k : Nat} (hk : k < (fsOf C).length) {M : Mp}
    (hM : ∀ e m' mem, M e m' mem → ∃ W H, Inv C e m' W H mem) :
    RunG C 0x11ea (viewP1 C v (fsOf C).length k) M 0x11fe (viewP1a C v (fsOf C).length k) M 5 := by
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
  have S := ((((G.brF at_1da (by omega) (by decide) (C := C) (R := viewP1 C v (fsOf C).length k) (M := M)
      (vx := fun _ _ => ofN k) (vy := fun _ _ => ofN (fsOf C).length) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => geu_false hk (by omega))).trans
    (G.slli at_1de (by omega) (by decide) (by decide) (vx := fun _ _ => ofN k) (val := fun _ _ => ofN (32 * k))
      (fun _ _ _ => rfl) (fun _ _ _ => ofN_shl5 (by omega)))).trans
    (G.add at_1e2 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (fa0 C)) (vy := fun _ _ => ofN (32 * k))
      (val := fun _ _ => ofN (fa0 C + 32 * k))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (fun _ _ _ => by simp [upd])
      (fun _ _ _ => (BitVec.ofNat_add _ _).symm))).trans
    (G.ldp at_1e6 (by omega) (by decide) (by decide) (vb := ofN (fa0 C + 32 * k)) (x := fa0 C + 32 * k + 24)
      (fun _ _ _ => by simp [upd]) (by addrEq) (by omega) (by omega) hpub hM)).trans
    (G.andi at_1ea (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (fa0 C + 32 * k + 24)))
      (val := fun _ _ => ofN ((fld C k).flags % 2)) (N' := 0x11fe) (fun _ _ _ => by simp [upd])
      (fun _ _ _ => by rw [andi1 _ (ssz_child_level.u64_lt _ _), hflag]))
  refine RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
  intro e m' _ x w hx
  simp only [viewP1a, upd, Function.update_apply] at hx ⊢
  split_ifs at hx ⊢ <;> simp_all

end

end Ssz.RISCV64.ssz_encode_value
