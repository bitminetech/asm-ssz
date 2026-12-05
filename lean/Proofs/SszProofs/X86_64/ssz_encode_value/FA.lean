import SszProofs.X86_64.ssz_encode_value.VarI

/-! Label 40 helpers: the field records, the walk states of the two passes, their holes and
their sizes. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

/-- The field records of the container. -/
abbrev FS (m : Bytes) (a : Args) : List TypeField := fieldRecs (D m a) (nd m a)

/-- Pass 1 holes: the offset entries of the variable fields before `k`. -/
def holes1 (fs : List TypeField) (k : Nat) (i : Nat) : Prop :=
  ∃ j, j < k ∧ ∃ hj : j < fs.length, fieldVariable fs[j] = true ∧ fs[j].sszOffset ≤ i ∧ i < fs[j].sszOffset + 4

/-- Pass 2 holes: the offset entries of the variable fields from `k` on. -/
def holes2 (fs : List TypeField) (k : Nat) (i : Nat) : Prop :=
  ∃ j, k ≤ j ∧ ∃ hj : j < fs.length, fieldVariable fs[j] = true ∧ fs[j].sszOffset ≤ i ∧ i < fs[j].sszOffset + 4

theorem holes1_mono (fs : List TypeField) (k i : Nat) (hi : holes1 fs k i) : holes1 fs (k + 1) i := by
  obtain ⟨j, hj, hl, rest⟩ := hi
  exact ⟨j, by omega, hl, rest⟩

theorem holes1_add (fs : List TypeField) (k : Nat) (hk : k < fs.length) (hv : fieldVariable fs[k] = true) (i : Nat)
    (hi : holes1 fs k i ∨ (fs[k].sszOffset ≤ i ∧ i < fs[k].sszOffset + 4)) : holes1 fs (k + 1) i := by
  rcases hi with hi | ⟨h1, h2⟩
  · exact holes1_mono fs k i hi
  · exact ⟨k, by omega, hk, hv, h1, h2⟩

theorem holes12 (fs : List TypeField) (i : Nat) (hi : holes1 fs fs.length i) : holes2 fs 0 i := by
  obtain ⟨j, _, hl, rest⟩ := hi
  exact ⟨j, Nat.zero_le _, hl, rest⟩

theorem holes2_fixed (fs : List TypeField) (k : Nat) (hk : k < fs.length) (hv : fieldVariable fs[k] = false) (i : Nat)
    (hi : holes2 fs k i) : holes2 fs (k + 1) i := by
  obtain ⟨j, hj, hl, hvj, rest⟩ := hi
  have : j ≠ k := by rintro rfl; rw [hv] at hvj; exact absurd hvj (by decide)
  exact ⟨j, by omega, hl, hvj, rest⟩

theorem holes2_var (fs : List TypeField) (k : Nat) (hk : k < fs.length) (i : Nat)
    (hi : holes2 fs k i ∧ ¬(fs[k].sszOffset ≤ i ∧ i < fs[k].sszOffset + 4)) : holes2 fs (k + 1) i := by
  obtain ⟨⟨j, hj, hl, hvj, h1, h2⟩, hn⟩ := hi
  have : j ≠ k := by rintro rfl; exact hn ⟨h1, h2⟩
  exact ⟨j, by omega, hl, hvj, h1, h2⟩

theorem holes2_end (fs : List TypeField) (i : Nat) (hi : holes2 fs fs.length i) : False := by
  obtain ⟨j, hj, hl, _⟩ := hi
  omega

/-- The size of a prefix fold is at most the size of the whole fold. -/
theorem take_fold_le {α : Type} (g : ByteArray → α → ByteArray) (hg : ∀ o x, o.size ≤ (g o x).size)
    (l : List α) (k : Nat) (o : ByteArray) : ((l.take k).foldl g o).size ≤ (l.foldl g o).size := by
  conv => rhs; rw [← List.take_append_drop k l, List.foldl_append]
  exact Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono g hg _ _

theorem fixedStep_mono (D : Descriptor) (m : Bytes) (f : Nat) (v : Nat) (o : ByteArray) (x : TypeField) :
    o.size ≤ (fixedStep (encWalk D m f) v o x).size := by
  unfold fixedStep
  split
  · simp [Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]
  · exact Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _

theorem varStep_mono (D : Descriptor) (m : Bytes) (f : Nat) (v s : Nat) (o : ByteArray) (x : TypeField) :
    o.size ≤ (varStep (encWalk D m f) v s o x).size := by
  unfold varStep
  split
  · exact Nat.le_trans (Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _)
      (Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _)
  · exact Nat.le_refl _

theorem fixed_succ (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (hk : k < fs.length)
    (out : ByteArray) : fixedPre child v fs (k + 1) out = fixedStep child v (fixedPre child v fs k out) fs[k] := by
  unfold fixedPre
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem hk]
  rfl

theorem var_succ (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (hk : k < fs.length)
    (out : ByteArray) :
    varBefore child v fs (k + 1) out = varStep child v out.size (varBefore child v fs k out) fs[k] := by
  unfold varBefore
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem hk]
  rfl

theorem var_pre_eq (child : EncChild) (v : Nat) (fs : List TypeField) (k : Nat) (hk : k < fs.length) :
    varPre child v fs k .empty = patchOffset (varBefore child v fs k .empty) fs[k].sszOffset
      (varBefore child v fs k .empty).size := by
  unfold varPre
  rw [List.getElem?_eq_getElem hk]
  simp only [ByteArray.size_empty, Nat.zero_add, Nat.sub_zero, Option.getD_some]

theorem fixed_all (child : EncChild) (v : Nat) (fs : List TypeField) (out : ByteArray) :
    fixedPre child v fs fs.length out = encFixedPass child v fs out := by
  unfold fixedPre; rw [List.take_length]; rfl

theorem var_zero (child : EncChild) (v : Nat) (fs : List TypeField) (out : ByteArray) :
    varBefore child v fs 0 out = encFixedPass child v fs out := by
  unfold varBefore; rfl

theorem var_all (child : EncChild) (v : Nat) (fs : List TypeField) (out : ByteArray) :
    varBefore child v fs fs.length out = encVarPass child v out.size fs (encFixedPass child v fs out) := by
  unfold varBefore; rw [List.take_length]; rfl

/-- The low bit of a u64 as the `test $1` flag. -/
theorem and1_zero (x : Nat) (hx : x < 2 ^ 64) : decide ((nv x &&& 1#64) = 0#64) = !decide (x % 2 = 1) := by
  have e : ((nv x &&& 1#64) = 0#64) ↔ x % 2 = 0 := by
    constructor
    · intro c
      have := congrArg BitVec.toNat c
      rw [BitVec.toNat_and, nv_toNat hx] at this
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
      rw [Nat.and_one_is_mod] at this
      simpa using this
    · intro c
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, nv_toNat hx]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      rw [Nat.and_one_is_mod, c]
  by_cases c : x % 2 = 0
  · rw [decide_eq_true (e.mpr c)]; simp; omega
  · rw [decide_eq_false (fun h => c (e.mp h))]; simp; omega

theorem shl5 (x : Nat) : (nv x <<< 5 : Val) = nv (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem fs_len : (FS m a).length = (nd m a).length := by
  unfold FS fieldRecs; simp

theorem fs_get (k : Nat) (hk : k < (FS m a).length) :
    (FS m a)[k] = fieldAt m ((D m a).fieldAddr ((nd m a).element + k)) := by
  simp only [FS, fieldRecs, List.getElem_map, List.getElem_range, fieldRec]
  rw [show (D m a).mem = m from rfl]

theorem fields_le {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    (nd m a).element + (FS m a).length ≤ (D m a).fieldsCount :=
  (Ssz.Proofs.Reference.CallSite.EncodeChild.fields_count_entry h.entry hbd).2

theorem ctx_fields : u64At m (a.ctx + 8) = a.desc + (D m a).fieldsOffset := h.entry.1.2.2.2.2.1

theorem fieldJ_bytes {j : Nat} (hj : j < (D m a).fieldsCount) (k : Nat) (hk : k < 32) :
    a.desc ≤ (D m a).fieldAddr j + k ∧ (D m a).fieldAddr j + k < a.desc + (D m a).size := by
  obtain ⟨_, l1, l2, l3⟩ := h.layout
  unfold Descriptor.fieldAddr fieldStride
  have hb : (D m a).base = a.desc := rfl
  rw [hb]
  have : 32 * j + 32 ≤ 32 * (D m a).fieldsCount := by
    have := Nat.mul_le_mul_left 32 (show j + 1 ≤ (D m a).fieldsCount by omega); omega
  omega

theorem fieldJ_load {M : Mem} (ok : MemOK e m a M) {j : Nat} (hj : j < (D m a).fieldsCount) (k : Nat)
    (hk : k + 8 ≤ 32) : M.readSize .q (nv ((D m a).fieldAddr j + k)) = nv (u64At m ((D m a).fieldAddr j + k)) := by
  refine h.load_frozen ok _ (fun i hi => ?_)
  have := h.fieldJ_bytes hj (k + i) (by omega)
  rw [Nat.add_assoc]; exact h.desc_frozen _ this.1 this.2

theorem fieldJ_safe {j : Nat} (hj : j < (D m a).fieldsCount) (k : Nat) (hk : k + 8 ≤ 32) :
    SafeAcc e m a [⟨false, nv ((D m a).fieldAddr j + k), 8⟩] := by
  have l := h.layout.1
  have := h.fieldJ_bytes hj (k + 7) (by omega)
  refine h.safe_read _ _ (by omega) (fun i hi => ?_)
  have := h.fieldJ_bytes hj (k + i) (by omega)
  rw [Nat.add_assoc]; exact h.desc_readable _ this.1 this.2

theorem w0_fields {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    W0 m a = varBefore (cw m a) v (FS m a) (FS m a).length .empty := by
  rw [var_all]
  exact (Ssz.Proofs.Reference.CallSite.EncodeChild.step_fields hbd _).1

theorem fixed_le_w0 {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) (k : Nat) :
    (fixedPre (cw m a) v (FS m a) k .empty).size ≤ encodedLength m a := by
  rw [h.len_eq, h.w0_fields hbd]
  refine Nat.le_trans (take_fold_le _ (fixedStep_mono _ _ _ v) _ k _) ?_
  rw [var_all]
  exact Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono _ (varStep_mono _ _ _ v 0) _ _

theorem var_le_w0 {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) (k : Nat) :
    (varBefore (cw m a) v (FS m a) k .empty).size ≤ encodedLength m a := by
  rw [h.len_eq, h.w0_fields hbd]
  unfold varBefore
  rw [List.take_length]
  exact take_fold_le _ (varStep_mono _ _ _ v 0) _ k _

theorem pass_le_var {v : Nat} (k : Nat) :
    (encFixedPass (cw m a) v (FS m a) .empty).size ≤ (varBefore (cw m a) v (FS m a) k .empty).size := by
  unfold varBefore
  exact Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono _ (varStep_mono _ _ _ v 0) _ _

end Setup

end Ssz.X86_64.ssz_encode_value
