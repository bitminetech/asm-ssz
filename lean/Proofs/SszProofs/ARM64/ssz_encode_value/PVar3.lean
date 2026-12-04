import SszProofs.ARM64.ssz_encode_value.PVar2

/-!
`var_step`: one element of label 71.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 descriptorAt formNested)
open Ssz.Reference (nodeRec patchOffset holeBytes walkFrom u32Bytes)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestStep nestSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem shl2 (k : Nat) (hk : k < 2 ^ 64) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt hk, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1; omega

theorem rd_cur {a : Args} {u : State} {v : Nat} (h : HoldsU64 (fun p => u.mem.read8 p) a.cursor v) :
    u.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 v := by
  obtain ⟨h1, h2⟩ := h
  rw [u64At_read64 _ u.mem (fun _ => rfl)] at h2
  rw [k0, ← h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem wb_var {E c v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) : wb m a = nB m a E c v c := by
  show Ssz.Reference.encStep _ _ _ _ _ _ = _
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.step_elems hb,
    Ssz.Proofs.Reference.CallSite.EncodeChild.elems_nest _ hs]
  rfl

theorem table_le (he : EntryK m a) {E c v : Nat} (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) : 4 * c ≤ encodedLength m a := by
  rw [len_eq he, wb_var hb hs]; exact nB_size

/-- A byte inside `[out + x, out + x + n)` of the encoding is writable. -/
theorem within_out (he : EntryK m a) (hw : writes m a = true) {x n : Nat} (hx : x + n ≤ encodedLength m a)
    {p : Address} (h : Within (BitVec.ofNat 64 (out m a + x)) n p) : writable m a p := by
  have ho := out_fits he
  rw [within_nat_iff (by omega)] at h
  exact Or.inr ⟨hw, by unfold Ssz.Layout.Within at h ⊢; omega⟩

end

end Ssz.ARM64.ssz_encode_value
