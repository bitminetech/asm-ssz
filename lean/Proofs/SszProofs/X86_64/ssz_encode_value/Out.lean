import SszProofs.X86_64.ssz_encode_value.Copy2
import SszProofs.Reference.MerkleBase

/-! The output of a call: `cursor.out` is the first `out` plus the bytes so far, and in
write mode those bytes are in memory (`Out`). Stores to `cursor.out` and the copy of
`COPY_OUT`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0
open Crypto.ARM64.Imported (DataAccess)

/-- The bytes `o` so far: `cursor.out` past them, and in write mode in memory. -/
def Out (m : Bytes) (a : Args) (M : Mem) (o : ByteArray) : Prop :=
  u64At M.read a.cursor = out m a + o.size ∧ (writes m a = true → HoldsBytes M.read (out m a) o)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem cursorFits : a.cursor + 16 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.2.1
theorem outRoom : out m a + encodedLength m a < 2 ^ 64 := h.entry.2.2.2.2.2.2.2.2.2.2.2.1

theorem cursor_writable (k : Nat) (hk : k < 8) : writable m a (nv (a.cursor + k)) := by
  have := h.cursorFits
  refine Or.inl ?_
  show a.cursor ≤ (nv _).toNat ∧ (nv _).toNat < a.cursor + 8
  rw [nv_toNat (by omega)]; omega

theorem out_writable (hw : writes m a = true) (k : Nat) (hk : k < encodedLength m a) :
    writable m a (nv (out m a + k)) := by
  have := h.outRoom
  refine Or.inr ⟨hw, ?_⟩
  show out m a ≤ (nv _).toNat ∧ (nv _).toNat < out m a + encodedLength m a
  rw [nv_toNat (by omega)]; omega

theorem cursor_out_frame (k : Nat) (hk : k < 8) : a.cursor + k < R e - 136 ∨ R e + 8 ≤ a.cursor + k := by
  have := h.cursorFits
  have c := h.writable_not_frame (h.cursor_writable k hk)
  rwa [nv_toNat (by omega)] at c

theorem cursor_frame : a.cursor + 8 ≤ R e - 136 ∨ R e + 8 ≤ a.cursor := by
  have c0 := h.cursor_out_frame 0 (by omega)
  have c7 := h.cursor_out_frame 7 (by omega)
  have r := h.rR
  omega

theorem memOK_cursor {M : Mem} (ok : MemOK e m a M) (v : Val) : MemOK e m a (M.writeSize .q (nv a.cursor) v) := by
  have := h.cursorFits
  have cf := h.cursor_frame
  have r := h.rR
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_⟩
  · rw [store_nat_outside _ _ (by omega) _ _ ?_]
    · exact ok.keep p ns nw
    · by_contra c
      apply nw
      refine Or.inl ⟨by omega, by omega⟩
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega)]; exact ok.saved p lo hi

theorem local_cursor (M : Mem) (d : Nat) (hd : d + 8 ≤ 144) (v : Val) :
    u64At (M.writeSize .q (nv a.cursor) v).read (R e - 136 + d) = u64At M.read (R e - 136 + d) := by
  have := h.cursorFits
  have cf := h.cursor_frame
  have r := h.rR
  exact ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _

theorem cursor_read (M : Mem) : M.readSize .q (nv a.cursor) = nv (u64At M.read a.cursor) :=
  u64_read M.read M (fun _ => rfl) _

theorem cursor_safe_r : SafeAcc e m a [⟨false, nv a.cursor, 8⟩] := by
  have := h.cursorFits
  exact h.safe_rw _ _ (by omega) (fun j hj => h.cursor_writable j hj)

theorem cursor_safe_w : SafeAcc e m a [⟨true, nv a.cursor, 8⟩] := by
  have := h.cursorFits
  exact h.safe_write _ _ (by omega) (fun j hj => h.cursor_writable j hj)

/-- The output is apart from the cursor in write mode. -/
theorem out_cursor (hw : writes m a = true) : Apart (out m a) (encodedLength m a) a.cursor 16 :=
  (h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1 hw).2.2.1

/-- A store to `cursor.out` keeps the bytes so far. -/
theorem out_store {M : Mem} (o : ByteArray) (ho : o.size ≤ encodedLength m a)
    (hw : writes m a = true → HoldsBytes M.read (out m a) o) (v : Val) :
    writes m a = true → HoldsBytes (M.writeSize .q (nv a.cursor) v).read (out m a) o := by
  intro wt i
  have ap := h.out_cursor wt
  have := h.outRoom
  have := h.cursorFits
  unfold Apart at ap
  show byteAt _ _ = _
  unfold byteAt
  rw [store_nat_outside _ _ (by omega) _ _ (by rw [nv_toNat (by omega)]; have := i.isLt; omega)]
  exact hw wt i

theorem u64_cursor_store (M : Mem) (v : Val) : u64At (M.writeSize .q (nv a.cursor) v).read a.cursor = v.toNat := by
  have := h.cursorFits
  exact ssz_child_level.u64_store_same _ _ (by omega) _

end Setup

end Ssz.X86_64.ssz_encode_value
