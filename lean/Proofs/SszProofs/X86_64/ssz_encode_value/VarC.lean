import SszProofs.X86_64.ssz_encode_value.VarB

/-! Helpers for the loop of variable size elements and the container passes: output facts
with holes across frame stores and dword stores, and the walk step of nested elements. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

/-- Fewer holes give a weaker fact. -/
theorem outH_mono {m : Bytes} {a : Args} {M : Mem} {o : ByteArray} {H H' : Nat → Prop} (ho : OutH m a M o H)
    (hs : ∀ i, H i → H' i) : OutH m a M o H' :=
  ⟨ho.1, fun hw i hn => ho.2 hw i (fun c => hn (hs _ c))⟩

/-- Without writes only the cursor counts. -/
theorem outH_nowrite {m : Bytes} {a : Args} {M : Mem} {o o' : ByteArray} {H H' : Nat → Prop}
    (hw : writes m a = false) (ho : OutH m a M o H) (hs : o'.size = o.size) : OutH m a M o' H' :=
  ⟨by rw [hs]; exact ho.1, fun hw' => absurd hw' (by rw [hw]; decide)⟩

theorem nest_succ (m : Bytes) (child : EncChild) (ee c A k : Nat) (out : ByteArray) :
    nestBefore m child ee c A (k + 1) out = child ee (nestSlot m A k) (nestPre m child ee c A k out) := by
  unfold nestBefore nestPre
  rw [List.range_succ, List.foldl_append]
  rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A store to the frame keeps the bytes so far. -/
theorem outH_frameX {M : Mem} {o : ByteArray} {H : Nat → Prop} (ho : OutH m a M o H)
    (hlen : o.size ≤ encodedLength m a) (X : Nat) (h1 : R e - 136 ≤ X) (h2 : X + 8 ≤ R e + 8) (v : Val) :
    OutH m a (M.writeSize .q (nv X) v) o H := by
  have r := h.rR
  have cf := h.cursor_frame
  have cuf := h.cursorFits
  refine ⟨by rw [ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _]; exact ho.1,
    fun hw i hn => ?_⟩
  have room := h.outRoom
  have hi := i.isLt
  have fr := h.writable_not_frame (h.out_writable hw i.val (by omega))
  rw [nv_toNat (by omega)] at fr
  show byteAt _ _ = _
  unfold byteAt
  rw [store_nat_outside _ _ (by omega) _ _ (by rw [nv_toNat (by omega)]; omega)]
  exact ho.2 hw i hn

theorem memOK_dword {M : Mem} (ok : MemOK e m a M) (P : Nat) (hP : P + 4 ≤ 2 ^ 64)
    (w : ∀ k < 4, writable m a (nv (P + k))) (v : Val) : MemOK e m a (M.writeSize .d (nv P) v) := by
  have r := h.rR
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_⟩
  · have hp : p = nv p.toNat := by simp
    by_cases hin : P ≤ p.toNat ∧ p.toNat < P + 4
    · exfalso; apply nw
      have := w (p.toNat - P) (by omega)
      rwa [show P + (p.toNat - P) = p.toNat by omega, ← hp] at this
    · rw [hp, dword_out _ _ _ hP p.isLt (by omega), ← hp]; exact ok.keep p ns nw
  · have hp : p = nv p.toNat := by simp
    by_cases hin : P ≤ p.toNat ∧ p.toNat < P + 4
    · exfalso
      have := h.writable_not_frame (w (p.toNat - P) (by omega))
      rw [nv_toNat (by omega)] at this; omega
    · rw [hp, dword_out _ _ _ hP p.isLt (by omega), ← hp]; exact ok.saved p lo hi

/-- A dword store into the output keeps the frame locals. -/
theorem local_dword (M : Mem) (P : Nat) (hP : P + 4 ≤ 2 ^ 64) (w : ∀ k < 4, writable m a (nv (P + k)))
    (d : Nat) (hd : d + 8 ≤ 144) (v : Val) :
    u64At (M.writeSize .d (nv P) v).read (R e - 136 + d) = u64At M.read (R e - 136 + d) := by
  have r := h.rR
  apply u64_dword _ _ _ hP (by omega)
  by_contra c0
  have k : max P (R e - 136 + d) - P < 4 := by omega
  have := h.writable_not_frame (w _ k)
  rw [nv_toNat (by omega)] at this; omega

end Setup

end Ssz.X86_64.ssz_encode_value
