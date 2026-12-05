import SszProofs.X86_64.ssz_encode_value.BitsRun
import SszProofs.X86_64.ssz_encode_value.Accept

/-! `BodyOK` up to the two paths still open: every call reaches label 90 with the walk's
bytes within the step bound, or stops at label 40 (a container) or label 70 (variable
size elements) after at most 60 steps. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

/-- The two open paths: label 40 for a container at `v`, label 70 for variable size elements. -/
def Rest (e : Env) (m : Bytes) (a : Args) (t : Cpu) : Prop :=
  (∃ v, AtFields e m a t v ∧ encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) ∨
  (∃ ee c A, AtVar e m a t ee c (A % 2 ^ 64) ∧ encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A ∧
    (nodeRec (D m a) ee).sszSize = 0)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem sb_eq : stepB m a = 256 * lv m a * (W0 m a).size + 128 := by
  unfold stepB SBF; rw [h.len_eq]
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 128, ← Nat.mul_assoc 128]

theorem len_le : (W0 m a).size ≤ 256 * lv m a * (W0 m a).size := by
  have := h.one
  have := Nat.mul_le_mul_right (W0 m a).size (show 1 ≤ 256 * lv m a by omega); omega

/-- Label 60 from any entry: fixed-size elements end at label 90, variable size ones at label 70. -/
theorem run60 (ih : IH stepB m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A) {u : Cpu}
    (L : At60 e m a u ee c (A % 2 ^ 64)) :
    ∃ tr t n, Piece e m a u t tr n ∧
      (DoneC e m a t (encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a)) ∧ n ≤ 16 + 256 * lv m a * (W0 m a).size ∨ Rest e m a t ∧ n ≤ 3) := by
  by_cases hes : (nodeRec (D m a) ee).sszSize = 0
  · obtain ⟨tr, t, n, p, cs⟩ := h.at60 (h.elems_lt hbd) L
    rcases cs with ⟨_, n3, V⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
    · exact ⟨tr, t, n, p, Or.inr ⟨Or.inr ⟨ee, c, A, V, hbd, hes⟩, by omega⟩⟩
    · exact absurd hes hs
    · exact absurd hes hs
  · obtain ⟨tr, t, n, p, d, b⟩ := h.run60_fixed ih hbd hes L
    exact ⟨tr, t, n, p, Or.inl ⟨doneC_of_accepts (e := e) (m := m) (a := a) d (h.accepts_elems_fixed hbd hes), b⟩⟩

/-- Label 30 from a `PartRef` at `r`, offsets from `b`. -/
theorem part_run (ih : IH stepB m a) {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b)
    (P : AtPart e m a u r b) :
    ∃ tr t n, Piece e m a u t tr n ∧
      (DoneC e m a t (encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a)) ∧ n ≤ 40 + 256 * lv m a * (W0 m a).size ∨ Rest e m a t ∧ n ≤ 19) := by
  obtain ⟨tr0, u0, p0, P0, fl0⟩ := h.part_head hrb P
  obtain ⟨w0, hbody⟩ := h.w0_part hrb
  have ll := h.len_le
  obtain ⟨tr1, u1, n1, p1, cs⟩ := h.part_kinds hrb P0 fl0
  rcases cs with ⟨k9, n3, F⟩ | ⟨k4, nn, d⟩ | ⟨k6, n5, P6⟩ | ⟨k9, k4, k6, n9, L⟩
  · refine ⟨_, _, _, p0.append p1, Or.inr ⟨Or.inl ⟨_, F, ?_⟩, by omega⟩⟩
    rw [hbody]; unfold partBody; rw [if_pos k9]
  · refine ⟨_, _, _, p0.append p1, Or.inl ⟨doneC_of_accepts (e := e) (m := m) (a := a) d (h.accepts_byteList hrb k4), ?_⟩⟩
    have hw : W0 m a = ByteArray.empty ++ bytesAt m (b + partOffset m r) (partCount m r) := by
      rw [w0]; unfold encPart; simp only [k4, show kindByteList ≠ kindContainer by decide, if_false, if_true]
    have sz : (W0 m a).size = partCount m r := by
      rw [hw, ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add]
    rw [nn]
    split <;> omega
  · obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := h.bits_run hrb k6 P6
    exact ⟨_, _, _, (p0.append p1).append p2, Or.inl ⟨doneC_of_accepts (e := e) (m := m) (a := a) d2 (h.accepts_bitList hrb k6), by omega⟩⟩
  · have hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) =
        .elems (nd m a).element (partCount m r) (b + partOffset m r) := by
      rw [hbody]; unfold partBody; rw [if_neg k9, if_neg k4, if_neg k6]
    obtain ⟨tr2, t2, n2, p2, cs⟩ := h.run60 ih hbd L
    rcases cs with ⟨d2, b2⟩ | ⟨R2, b2⟩
    · exact ⟨_, _, _, (p0.append p1).append p2, Or.inl ⟨d2, by omega⟩⟩
    · exact ⟨_, _, _, (p0.append p1).append p2, Or.inr ⟨R2, by omega⟩⟩

/-- Every call: label 90 with the walk's bytes within the step bound, or one of the open paths. -/
theorem body_partial (ih : IH stepB m a) :
    ∃ tr t n, Piece e m a e.cpu t tr n ∧
      (DoneC e m a t (encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a)) ∧ n + 10 ≤ stepB m a ∨ Rest e m a t ∧ n ≤ 60) := by
  have sb := h.sb_eq
  have ll := h.len_le
  obtain ⟨tr0, u0, n0, p0, cs⟩ := h.dispatch
  have hf0 : ∀ (hf : (sl m a).form ≠ 0), (slotRef m a).form ≠ formPlace := fun hf => hf
  rcases cs with ⟨hf, hk, n19, F⟩ | ⟨hf, hk, n22, P⟩ | ⟨hf, hs, n20, P⟩ | ⟨hf, hs, hk, n22, F⟩ |
    ⟨hf, hs, hv, n24, V⟩ | ⟨hf, hs, hk, hv, n24, Lf⟩
  · refine ⟨_, _, _, p0, Or.inr ⟨Or.inl ⟨_, F, ?_⟩, by omega⟩⟩
    unfold encBody; rw [if_pos (hf0 hf), if_pos hk]
  · obtain ⟨tr1, t1, n1, p1, cs1⟩ := h.part_run ih (Or.inl ⟨hf0 hf, hk, rfl, rfl⟩) P
    rcases cs1 with ⟨d1, b1⟩ | ⟨R1, b1⟩
    · exact ⟨_, _, _, p0.append p1, Or.inl ⟨d1, by omega⟩⟩
    · exact ⟨_, _, _, p0.append p1, Or.inr ⟨R1, by omega⟩⟩
  · obtain ⟨tr1, t1, n1, p1, cs1⟩ := h.part_run ih (Or.inr ⟨hf, hs, rfl, rfl⟩) P
    rcases cs1 with ⟨d1, b1⟩ | ⟨R1, b1⟩
    · exact ⟨_, _, _, p0.append p1, Or.inl ⟨d1, by omega⟩⟩
    · exact ⟨_, _, _, p0.append p1, Or.inr ⟨R1, by omega⟩⟩
  · refine ⟨_, _, _, p0, Or.inr ⟨Or.inl ⟨_, F, ?_⟩, by omega⟩⟩
    have hf' : ¬(slotRef m a).form ≠ formPlace := fun c => c hf
    unfold encBody; rw [if_neg hf', if_neg hs, if_pos hk]
  · obtain ⟨tr1, t1, p1, L, hbd⟩ := h.vec_run hf hs (by rw [hv]; decide) hv V
    have pl : (sl m a).p < 2 ^ 64 := u64_lt _ _
    have L' : At60 e m a t1 (nd m a).element (nd m a).length ((sl m a).p % 2 ^ 64) := by
      rw [Nat.mod_eq_of_lt pl]; exact L
    obtain ⟨tr2, t2, n2, p2, cs2⟩ := h.run60 ih hbd L'
    rcases cs2 with ⟨d2, b2⟩ | ⟨R2, b2⟩
    · exact ⟨_, _, _, (p0.append p1).append p2, Or.inl ⟨d2, by omega⟩⟩
    · exact ⟨_, _, _, (p0.append p1).append p2, Or.inr ⟨R2, by omega⟩⟩
  · obtain ⟨tr1, t1, p1, d1⟩ := h.leaf_run hf hs hk hv Lf
    have hw : W0 m a = ByteArray.empty ++ bytesAt m (sl m a).p (nd m a).sszSize :=
      Ssz.Proofs.Reference.EncodeWalk.step_place_bytes _ m _ _ _ _ hf hs hk hv
    have sz : (W0 m a).size = (nd m a).sszSize := by
      rw [hw, ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add]
    refine ⟨_, _, _, p0.append p1, Or.inl ⟨doneC_of_accepts (e := e) (m := m) (a := a) d1 (h.accepts_leaf hf hs hk hv), ?_⟩⟩
    rw [n24]
    split <;> omega

end Setup

end Ssz.X86_64.ssz_encode_value
