import SszProofs.X86_64.ssz_encode_value.L60

/-! Label 60 for elements of a fixed size: from the entry tests to label 90, with the
step count paid by the bytes written. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The element node of the walked elements is a node of the descriptor. -/
theorem elems_lt {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A) :
    ee < (D m a).nodesCount := by
  obtain ⟨he, hk⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_kind h.slotValid hbd
  have hn := h.node_some
  have hrec : nodeRec (D m a) (nodeIndex m a) = nd m a := rfl
  rw [hrec] at he hk
  obtain ⟨en, hen⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elem_node h.allValid hn hk
  rw [he]; exact Ssz.Proofs.Reference.MerkleReaders.node_lt hen

/-- The walk of a call whose body is elements. -/
theorem w0_elems {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A) :
    W0 m a = encElems (D m a) m (cw m a) ee c A ByteArray.empty :=
  Ssz.Proofs.Reference.CallSite.EncodeChild.step_elems hbd _

theorem comp_fit {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean) {k : Nat} (hkc : k < c) :
    A + k * (nodeRec (D m a) ee).memSize + (nodeRec (D m a) ee).memSize < 2 ^ 64 :=
  (Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp_reads h.entry hbd hes hk hkc).1

/-- Label 60 with elements of a fixed size, to label 90. -/
theorem run60_fixed (ih : IH stepB m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) {u : Cpu} (L : At60 e m a u ee c (A % 2 ^ 64)) :
    ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (W0 m a) ∧
      n ≤ 16 + 256 * lv m a * (W0 m a).size := by
  have hee := h.elems_lt hbd
  obtain ⟨tr0, u0, n0, p0, cs⟩ := h.at60 hee L
  rcases cs with ⟨hs, _⟩ | ⟨_, hk, n5, B⟩ | ⟨_, hk, n5, LE⟩
  · exact absurd hs hes
  · obtain ⟨fitb, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_basic_in h.dv h.slotValid hbd hes hk
    have fitb' : A + c * (nodeRec (D m a) ee).sszSize < 2 ^ 64 := fitb
    rw [Nat.mod_eq_of_lt (by omega)] at B
    obtain ⟨tr1, t1, p1, d1⟩ := h.basic_run hbd hes hk B
    have hw : W0 m a = ByteArray.empty ++ bytesAt m A (c * (nodeRec (D m a) ee).sszSize) := by
      rw [h.w0_elems hbd]
      simp only [encElems, ne_eq, hes, not_false_eq_true, if_true, hk]
    have sz : (W0 m a).size = c * (nodeRec (D m a) ee).sszSize := by
      rw [hw, ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add]
    refine ⟨_, _, _, p0.append p1, d1, ?_⟩
    have L1 := h.one
    rw [← sz]
    generalize (W0 m a).size = L
    have : L ≤ 256 * lv m a * L := by
      have := Nat.mul_le_mul_right L (show 1 ≤ 256 * lv m a by omega); omega
    rcases Bool.eq_false_or_eq_true (writes m a) with hw' | hw' <;>
      simp only [hw', if_true, if_false, Bool.false_eq_true] <;> omega
  · rcases Nat.eq_zero_or_pos c with rfl | cpos
    · obtain ⟨tr1, t1, p1, d1⟩ := h.elem_exit (ee := ee) (c := 0) (A := A % 2 ^ 64) LE
      have hw : W0 m a = elemPre (D m a) (cw m a) ee (A % 2 ^ 64) 0 .empty := by
        rw [h.w0_elems hbd, Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp _ hes hk]
        simp only [elemPre, List.range_zero, List.foldl_nil]
      exact ⟨_, _, _, p0.append p1, by rw [hw]; exact d1, by omega⟩
    have f0 := h.comp_fit hbd hes hk cpos
    rw [Nat.zero_mul, Nat.add_zero] at f0
    have hA : A < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hA] at LE
    have hfit : ∀ k ≤ c, A + k * (nodeRec (D m a) ee).memSize < 2 ^ 64 := by
      intro k hk'
      rcases Nat.eq_zero_or_pos k with rfl | kp
      · simpa using hA
      · have f1 := h.comp_fit hbd hes hk (k := k - 1) (by omega)
        have : (k - 1) * (nodeRec (D m a) ee).memSize + (nodeRec (D m a) ee).memSize =
            k * (nodeRec (D m a) ee).memSize := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel kp]
        omega
    obtain ⟨tr1, t1, n1, p1, d1, b1⟩ := h.elem_loop ih hbd hes hk hee hfit c 0 u0 (by omega) LE
    have hw : W0 m a = elemPre (D m a) (cw m a) ee A c .empty := by
      rw [h.w0_elems hbd, Ssz.Proofs.Reference.CallSite.EncodeChild.elems_comp _ hes hk]; rfl
    have e0 : (elemPre (D m a) (cw m a) ee A 0 .empty).size = 0 := rfl
    rw [e0, Nat.mul_zero, Nat.add_zero, ← hw] at b1
    refine ⟨_, _, _, p0.append p1, by rw [hw]; exact d1, by omega⟩

end Setup

end Ssz.X86_64.ssz_encode_value
