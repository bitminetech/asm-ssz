import SszProofs.X86_64.ssz_encode_value.Leaf

/-! Loads of any node record of the descriptor, and of the step bound. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem nodeJ_bytes {j : Nat} (hj : j < (D m a).nodesCount) (k : Nat) (hk : k < 72) :
    a.desc ≤ (D m a).nodeAddr j + k ∧ (D m a).nodeAddr j + k < a.desc + (D m a).size := by
  obtain ⟨_, l1, l2, l3⟩ := h.layout
  unfold Descriptor.nodeAddr nodeStride
  have hb : (D m a).base = a.desc := rfl
  rw [hb]
  have : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by
    have := Nat.mul_le_mul_left 72 (show j + 1 ≤ (D m a).nodesCount by omega); omega
  omega

theorem desc_frozen (x : Nat) (lo : a.desc ≤ x) (hi : x < a.desc + (D m a).size) :
    readable m a (nv x) ∧ ¬Within a.cursor 8 (nv x) := by
  have l := h.layout.1
  refine ⟨h.desc_readable _ lo hi, fun w => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, cS, _⟩ := h.entry
  refine apart_within cS.1 (p := nv x) ?_ ⟨w.1, by have := w.2; omega⟩
  show a.desc ≤ (nv _).toNat ∧ (nv _).toNat < a.desc + (D m a).size
  rw [nv_toNat (by omega)]; omega

theorem nodeJ_load {M : Mem} (ok : MemOK e m a M) {j : Nat} (hj : j < (D m a).nodesCount) (k : Nat)
    (hk : k + 8 ≤ 72) : M.readSize .q (nv ((D m a).nodeAddr j + k)) = nv (u64At m ((D m a).nodeAddr j + k)) := by
  refine h.load_frozen ok _ (fun i hi => ?_)
  have := h.nodeJ_bytes hj (k + i) (by omega)
  rw [Nat.add_assoc]; exact h.desc_frozen _ this.1 this.2

theorem nodeJ_safe {j : Nat} (hj : j < (D m a).nodesCount) (k : Nat) (hk : k + 8 ≤ 72) :
    SafeAcc e m a [⟨false, nv ((D m a).nodeAddr j + k), 8⟩] := by
  have l := h.layout.1
  have := h.nodeJ_bytes hj (k + 7) (by omega)
  refine h.safe_read _ _ (by omega) (fun i hi => ?_)
  have := h.nodeJ_bytes hj (k + i) (by omega)
  rw [Nat.add_assoc]; exact h.desc_readable _ this.1 this.2

theorem nodeJ_field {j : Nat} (k : Nat) :
    u64At m ((D m a).nodeAddr j + k) = u64At (D m a).mem ((D m a).nodeAddr j + k) := rfl

end Setup

end Ssz.X86_64.ssz_encode_value
