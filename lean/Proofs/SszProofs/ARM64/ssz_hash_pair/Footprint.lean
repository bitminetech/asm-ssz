import SszProofs.ARM64.ssz_hash_pair.Result

/-!
Every access of the asm-ssz events of `ssz_hash_pair` is a stack byte, an image
byte, or a byte the contract lets it read (reads) or write (writes).
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.HashPair

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- An access byte allowed by the contract. -/
def Ok (e : Env) (m : Crypto.Baseline.Memory) (a : Args) (write : Bool) (p : Address) : Prop :=
  stack e p ∨ image e p ∨ (write = true → writable m a p) ∧ (write = false → readable m a p ∨ writable m a p)

/-- The asm-ssz events of one call: before and after `crypto_sha256`. -/
def ownTrace (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : List Event :=
  bodyTrace e.base e.sha e.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.left)
    (BitVec.ofNat 64 a.right) (BitVec.ofNat 64 a.out) (bufOf m a) ++ tailTrace e.base e.state.sp

theorem ownTrace_ok {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) (adm : Adm e m a) :
    ∀ ev ∈ ownTrace e m a, ∀ acc ∈ ev.accesses, ∀ p ∈ DataAccess.addresses acc, Ok e m a acc.write p := by
  obtain ⟨_, ctxF, ⟨_, shaF, _, _, _⟩, ⟨_, leftF⟩, ⟨_, rightF⟩, ⟨_, outF⟩, _, _, _, _, _⟩ := he
  unfold Ssz.Layout.Fits at ctxF shaF leftF rightF outF
  have r := room adm
  have spLt := e.state.sp.isLt
  have shaLt := adm.placed.2.1
  have hbuf : bufOf m a = BitVec.ofNat 64 (sha m a) := rfl
  have stackR : ∀ w p, e.state.sp.toNat - 512 ≤ p.toNat → p.toNat < e.state.sp.toNat → Ok e m a w p :=
    fun w p h1 h2 => Or.inl ((stack_iff adm p).mpr ⟨h1, h2⟩)
  have readR : ∀ p, readable m a p → Ok e m a false p :=
    fun p h => Or.inr (Or.inr ⟨fun w => absurd w (by decide), fun _ => Or.inl h⟩)
  have writeR : ∀ p, writable m a p → Ok e m a true p :=
    fun p h => Or.inr (Or.inr ⟨fun _ => h, fun w => absurd w (by decide)⟩)
  have imageR : ∀ w p, Ssz.Layout.Within e.sha.toNat 896 p → Ok e m a w p :=
    fun w p h => Or.inr (Or.inl (Or.inr h))
  simp only [ownTrace, bodyTrace, tailTrace, enterTrace, copyTrace, leaveTrace, pairEvent, plainEvent,
    callFootprint, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, DataAccess.addresses, List.forall_mem_map, List.mem_range,
    hbuf, true_and]
  and_intros
  all_goals intro i hi
  all_goals first
    | (apply stackR <;> bv_omega)
    | (apply readR; left; unfold Ssz.Layout.Within; bv_omega)
    | (apply readR; right; left; unfold Ssz.Layout.Within; bv_omega)
    | (apply readR; right; right; left; unfold Ssz.Layout.Within; bv_omega)
    | (apply readR; right; right; right; unfold Ssz.Layout.Within; bv_omega)
    | (apply writeR; left; unfold Ssz.Layout.Within; bv_omega)
    | (apply writeR; right; unfold Ssz.Layout.Within; bv_omega)
    | (apply imageR; unfold Ssz.Layout.Within; bv_omega)

end Ssz.ARM64.ssz_hash_pair
