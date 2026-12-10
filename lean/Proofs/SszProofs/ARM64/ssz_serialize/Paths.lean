import SszProofs.ARM64.ssz_serialize.Call2

/-!
`ssz_serialize` after the scratch check passed (`ok_path`): SETUP_CTX and the measuring
call (`call1`), the size check against `serialized.size` (`mid_cmp`), then either
BUFFER_TOO_SMALL (6412 and LEAVE) or the header stores and the writing call (`mid_set`,
`call2`), MOV X0, #0, B 90 and LEAVE.
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Serialize Ssz.Proofs.Reference.CallSite
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal_of_enc equal_at run_all ok_path sIn sAdm size_fit
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A word of a memory that agrees with `m` on it. -/
theorem word_m {M : Arm64.Memory} {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ p : BitVec 64, Ssz.Layout.Within x 8 p → M.read8 p = m p) :
    M.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  have e1 := same_word (M := m) (M' := fun p => M.read8 p) hx h
  rw [u64At_read64 _ M (fun _ => rfl)] at e1
  apply BitVec.eq_of_toNat_eq
  rw [e1, toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)]

/-- After the first call, a byte that is neither writable nor a stack byte is the entry byte. -/
theorem f_m (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {f : State}
    (kept : ∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
      f.mem.read8 p = (memF e.base e.state).read8 p)
    {p : BitVec 64} (hs : ¬stack e p) (hsc : ¬scratchBytes m a.scratch p) : f.mem.read8 p = m p := by
  have r := room A
  rw [kept p (fun h => hs (by rw [stack_iff A]; rw [curN_eq A] at h; unfold Ssz.Layout.Within at h; omega))
    (fun h => hs h.1)]
  exact mB_out (sIn he) A big hs hsc

/-- `serialized` bytes are neither stack nor scratch bytes. -/
theorem ser_ns (he : entry m a) (A : SAdm e m a) {p : BitVec 64}
    (hp : Ssz.Layout.Within a.serialized (outSize m a) p) : ¬stack e p ∧ ¬scratchBytes m a.scratch p := by
  have os := out_scr he
  refine ⟨notStack A (Or.inr (Or.inl hp)), fun h => ?_⟩
  unfold scratchBytes Ssz.Layout.Within at h; unfold Ssz.Layout.Within at hp; unfold Ssz.Layout.Apart at os; omega

/-- The serialize walk when both checks pass, when the second fails, and when the measure pass refuses. -/
theorem walk_ok (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {bytes : ByteArray}
    (hwc : Ssz.Reference.encodeWalkC (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes) (fits : 24 + bytes.size ≤ outSize m a) :
    Ssz.Reference.serializeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) (outSize m a) = .ok bytes := by
  have L := sIn he
  unfold Ssz.Reference.serializeWalk
  rw [nodeRec_root L, if_neg big]
  rw [hwc]; dsimp only; rw [if_neg (by omega)]

theorem walk_small (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {bytes : ByteArray}
    (hwc : Ssz.Reference.encodeWalkC (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes) (sm : outSize m a < 24 + bytes.size) :
    Ssz.Reference.serializeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) (outSize m a) =
      .error Status.BUFFER_TOO_SMALL := by
  have L := sIn he
  unfold Ssz.Reference.serializeWalk
  rw [nodeRec_root L, if_neg big]
  rw [hwc]; dsimp only; rw [if_pos sm]

theorem walk_refuse (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (hwc : Ssz.Reference.encodeWalkC (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .error Status.RANGE) :
    Ssz.Reference.serializeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) (outSize m a) =
      .error Status.RANGE := by
  have L := sIn he
  unfold Ssz.Reference.serializeWalk
  rw [nodeRec_root L, if_neg big]
  rw [hwc]

end

end Ssz.ARM64.ssz_serialize
