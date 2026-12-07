import SszProofs.ARM64.ssz_decode_value.KeepFinish
import SszProofs.ARM64.ssz_decode_value.LeafA3
import SszProofs.ARM64.ssz_decode_value.ProAt

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue Ssz.Reference
open Ssz.Proofs.Reference.DecodeWalk (lastStore)
open Ssz.Proofs.Reference.DecodeStores (lastStore_append lastStore_single)
open Ssz.Proofs.Reference.DecodePadding (toNat_addr_lt)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {e : Env} {m : Bytes} {a : Args} {u v : State} {st : DState}

theorem KeepsUnstored.mem_eq (h : KeepsUnstored m a u st) (eq : v.mem = u.mem) :
    KeepsUnstored m a v st := by
  intro hw p hp absent
  rw [eq]
  exact h hw p hp absent

theorem KeepsUnstored.stores_eq {t : DState} (h : KeepsUnstored m a u st) (eq : t.writes = st.writes) :
    KeepsUnstored m a u t := by
  intro hw p hp absent
  rw [eq] at absent
  exact h hw p hp absent

/-- Moving the cursor or updating the private frame cannot change a value byte. -/
theorem KeepsUnstored.outside (he : entry m a) (A : Adm e m a) (h : KeepsUnstored m a u st)
    (same : ∀ p, ¬Contract.stack e p → ¬Ssz.Layout.Within a.cursor 16 p →
      v.mem.read8 p = u.mem.read8 p) : KeepsUnstored m a v st := by
  intro hw p hp absent
  have hv := vr_facts he A hw hp
  exact (same p hv.2.2.2.1 hv.2.2.2.2.1).trans (h hw p hp absent)

/-- The entry and prologue leave all value bytes untouched. -/
theorem keepsUnstored_prologue (A : Adm e m a)
    (same : ∀ p, ¬Within ((T0 e).sp + 128#64) 32 p → u.mem.read8 p = (T0 e).mem.read8 p) :
    KeepsUnstored m a u (st0 m a) := by
  intro hw p hp _
  have ns : ¬Contract.stack e p := fun hs => (A.stackApart p hs).2.2 (Or.inr ⟨hw, hp⟩)
  rw [same p (fun h => ns (in_frame A (by
    rw [sp_T0] at h
    unfold Within at h
    unfold S0 at h ⊢
    bv_omega))), read8_T0' A ns]

/-- Append one actual contiguous store, leaving bytes outside that store unchanged. -/
theorem KeepsUnstored.snoc (h : KeepsUnstored m a u st) {base : Nat} {bytes : ByteArray}
    (fits : writes m a = true → base + bytes.size ≤ 2 ^ 64)
    (same : ∀ p, (writes m a = true → ∀ j, j < bytes.size → p ≠ BitVec.ofNat 64 (base + j)) →
      v.mem.read8 p = u.mem.read8 p) :
    KeepsUnstored m a v (st.store (base, bytes)) := by
  intro hw p hp absent
  change lastStore (st.writes ++ [(base, bytes)]) p.toNat = none at absent
  rw [lastStore_append, lastStore_single] at absent
  have noHit : ¬(base ≤ p.toNat ∧ p.toNat < base + bytes.size) := by
    intro hit
    rw [if_pos hit] at absent
    cases absent
  rw [if_neg noHit] at absent
  rw [same p (fun _ j hj eq => ?_)]
  · exact h hw p hp absent
  · have natEq := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := fits hw; omega)] at natEq
    exact noHit ⟨by omega, by omega⟩

end
end Ssz.ARM64.ssz_decode_value
