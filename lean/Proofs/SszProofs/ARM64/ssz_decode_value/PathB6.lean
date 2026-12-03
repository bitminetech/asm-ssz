import SszProofs.ARM64.ssz_decode_value.PathB5

/-!
Group (b), the head of a `BitList` part (2096 to 2148): `TRUNCATED`, `EMPTY_ENCODING`
(scope 0), the last byte; when it is 0, the zero scan (label 34) refuses with
`NO_DELIMITER` (every byte 0) or `TRAILING_ZEROS`.

- `bits_part`: the walk of a `BitList` part is `decBitList`.
- `JDelim`: the continuation at 2152 (label 35, the last byte is not 0).
- `zscan`: the zero scan loop.
- `bits_head`: `JDelim → JBits`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags flags_z flags_c)
open Ssz.Layout (u64At byteAt)
open Ssz.Reference (DState DecChild decStep decFinish decPart decBitList nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt step_part)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem bits_part {m : Bytes} {a : Args} {r b : Nat} {stp : DState}
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindBitList) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (decBitList m (nd m a) r b (scope m a) (endAddr m a) stp) := by
  rw [step_part hp (kid m a)]
  unfold decPart
  rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk]

/-- 2152 (label 35): the last byte `X14` of the encoding is not 0. -/
def JDelim (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 90 → u.pc = e.base + BitVec.ofNat 64 2152 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind = Ssz.Layout.kindBitList → PartRegs m a u r b → CurAt m a u stp →
    stp.pos + scope m a ≤ endAddr m a → scope m a ≠ 0 →
    (byteAt m (stp.pos + scope m a - 1)).toNat ≠ 0 →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) →
    u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (byteAt m (stp.pos + scope m a - 1)).toNat → Done e m a stB

theorem hs_iff' (x y : BitVec 64) : ConditionHolds .CS (subFlags x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, flags_c]

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem byte_rd (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool}
    (c : Ctx e.base e.sha (T0 e) F (WS e m a) u) {x : Nat} (h1 : pos m a ≤ x) (h2 : x < endAddr m a) (o : Nat) :
    u.mem.canRead (BitVec.ofNat 64 x) 1 = true ∧ u.mem.read8 (BitVec.ofNat 64 x) = m (BitVec.ofNat 64 x) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [bev e.base o (T0 e).sp false (BitVec.ofNat 64 x) 1] := by
  have e63 : endAddr m a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have rq := enc_rdv (m := m) (a := a) (x := x) (by omega) h1 h2
  obtain ⟨vq, cq⟩ := enc_byte he A c rq
  refine ⟨(c.keep _).1 cq, vq, ?_⟩
  apply good_of_own
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact own_bev (by rw [sp_T0]; exact low0 A) fun i hi => ⟨fun c => absurd c (by decide), fun _ => by
    have : i = 0 := by omega
    subst this; left; simpa using rdv_readable rq⟩

end

end Ssz.ARM64.ssz_decode_value
