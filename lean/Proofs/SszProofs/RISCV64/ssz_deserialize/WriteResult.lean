import SszProofs.RISCV64.ssz_deserialize.WriteHeader
import SszProofs.RISCV64.ssz_deserialize.WriteCompose

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.Proofs.Reference.DecodePadding (resultKeep)
open Ssz.Proofs.Reference.DecodeWalk (DeserializeHolds deserializeWalk_ok lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.Frame (sameBytes_of_agree u64At_same)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {size : Nat}
variable {before after : Bytes} {nx : Nat}
variable (g : Good base e m a P)
include g

/-- The native decoder result after initialization entails the full canonical deserializer result. -/
theorem writeResult (hp : P.nScr ≤ P.scr)
    (setup : TopSetup m before a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a)
      a.value nx)
    (hout : a.value + size < 2 ^ 64)
    (hroom : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    {s0 st : DState} (hmeas : measureWalk m a = .ok (s0, size))
    (hwtop : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st, size))
    (he : Ssz.Contract.DecodeValue.entry before (writeCallee m a P size))
    (hw : Ssz.Contract.DecodeValue.writes before (writeCallee m a P size) = true)
    (hres : resultKeep before (writeCallee m a P size) 0 after)
    (hzero : ∀ k, zeroStart a P ≤ k → k < a.value + size → byteAt before k = 0)
    (hheader : (root m a).sszSize = 0 → u64At before a.value = u64At m a.value) :
    result m a 0 after := by
  have hwalk := topWalk_ok hwtop
  have hfit : ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64 :=
    fun _ _ h => topStores_fit setup.valid setup.count64 setup.end56 hwtop hout h
  have hsize (h : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0) : size =
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize :=
    Ssz.Proofs.Reference.DecodeEntry2.top_size_fixed m a.type _ _ _ h st size hwtop
  have hvr (p : Addr) := top_vr setup (R := topRoom (descriptorAt m a.type) size) rfl hsize p
  have hRoom : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 ∧
      u64At m a.value < size) := by
    intro ⟨h0, hL⟩
    have := hroom (by rwa [rootRec g.ent])
    omega
  have hRun := deserializeWalk_ok (descriptorAt m a.type) m a.value (u64At m a.value)
    (startOf m a) (countOf m a) (scratchSize m a.scratch) size size s0 st (scrOk g hp) hmeas hRoom hwtop
  apply Ssz.Proofs.Reference.DecodeStores.deserialize_link m a g.ent 0 after
  change DeserializeHolds _ m after a.value 0
    (Ssz.Reference.deserializeWalk (descriptorAt m a.type) m a.value (u64At m a.value) (startOf m a)
      (countOf m a) (scratchSize m a.scratch))
  rw [hRun]
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk hK
    change k < a.value + size at hK
    have hlo : a.value ≤ k := by
      dsimp only at hk
      split at hk <;> omega
    have hx : k < 2 ^ 64 := by omega
    have startEq : (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0
        then a.value else a.value + 8) = zeroStart a P := by
      unfold zeroStart
      rw [nrZ g]
      by_cases hz : P.nSsz = 0
      · simp [hz]
      · simp [hz]
    change (if (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 then a.value else a.value + 8) ≤ k at hk
    rw [startEq] at hk
    have kval : Ssz.Contract.DecodeValue.valueRegion before (writeCallee m a P size) (addr k) := by
      apply (hvr _).mpr
      unfold addr
      rw [Ssz.RISCV64.ssz_child_level.toNat_of hx]
      exact ⟨hlo, hK⟩
    exact topByte setup he hw hwalk hfit hres hx kval (hzero k hk hK)
  · intro hvar
    have h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by
      simpa using hvar
    have hroot : (root m a).sszSize = 0 := by rw [rootRec g.ent]; exact h0
    have h8 := measuredSize_min g (by rwa [nrZ g] at h0) hmeas
    have hh : u64At after a.value = u64At before a.value := by
      apply u64At_same (sameBytes_of_agree _ (by omega))
      intro p h
      have hx := p.isLt
      have ha : addr p.toNat = p := Ssz.Proofs.Reference.DecodePadding.addr_toNat p
      have hv : Ssz.Contract.DecodeValue.valueRegion before (writeCallee m a P size) p :=
        (hvr p).mpr (by unfold Within at h; omega)
      have hpas := topByteAfter setup he hw hwalk hfit hres hx (by rwa [ha])
      have hn := topHeaderNoStore setup.valid setup.count64 setup.end56 h0 hwtop h.1 h.2
      rw [hn] at hpas
      change (⟨after (addr p.toNat)⟩ : UInt8) = ⟨before (addr p.toNat)⟩ at hpas
      rw [ha] at hpas
      exact congrArg UInt8.toBitVec hpas
    exact hh.trans (hheader hroot)

end

end Ssz.RISCV64.ssz_deserialize
