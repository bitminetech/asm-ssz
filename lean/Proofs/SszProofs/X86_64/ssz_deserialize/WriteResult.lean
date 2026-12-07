import SszProofs.X86_64.ssz_deserialize.WriteHeader
import SszProofs.X86_64.ssz_deserialize.WriteEntry

namespace Ssz.X86_64.ssz_deserialize

open Crypto.Baseline Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.X86_64.Machine (Env Bytes)
open Ssz.X86_64.DeSer (slN curN)
open Ssz.Proofs.Reference.DecodePadding (resultKeep)
open Ssz.Proofs.Reference.DecodeWalk (DeserializeHolds deserializeWalk_ok lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.Frame (sameBytes_of_agree u64At_same)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args} {size : Nat}
variable {before after final : Bytes} {nx : Nat}


/-- The native decoder result after initialization entails the full canonical deserializer result. -/
theorem writeResult (ent : entry m a)
    (scr : ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch)
    (minimum : (root m a).sszSize = 0 → 8 ≤ size)
    (setup : TopSetup m before a.type (a.scratch + 96) (slN e) (curN e) (startOf m a) (countOf m a)
      a.value nx)
    (hout : a.value + size < 2 ^ 64)
    (hroom : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    {s0 st : DState} (hmeas : measureWalk m a = .ok (s0, size))
    (hwtop : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st, size))
    (he : Ssz.Contract.DecodeValue.entry before (writeArgs m a e size))
    (hw : Ssz.Contract.DecodeValue.writes before (writeArgs m a e size) = true)
    (hres : resultKeep before (writeArgs m a e size) 0 after)
    (hzero : ∀ k, (if (root m a).sszSize = 0 then a.value + 8 else a.value) ≤ k → k < a.value + size → byteAt before k = 0)
    (hheader : (root m a).sszSize = 0 → u64At before a.value = u64At m a.value)
    (tail : ∀ p, Within a.value size p → final p = after p) :
    result m a 0 final := by
  have hwalk := topWalk_ok hwtop
  have hfit : ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64 :=
    fun _ _ h => topStores_fit setup.valid setup.count64 setup.end56 hwtop hout h
  have hsize (h : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0) : size =
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize :=
    Ssz.Proofs.Reference.DecodeEntry2.top_size_fixed m a.type _ _ _ h st size hwtop
  have hvr (p : Address) := top_vr setup (R := topRoom (descriptorAt m a.type) size) rfl hsize p
  have hRoom : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 ∧
      u64At m a.value < size) := by
    intro ⟨h0, hL⟩
    have := hroom (by rwa [rootRec ent])
    omega
  have hRun := deserializeWalk_ok (descriptorAt m a.type) m a.value (u64At m a.value)
    (startOf m a) (countOf m a) (scratchSize m a.scratch) size size s0 st scr hmeas hRoom hwtop
  apply Ssz.Proofs.Reference.DecodeStores.deserialize_link m a ent 0 final
  change DeserializeHolds _ m final a.value 0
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
    have hz : (if (root m a).sszSize = 0 then a.value + 8 else a.value) ≤ k := by
      rw [rootRec ent]
      by_cases var : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0
      · simpa [var] using hk
      · simpa [var] using hk
    have kval : Ssz.Contract.DecodeValue.valueRegion before (writeArgs m a e size) (addr k) := by
      apply (hvr _).mpr
      rw [Ssz.Proofs.Reference.DecodePadding.toNat_addr_lt hx]
      exact ⟨hlo, hK⟩
    have heq := tail (addr k) (by
      unfold Within
      rw [Ssz.Proofs.Reference.DecodePadding.toNat_addr_lt hx]
      exact ⟨hlo, hK⟩)
    have bt : byteAt final k = byteAt after k := by unfold byteAt; rw [heq]
    rw [bt]
    exact topByte setup he hw hwalk hfit hres hx kval (hzero k hz hK)
  · intro hvar
    have h0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by
      simpa using hvar
    have hroot : (root m a).sszSize = 0 := by rw [rootRec ent]; exact h0
    have h8 := minimum hroot
    have hh : u64At final a.value = u64At before a.value := by
      apply u64At_same (sameBytes_of_agree _ (by omega))
      intro p h
      have hx := p.isLt
      have ha : addr p.toNat = p := Ssz.Proofs.Reference.DecodePadding.addr_toNat p
      have hv : Ssz.Contract.DecodeValue.valueRegion before (writeArgs m a e size) p :=
        (hvr p).mpr (by unfold Within at h; omega)
      have hpas := topByteAfter setup he hw hwalk hfit hres hx (by rwa [ha])
      have hn := topHeaderNoStore setup.valid setup.count64 setup.end56 h0 hwtop h.1 h.2
      rw [hn] at hpas
      change (⟨after (addr p.toNat)⟩ : UInt8) = ⟨before (addr p.toNat)⟩ at hpas
      rw [ha] at hpas
      rw [tail p (by unfold Within at h ⊢; omega)]
      exact congrArg UInt8.toBitVec hpas
    exact hh.trans (hheader hroot)

end

end Ssz.X86_64.ssz_deserialize
