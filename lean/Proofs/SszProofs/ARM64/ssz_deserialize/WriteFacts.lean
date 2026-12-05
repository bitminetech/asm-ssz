import SszProofs.ARM64.ssz_deserialize.WriteMemory
import SszProofs.ARM64.ssz_deserialize.Paths5

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args} {u t : State} {size : Nat}

theorem zeroWithinValue (he : entry m a) (h : size ≤ valueExtent m a) (p : Address)
    (hp : Ssz.Layout.Within (zeroFrom m a) (a.value + size - zeroFrom m a) p) :
    Ssz.Layout.Within a.value (valueExtent m a) p := by
  have lo : a.value ≤ zeroFrom m a := by unfold zeroFrom; split <;> omega
  unfold Ssz.Layout.Within at hp ⊢
  omega

/-- Every caller byte outside the zero fill and changed context words survives setup. -/
theorem writeMem_kept (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (variableRoot : Bool) (p : Address)
    (hs : ¬stack e p) (hc : ¬Ssz.Layout.Within (a.scratch + 112) 16 p)
    (hv : ¬Ssz.Layout.Within (zeroFrom m a) (a.value + size - zeroFrom m a) p) :
    (writeCallMem e.state t.mem variableRoot).read8 p = mF e p := by
  rw [callMem_outside he A big _ _ _ hs hc, z.cleared p, if_neg hv, g.fromSetup p hs]

/-- The setup preserves all bytes of the descriptor and encoding. -/
theorem write_inputs (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (extent : size ≤ valueExtent m a)
    (variableRoot : Bool) :
    AgreeOn (descriptorBytes m a.type) m (fun p => (writeCallMem e.state t.mem variableRoot).read8 p) ∧
    AgreeOn (Ssz.Layout.Within (startN m a) (byteListCount m a.serialized)) m
      (fun p => (writeCallMem e.state t.mem variableRoot).read8 p) := by
  have facts := he
  obtain ⟨_, b, _, _, _, _, _, valDesc, valEnc, scrDesc, scrEnc, _, _⟩ := facts
  have need := big_size he big
  have boundEnc := b.2.2.2.1
  unfold Ssz.Layout.Apart Ssz.Contract.Deserialize.D at valDesc scrDesc
  unfold Ssz.Layout.Apart at valEnc scrEnc
  constructor
  · intro p hp
    have hr : readableC m a p := Or.inl hp
    have hp' : Ssz.Layout.Within a.type (descriptorAt m a.type).size p := hp
    unfold Ssz.Layout.Within at hp'
    have hc : ¬Ssz.Layout.Within (a.scratch + 112) 16 p := by
      unfold Ssz.Layout.Within
      omega
    have hv : ¬Ssz.Layout.Within a.value (valueExtent m a) p := by
      unfold Ssz.Layout.Within
      omega
    exact (writeMem_kept he A big g z variableRoot p (notStack A (Or.inl (readableC_le hr))) hc
      (fun h => hv (zeroWithinValue he extent p h))).trans (mF_readable he A big hr)
  · intro p hp
    have hr : readableC m a p := Or.inr (Or.inr (Or.inl hp))
    have hp' : Ssz.Layout.Within a.serialized (byteListSize m a.serialized) p := by
      unfold Ssz.Layout.Within at hp ⊢
      unfold startN at hp
      omega
    unfold Ssz.Layout.Within at hp'
    have hc : ¬Ssz.Layout.Within (a.scratch + 112) 16 p := by
      unfold Ssz.Layout.Within
      omega
    have hv : ¬Ssz.Layout.Within a.value (valueExtent m a) p := by
      unfold Ssz.Layout.Within
      omega
    exact (writeMem_kept he A big g z variableRoot p (notStack A (Or.inl (readableC_le hr))) hc
      (fun h => hv (zeroWithinValue he extent p h))).trans (mF_readable he A big hr)

theorem write_scratch_context (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (extent : size ≤ valueExtent m a)
    (variableRoot : Bool) :
    ∀ p, scratchBytes m a.scratch p → ¬Ssz.Layout.Within (a.scratch + 112) 16 p →
      (writeCallMem e.state t.mem variableRoot).read8 p = mF e p := by
  intro p hs hc
  have hv : ¬Ssz.Layout.Within (zeroFrom m a) (a.value + size - zeroFrom m a) p := by
    intro hz
    have h := zeroWithinValue he extent p hz
    have apart := he.2.2.2.2.2.2.1
    unfold Ssz.Layout.Apart at apart
    unfold scratchBytes Ssz.Layout.Within at hs
    unfold Ssz.Layout.Within at h
    omega
  exact writeMem_kept he A big g z variableRoot p (notStack A (Or.inr (Or.inr hs))) hc hv

theorem write_image_context (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (written : writtenExtent m a = size)
    (variableRoot : Bool) :
    ∀ p, image e p → (writeCallMem e.state t.mem variableRoot).read8 p = mF e p := by
  intro p hi
  have need := big_size he big
  have hc : ¬Ssz.Layout.Within (a.scratch + 112) 16 p := by
    intro hp
    apply A.dataApart p (Or.inr ?_) hi
    unfold scratchBytes
    unfold Ssz.Layout.Within at hp ⊢
    omega
  have hv : ¬Ssz.Layout.Within (zeroFrom m a) (a.value + size - zeroFrom m a) p := by
    intro hp
    apply A.dataApart p (Or.inl ?_) hi
    have lo : a.value ≤ zeroFrom m a := by unfold zeroFrom; split <;> omega
    rw [written]
    unfold Ssz.Layout.Within at hp ⊢
    omega
  exact writeMem_kept he A big g z variableRoot p (fun hs => (A.stackApart p hs).1 hi) hc hv

end
end Ssz.ARM64.ssz_deserialize
