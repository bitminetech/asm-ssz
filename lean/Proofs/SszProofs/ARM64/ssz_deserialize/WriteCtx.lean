import SszProofs.ARM64.ssz_deserialize.WriteFacts

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

section
variable {e : Env} {m : Bytes} {a : Args} {u t : State} {size : Nat}

abbrev writeRoot (m : Bytes) (a : Args) : Bool := decide ((rootNode m a.type).sszSize = 0)

abbrev writeBytes (e : Env) (m : Bytes) (a : Args) (t : State) : Bytes :=
  fun p => (writeCallMem e.state t.mem (writeRoot m a)).read8 p

/-- Interpret the actual pre-call context bytes, including the newly set write mode. -/
theorem write_ctx (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (written : writtenExtent m a = size)
    (extent : size ≤ valueExtent m a) :
    CtxFor (writeBytes e m a t) (a.scratch + 96) a.type ∧
    ctxWrite (writeBytes e m a t) (a.scratch + 96) = 1 ∧
    ctxEnd (writeBytes e m a t) (a.scratch + 96) = startN m a + byteListCount m a.serialized ∧
    ctxSha (writeBytes e m a t) (a.scratch + 96) = a.scratch + 8 ∧
    ctxZero (writeBytes e m a t) (a.scratch + 96) = e.base.toNat + 9648 := by
  let mc := writeBytes e m a t
  have need := big_size he big
  have hf := (scr_fit he).1
  have sp := A.placed.1
  have tb : textBytes = 11728 := rfl
  have desc1 := (descSame_of_agree he.1 ((agree_F he A big).mono (fun _ hp => Or.inl hp)))
  have desc2 := (descSame_of_agree he.1 (write_inputs he A big g z extent (writeRoot m a)).1)
  have word (k : Nat) (h1 : k + 8 ≤ 16 ∨ 32 ≤ k) (h2 : k + 8 ≤ 48) :
      u64At mc (a.scratch + 96 + k) = u64At (mF e) (a.scratch + 96 + k) := by
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    exact write_scratch_context he A big g z extent (writeRoot m a) _
      (by unfold scratchBytes Ssz.Layout.Within Ssz.Layout.addr; rw [toNat_ofNat_lt (by omega)]; omega)
      (by unfold Ssz.Layout.Within Ssz.Layout.addr; rw [toNat_ofNat_lt (by omega)]; omega)
  have sha : ctxSha mc (a.scratch + 96) = a.scratch + 8 := by
    unfold ctxSha
    rw [word 32 (by decide) (by decide)]
    exact ctxSha_F he A big
  have zero : ctxZero mc (a.scratch + 96) = e.base.toNat + 9648 := by
    unfold ctxZero
    rw [word 40 (by decide) (by decide)]
    exact ctxZero_F he A big
  have old := ctx_F he A big
  obtain ⟨al, fit, nodes, fields, sh, zr, _⟩ := old
  rw [ctxSha_F he A big] at sh
  rw [ctxZero_F he A big] at zr
  have sh' : ShaList mc (a.scratch + 8) :=
    shaList_frame sh (fun p hp => by
      unfold Ssz.Layout.Within at hp
      exact write_scratch_context he A big g z extent (writeRoot m a) p
        (by unfold scratchBytes Ssz.Layout.Within; omega) (by unfold Ssz.Layout.Within; omega))
  have zr' : ZeroTable mc (e.base.toNat + 9648) :=
    zeroTable_frame zr (fun p hp => by
      unfold Ssz.Layout.Within at hp
      exact write_image_context he A big g z written (writeRoot m a) p (Or.inl (by
        unfold Ssz.Layout.Within; rw [tb]; omega)))
  have words := callMem_ctx he A big t.mem (writeRoot m a)
  have raw (k : Nat) : u64At mc (a.scratch + 96 + k) =
      ((writeCallMem e.state t.mem (writeRoot m a)).read64 (cA e.state + BitVec.ofNat 64 k)).toNat := by
    rw [u64At_read64 mc (writeCallMem e.state t.mem (writeRoot m a)) (fun _ => rfl)]
    rw [cA_add, rS_add A, Nat.add_assoc]
  have mode : ctxWrite mc (a.scratch + 96) = 1 := by
    unfold ctxWrite
    rw [raw 16, words.1]
    rfl
  have endAddr : ctxEnd mc (a.scratch + 96) = startN m a + byteListCount m a.serialized := by
    unfold ctxEnd
    have endFit := (bl_facts he).2
    rw [raw 24, words.2, stA_val he A, cnt_val he A, ofNat_add64, toNat_ofNat_lt (by unfold startN; omega)]
  refine ⟨⟨al, fit, ?_, ?_, (by rw [sha]; exact sh'), (by rw [zero]; exact zr'), Or.inr mode⟩, mode, endAddr, sha, zero⟩
  · unfold ctxNodes
    rw [← Nat.add_zero (a.scratch + 96), word 0 (by decide) (by decide), Nat.add_zero]
    rw [ctxNodes] at nodes
    rw [nodes, desc1.nodesOffset, desc2.nodesOffset]
  · unfold ctxFields
    rw [word 8 (by decide) (by decide)]
    rw [ctxFields] at fields
    rw [fields, desc1.fieldsOffset, desc2.fieldsOffset]


end
end Ssz.ARM64.ssz_deserialize
