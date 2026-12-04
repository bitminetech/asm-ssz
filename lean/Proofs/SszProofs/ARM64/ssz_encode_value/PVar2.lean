import SszProofs.ARM64.ssz_encode_value.PVar

/-!
One element of label 71 (`var_step`): the test, the offset of element `k` in write mode,
`SER_CHILD` and the child call, the next nested value.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 descriptorAt formNested)
open Ssz.Reference (nodeRec patchOffset holeBytes walkFrom u32Bytes)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestStep nestSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- An output byte `out + i` inside the encoding: writable, apart from the cursor, outside the stack. -/
theorem out_i (he : EntryK m a) (A : Adm e m a) (hw : writes m a = true) {i : Nat} (hi : i < encodedLength m a) :
    (BitVec.ofNat 64 (out m a + i)).toNat = out m a + i ∧ writable m a (BitVec.ofNat 64 (out m a + i)) ∧
      ¬Ssz.Layout.Within a.cursor 16 (BitVec.ofNat 64 (out m a + i)) ∧
      ¬Contract.stack e (BitVec.ofNat 64 (out m a + i)) ∧
      (T0 e).mem.canWrite (BitVec.ofNat 64 (out m a + i)) 1 = true := by
  have ho := out_fits he
  have hin : Ssz.Layout.Within (out m a) (encodedLength m a) (BitVec.ofNat 64 (out m a + i)) := by
    unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega
  obtain ⟨w1, w2, _, w4, _⟩ := out_bytes he A hw hin
  exact ⟨toNat_ofNat_lt (by omega), w1, w2, fun hs => (A.stackApart _ hs).2.2 w1, w4⟩

/-- Bytes `[0, n)` of the encoding kept by a child call that writes after `n`. -/
theorem outH_call (he : EntryK m a) (A : Adm e m a) {u f : State} {pre : ByteArray} {cbs : Nat} {H : Nat → Prop}
    (hroom : pre.size + cbs ≤ encodedLength m a) (hw : writes m a = true)
    (unch : ∀ p, ¬Ssz.Layout.Within a.cursor 8 p →
        ¬(writes m a = true ∧ Ssz.Layout.Within (out m a + pre.size) cbs p) →
        ¬(Contract.stack e p ∧ p.toNat < (T0 e).sp.toNat) → f.mem.read8 p = u.mem.read8 p)
    (h : OutH (fun p => u.mem.read8 p) (out m a) pre H) : OutH (fun p => f.mem.read8 p) (out m a) pre H := by
  apply outH_congr h
  intro i hi _
  obtain ⟨t1, _, w2, ns, _⟩ := out_i he A hw (i := i) (by omega)
  exact unch _ (fun hc => w2 (by unfold Ssz.Layout.Within at hc ⊢; omega))
    (fun ⟨_, hc⟩ => by unfold Ssz.Layout.Within at hc; rw [t1] at hc; omega) (fun ⟨hs, _⟩ => ns hs)

end

end Ssz.ARM64.ssz_encode_value
