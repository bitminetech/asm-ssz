import SszProofs.ARM64.ssz_encode_value.OutH
import SszProofs.ARM64.ssz_encode_value.Fits
import SszProofs.ARM64.ssz_encode_value.Saved

/-!
Label 70: variable-size elements, an offset table of `c` holes then each nested value
after its offset. `VInv k`: the head of label 71 (808) after `k` elements, with
`cursor.out` past the walk state `nestBefore k` and, in write mode, its bytes written
except the table entries `k` to `c - 1` (`OutH` with holes `[4k, 4c)`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 descriptorAt)
open Ssz.Reference (nodeRec patchOffset holeBytes walkFrom)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestStep nestSlot)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev nB (m : Bytes) (a : Args) (E c v k : Nat) : ByteArray := nestBefore m (cw m a) E c v k ByteArray.empty
abbrev nP (m : Bytes) (a : Args) (E c v k : Nat) : ByteArray := nestPre m (cw m a) E c v k ByteArray.empty

/-- The head of label 71 after `k` elements. -/
structure VInv (e : Env) (m : Bytes) (a : Args) (E c v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : At e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 5716
  x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 k
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (walkFrom m k v)
  x28 : u.readReg64 (.gpr 28#5) = Oc m a
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (nB m a E c v k).size)
  out : writes m a = true → OutH (fun p => u.mem.read8 p) (out m a) (nB m a E c v k) (fun i => 4 * k ≤ i ∧ i < 4 * c)
  len : evs.length + 160 * (c - k) ≤ 60 + 256 * encMeasure m a * (nB m a E c v k).size
  hk : k ≤ c
  saved : SavedOut e m a u.mem

section
variable {m : Bytes} {a : Args}

theorem nB_zero {E c v : Nat} : nB m a E c v 0 = ByteArray.empty ++ holeBytes (4 * c) := rfl

theorem nB_size {E c v k : Nat} : 4 * c ≤ (nB m a E c v k).size := by
  unfold nB nestBefore
  refine Nat.le_trans ?_ (Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono _ (fun o x => Nat.le_trans
    (Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _)
    (Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ _ _ _ _ _)) _ _)
  simp [Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]

theorem nP_eq {E c v k : Nat} : nP m a E c v k = patchOffset (nB m a E c v k) (4 * k) (nB m a E c v k).size := by
  unfold nP nestPre
  simp

theorem nB_succ {E c v k : Nat} :
    nB m a E c v (k + 1) = cw m a E (nestSlot m v k) (nP m a E c v k) := by
  unfold nB nP nestBefore nestPre
  rw [List.range_succ, List.foldl_append]
  rfl

theorem nP_size {E c v k : Nat} (hk : k < c) : (nP m a E c v k).size = (nB m a E c v k).size := by
  rw [nP_eq]; exact patch_size' _ _ _ (by have := nB_size (m := m) (a := a) (E := E) (c := c) (v := v) (k := k); omega)

/-- The offset of nested element `k` of an accepted call is below 2^32 (the check at label 71 passes). -/
theorem acc_nest (he : EntryK m a) {E c v k : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) (hk : k < c) : (nB m a E c v k).size < 2 ^ 32 := by
  obtain ⟨r, hr⟩ := step_acc he
  have := Ssz.Proofs.Reference.CallSite.EncodeChild.nest_fits (D := D m a) (m := m) (child := cw m a)
    (childC := Ssz.Reference.encWalkC (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)))
    (fun j t o r h => Ssz.Proofs.Reference.EncodeWalk.encWalkC_ok _ _ _ _ _ _ _ h) hb hs hk hr
  simpa using this

def ElemAccepted (m : Bytes) (a : Args) (E c v k : Nat) : Prop :=
  (nB m a E c v k).size < 2 ^ 32 ∧
    ∃ bytes, Ssz.Reference.encodeValue (D m a) m E (nestSlot m v k) = .ok bytes


end

end Ssz.ARM64.ssz_encode_value
