import SszProofs.RISCV64.ssz_encode_value.Elems60

/-! Label 40 of `ssz_encode_value`, pass 1 (offsets 0x1190 to 0x11e6): each field of the
container at `v` in declaration order; a variable-size field leaves a 4-byte hole for its
offset, any other field is encoded in place by a recursive call. The loop state after `k`
fields is the reference's `fixedPre … k`. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The field records of the call's container node. -/
abbrev fsOf (C : Call) : List TypeField := fieldRecs (D C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a))

/-- The child walk. -/
abbrev FW (C : Call) : EncChild := encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))

/-- Field `j` (the default record past the end). -/
abbrev fld (C : Call) (j : Nat) : TypeField := (fsOf C)[j]?.getD default

/-- The first field record's address. -/
abbrev fa0 (C : Call) : Nat := (D C.m C.a).fieldAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element

/-- The holes of pass 1 after `k` fields: the offsets of the variable fields before `k`. -/
def holes1 (C : Call) (k : Nat) : Nat → Prop := fun i =>
  ∃ j, j < k ∧ fieldVariable (fld C j) = true ∧ (fld C j).sszOffset ≤ i ∧ i < (fld C j).sszOffset + 4

/-- The view of pass 1 at field `k`: s4 = v, s7 = the first record, s8 = the count, s9 = `out`, s10 = k. -/
def viewP1 (C : Call) (v n k : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(20, ofN v), (23, ofN (fa0 C)), (24, ofN n), (25, ofN (out C.m C.a)), (26, ofN k)])

theorem fld_eq {C : Call} {j : Nat} (hj : j < (fsOf C).length) : fld C j = (fsOf C)[j] := by
  simp [fld, List.getElem?_eq_getElem hj]

theorem fld_rec {C : Call} {j : Nat} (hj : j < (fsOf C).length) :
    fld C j = fieldRec (D C.m C.a) ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + j) := by
  rw [fld_eq hj]; simp [fsOf, fieldRecs]

theorem fieldAddr_k (C : Call) (k : Nat) :
    (D C.m C.a).fieldAddr ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element + k) = fa0 C + 32 * k := by
  simp only [fa0, Descriptor.fieldAddr, fieldStride]; ring

theorem ofN_shl5 {k : Nat} (hk : k < 2 ^ 59) : ofN k <<< (5 : BitVec 6).toNat = ofN (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : (5 : BitVec 6).toNat = 5 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

theorem andi1 (x : Nat) (hx : x < 2 ^ 64) : (ofN x &&& 0x1) = ofN (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_of hx, toNat_of (by omega)]
  show x &&& 1 = x % 2
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

end Ssz.RISCV64.ssz_encode_value
