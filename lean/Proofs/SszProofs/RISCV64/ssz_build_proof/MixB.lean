import SszProofs.RISCV64.ssz_build_proof.MixA

/-! `ssz_build_proof`: label 31 to the end of the mixin test (`r31m`), and the left turn at a
mixin level (`mixL0` in pass 0, `mixL1` in pass 1: the node is the length word), to label 35. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Reference (idxBit valueLevel)
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- The bit of the turn. -/
abbrev bitM (m : Bytes) (a : Args) (used : Nat) : Nat := idxBit (index m a) (dD m a - used - 1)

theorem bitM_le (m : Bytes) (a : Args) (used : Nat) : bitM m a used ≤ 1 := by
  unfold bitM idxBit; omega

set_option maxRecDepth 100000 in
/-- Label 31 to the `bne` of the bit, at a mixin level. -/
theorem r31m (ent : entry m a) (adm : Adm b e m a) (h : Cr b e m a P lv w i s used acc u) (hu : used < dD m a)
    (hmx : (refL m a i s).mixin ≠ 0) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xc12 [] (viewM m a e lv w used (ofN (refL m a i s).mixin)) A 12 := by
  obtain ⟨A1, R1⟩ := r31mix ent adm h (by omega)
  have ml := (refL_lt h.st).2.1
  exact ⟨_, (R1.trans (q1 hfq (brF at_e8 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_eq' ml]; exact decide_eq_false (by simpa using hmx))))).trans (mixHead ent adm h hu)⟩

set_option maxRecDepth 100000 in
/-- The left turn in pass 0: to label 35. -/
theorem mixL0 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h : Cr b e m a 0 lv w i s used acc u)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hbit : bitM m a used = 0) :
    ∃ A R, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xc78 [] R A 15 ∧
      ∀ x v, viewK m a e lv w (used + 1) x = some v → R x = some v := by
  obtain ⟨A0, R0⟩ := r31m ent adm h hu hmx
  obtain ⟨l1, c1, q1'⟩ := ldF adm hb h.auth (k := 56) (by omega) (by omega) (ad := sp1 e + 0x38) rfl
  have v1 : (writes u.mem []).read64 (sp1 e + 0x38) = ofN 0 := h.pass
  have R := ((R0.trans (q1 hfq (brF at_102 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_ne' (by have := bitM_le m a used; unfold bitM at this; omega)]; exact decide_eq_false (by have : idxBit (index m a) (dD m a - used - 1) = 0 := hbit; rw [this]; decide))))).trans
    (q2 hfq (load at_106 (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hfq (brT (T := 0xc78) at_108 (by imgB) (by decide) rfl rfl (by decide) (by decide)))
  exact ⟨_, _, R, by unfold viewK; wkr⟩

end

end Ssz.RISCV64.ssz_build_proof
