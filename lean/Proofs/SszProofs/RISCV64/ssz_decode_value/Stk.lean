import SszProofs.RISCV64.ssz_decode_value.Base

/-! Stack, cursor and alignment facts of one call: the frame bytes are stack bytes, the
cursor words are writable, and the permissions and alignments of their accesses. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)

local notation "ofN" => BitVec.ofNat 64

/-- An address `j` bytes above `sp1` is `192 − j` bytes below `sp0`. -/
theorem sub_frame' (sp : Addr) {F j : Nat} (hj : j ≤ F) (hF : F < 2 ^ 64) :
    sp - (sp + -(ofN F) + ofN j) = ofN (F - j) := by
  apply BitVec.eq_of_toNat_eq
  have hs := sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

theorem sub_frame (sp : Addr) {j : Nat} (hj : j ≤ 192) :
    sp - (sp + -(ofN 192) + ofN j) = ofN (192 - j) := sub_frame' sp hj (by decide)

theorem toNat_add_small (x : Addr) {k : Nat} (h : x.toNat + k < 2 ^ 64) : (x + ofN k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt h

theorem toNat_ofN_small {k : Nat} (h : k < 2 ^ 64) : (ofN k).toNat = k := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

section
variable {C : Call} (g : Good C)
include g

theorem Good.spBig : 0x80000000 + C.B ≤ (sp0 C).toNat ∧ (sp0 C).toNat ≤ 0x100000000 := g.adm.stackRAM

theorem Good.spAl : (sp0 C).toNat % 16 = 0 := g.adm.spAligned

theorem Good.frameB : frameBytes ≤ C.B := frame_le g.hB

theorem Good.sp1_toNat : (sp1 C).toNat = (sp0 C).toNat - 192 := by
  have h1 := g.spBig; have h2 := g.frameB; unfold frameBytes at h2
  have e : sp1 C = sp0 C - ofN 192 := by unfold sp1 sp0; rw [BitVec.sub_eq_add_neg]
  rw [e]; exact MerkleRec.sp_frame_toNat h1.1 h2

/-- A byte `j ∈ [0, 192)` above `sp1` is a stack byte. -/
theorem Good.frameStack {j : Nat} (hj : j < 192) : Machine.stack C.B C.e (sp1 C + ofN j) := by
  unfold Machine.stack
  have e : C.e.cpu.reg 2 - (sp1 C + ofN j) = ofN (192 - j) := sub_frame _ (by omega)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := g.frameB; unfold frameBytes at this
  omega

/-- The 8 bytes at `sp1 + k` are stack bytes. -/
theorem Good.slotStack {k : Nat} (hk : k + 8 ≤ 192) {i : Nat} (hi : i < 8) :
    Machine.stack C.B C.e (sp1 C + ofN k + ofN i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.frameStack (by omega)

theorem Good.slotAl {k : Nat} (hk : k + 8 ≤ 192) (h8 : k % 8 = 0) : (sp1 C + ofN k).toNat % 8 = 0 := by
  have h1 := g.sp1_toNat; have h2 := g.spBig; have h3 := g.spAl
  rw [toNat_add_small _ (by omega)]
  omega

theorem Good.slotR {k : Nat} (hk : k + 8 ≤ 192) : C.e.cpu.mem.canRead (sp1 C + ofN k) 8 = true :=
  Ssz.RISCV64.Bytes.canRead_of_bytes _ _ _ fun i hi => (g.adm.stackPerm _ (g.slotStack hk hi)).1

theorem Good.slotW {k : Nat} (hk : k + 8 ≤ 192) : C.e.cpu.mem.canWrite (sp1 C + ofN k) 8 = true :=
  Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.stackPerm _ (g.slotStack hk hi)).2

theorem Good.qSlot {k : Nat} (hk : k + 8 ≤ 192) (w : Width) (hw : w.bytes ≤ 8) (rw_ : Bool) :
    Q C (if rw_ then .write (sp1 C + ofN k) w else .read (sp1 C + ofN k) w) := by
  cases rw_
  · exact Footprint.ok_read _ _ fun i hi hs _ => absurd (g.slotStack hk (by omega)) hs
  · exact Footprint.ok_write _ _ fun i hi hs _ => absurd (g.slotStack hk (by omega)) hs

/-! ## The cursor -/

theorem Good.curFit : C.a.cursor + 16 ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, hf, -⟩ := g.ent
  unfold Fits at hf; omega

theorem Good.curAl0 : C.a.cursor % 8 = 0 := by
  obtain ⟨-, -, -, -, h, -⟩ := g.ent
  exact h

theorem Good.curByte {k i : Nat} (hk : k + 8 ≤ 16) (hi : i < 8) : Within C.a.cursor 16 (cur C + ofN k + ofN i) := by
  have hf := g.curFit
  unfold Within cur
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_ofN_small (by omega)]
  omega

theorem Good.curW {k i : Nat} (hk : k + 8 ≤ 16) (hi : i < 8) : writable C.m C.a (cur C + ofN k + ofN i) :=
  Or.inl (g.curByte hk hi)

theorem Good.curAl {k : Nat} (hk : k + 8 ≤ 16) (h8 : k % 8 = 0) : (cur C + ofN k).toNat % 8 = 0 := by
  have hf := g.curFit; have ha := g.curAl0
  unfold cur
  rw [← BitVec.ofNat_add, toNat_ofN_small (by omega)]
  omega

theorem Good.curR {k : Nat} (hk : k + 8 ≤ 16) : C.e.cpu.mem.canRead (cur C + ofN k) 8 = true :=
  Ssz.RISCV64.Bytes.canRead_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (g.curW hk hi)).1

theorem Good.curWr {k : Nat} (hk : k + 8 ≤ 16) : C.e.cpu.mem.canWrite (cur C + ofN k) 8 = true :=
  Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (g.curW hk hi)).2

theorem Good.qCur {k : Nat} (hk : k + 8 ≤ 16) (rw_ : Bool) :
    Q C (if rw_ then .write (cur C + ofN k) .double else .read (cur C + ofN k) .double) := by
  cases rw_
  · exact Footprint.ok_read _ _ fun i hi _ _ => Or.inr (g.curW hk hi)
  · exact Footprint.ok_write _ _ fun i hi _ _ => g.curW hk hi

end

end Ssz.RISCV64.ssz_decode_value
