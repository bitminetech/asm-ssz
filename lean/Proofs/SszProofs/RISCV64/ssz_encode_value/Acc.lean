import SszProofs.RISCV64.ssz_encode_value.Inv

/-! The footprint check and the permission of each kind of access of `ssz_encode_value`:
reads of `pubRead` bytes, `cursor.out`, the bytes of the encoding (write mode) and stack
words. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)

local notation "ofN" => BitVec.ofNat 64

macro "addrEq" : tactic => `(tactic| (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.reduceToNat]; omega))

/-- A backward step: `c` is `-k` (`addrEq` on a large literal makes the kernel recurse deeply). -/
theorem back (x k : Nat) {c : Addr} (hc : ofN k + c = 0#64) : ofN (x + k) + c = ofN x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, hc, BitVec.add_zero]

theorem back' {x y k : Nat} {c : Addr} (hc : ofN k + c = 0#64) (h : x = y + k) : ofN x + c = ofN y := by
  rw [h]; exact back y k hc

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

theorem Good.qRead {x : Nat} {w : Width} (h : ∀ i < w.bytes, pubRead C.m C.a (addr (x + i))) :
    Q C e m' (.read (ofN x) w) :=
  Footprint.ok_read _ _ fun i hi _ _ => Or.inl (by rw [← BitVec.ofNat_add]; exact g.rd (h i hi))

theorem Good.canR {x : Nat} {n : Nat} (h : ∀ i < n, pubRead C.m C.a (addr (x + i))) :
    e.cpu.mem.canRead (ofN x) n = true :=
  Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => g.adm.readPerm _ (by rw [← BitVec.ofNat_add]; exact g.rd (h i hi))

theorem Good.qCur (w : Bool) : Q C e m' (if w then .write (ofN C.a.cursor) .double else .read (ofN C.a.cursor) .double) := by
  have hc : ∀ i < 8, writable m' C.a (ofN C.a.cursor + ofN i) := fun i hi => g.curW (g.curByte hi)
  cases w
  · exact Footprint.ok_read _ _ fun i hi _ _ => Or.inr (hc i hi)
  · exact Footprint.ok_write _ _ fun i hi _ _ => hc i hi

theorem Good.qCurR : Q C e m' (.read (ofN C.a.cursor) .double) := g.qCur false
theorem Good.qCurW : Q C e m' (.write (ofN C.a.cursor) .double) := g.qCur true

theorem Good.canRCur : e.cpu.mem.canRead (ofN C.a.cursor) 8 = true :=
  Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => (g.adm.writePerm _ (g.curW (g.curByte hi))).1

theorem Good.canWCur : e.cpu.mem.canWrite (ofN C.a.cursor) 8 = true :=
  Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (g.adm.writePerm _ (g.curW (g.curByte hi))).2

theorem Good.curAl : (ofN C.a.cursor).toNat % 8 = 0 := by
  have := g.curFit
  obtain ⟨-, -, -, -, -, h, -⟩ := g.ref
  rw [toNat_of (by omega)]; exact h

theorem Good.outIn {i : Nat} (hi : i < encodedLength C.m C.a) :
    Within (out C.m C.a) (encodedLength C.m C.a) (ofN (out C.m C.a + i)) := by
  have := g.outLen; unfold Within; rw [toNat_of (by omega)]; omega

theorem Good.qOut (hw : writes C.m C.a = true) {i : Nat} (hi : i < encodedLength C.m C.a) :
    Q C e m' (.write (ofN (out C.m C.a + i)) .byte) :=
  Footprint.ok_write _ _ fun j hj _ _ => by
    have : j = 0 := by simp [Width.bytes] at hj; omega
    subst this
    rw [BitVec.add_zero]; exact g.outW hw (g.outIn hi)

theorem Good.qOutR (hw : writes C.m C.a = true) {i : Nat} (hi : i < encodedLength C.m C.a) :
    Q C e m' (.read (ofN (out C.m C.a + i)) .byte) :=
  Footprint.ok_read _ _ fun j hj _ _ => by
    have : j = 0 := by simp [Width.bytes] at hj; omega
    subst this
    rw [BitVec.add_zero]; exact Or.inr (g.outW hw (g.outIn hi))

theorem Good.canWOut (hw : writes C.m C.a = true) {i : Nat} (hi : i < encodedLength C.m C.a) :
    e.cpu.mem.canWrite (ofN (out C.m C.a + i)) 1 = true :=
  Ssz.RISCV64.Mem.canWrite_from _ _ _ fun j hj => by
    have : j = 0 := by omega
    subst this
    rw [BitVec.add_zero]; exact (g.adm.writePerm _ (g.outW hw (g.outIn hi))).2

theorem Good.canROut (hw : writes C.m C.a = true) {i : Nat} (hi : i < encodedLength C.m C.a) :
    e.cpu.mem.canRead (ofN (out C.m C.a + i)) 1 = true :=
  Ssz.RISCV64.Mem.canRead_from _ _ _ fun j hj => by
    have : j = 0 := by omega
    subst this
    rw [BitVec.add_zero]; exact (g.adm.writePerm _ (g.outW hw (g.outIn hi))).1

theorem Good.qStack {q : Addr} {w : Width} (b : Bool) (h : ∀ i < w.bytes, Machine.stack C.B e (q + ofN i)) :
    Q C e m' (if b then .write q w else .read q w) := by
  cases b
  · exact Footprint.ok_read _ _ fun i hi hs _ => absurd (h i hi) hs
  · exact Footprint.ok_write _ _ fun i hi hs _ => absurd (h i hi) hs

theorem Good.canRStack {q : Addr} {n : Nat} (h : ∀ i < n, Machine.stack C.B e (q + ofN i)) :
    e.cpu.mem.canRead q n = true :=
  Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => (g.adm.stackPerm _ (h i hi)).1

theorem Good.canWStack {q : Addr} {n : Nat} (h : ∀ i < n, Machine.stack C.B e (q + ofN i)) :
    e.cpu.mem.canWrite q n = true :=
  Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (g.adm.stackPerm _ (h i hi)).2

end

theorem qFetch {C : Call} {e : Env} {m' : Bytes} (a : Addr) (k : Nat) : Q C e m' (.fetch a k) :=
  Footprint.ok_fetch _ _

end Ssz.RISCV64.ssz_encode_value
