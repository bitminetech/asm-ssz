import SszProofs.RISCV64.ssz_encode_value.Base
import SszProofs.RISCV64.ssz_child_level.Facts

/-! The memory of a call of `ssz_encode_value` between ENTER and LEAVE.

`Inv C e m' W H mem`: the frame slots hold the entry's saved registers, `cursor.out` is the
first `out` plus the size of the walk state `W`, in write mode every byte of `W` outside
the holes `H` is in memory at `out`, and every byte outside the stack region, `cursor.out`
and (in write mode) the encoding's region is the entry's. A hole is a byte that the walk
state names but the code has not written yet: a 4-byte offset entry before its patch, or a
byte of `COPY_OUT` before its store. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame
open Ssz.Contract.L0 (slotSpan)

local notation "ofN" => BitVec.ofNat 64

structure InvE (C : Call) (e : Env) (m' : Bytes) (W : ByteArray) (H : Nat → Prop) (mem : Memory) : Prop where
  fr : ∀ k < 11, mem.read64 (slot C.sp k) = e.cpu.reg (savedReg k)
  le : W.size ≤ encodedLength C.m C.a
  cur : u64At (fun p => mem.read8 p) C.a.cursor = out C.m C.a + W.size
  ob : writes C.m C.a = true → ∀ i (h : i < W.size), ¬H i → byteAt (fun p => mem.read8 p) (out C.m C.a + i) = W[i]
  rest : ∀ p, ¬Machine.stack C.B e p → ¬Within C.a.cursor 8 p → ¬(writes C.m C.a = true ∧ Within (out C.m C.a) (encodedLength C.m C.a) p) →
    mem.read8 p = m' p

/-- `InvE` with the word at the call's `sp + 40` holding the entry's `cursor.out`: the
refusal path (label 280) restores `cursor.out` from it. -/
structure Inv (C : Call) (e : Env) (m' : Bytes) (W : ByteArray) (H : Nat → Prop) (mem : Memory) : Prop
    extends InvE C e m' W H mem where
  loc : mem.read64 (C.spc + ofN 40) = ofN (out C.m C.a)

theorem read64_of {mem : Memory} {m : Bytes} {x : Nat}
    (h : ∀ i < 8, mem.read8 (addr (x + i)) = m (addr (x + i))) : mem.read64 (ofN x) = ofN (u64At m x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← Ssz.RISCV64.ContractBridge.u64At_read64 (fun p => mem.read8 p) mem (fun _ => rfl) x,
    u64At_same (m := m) (m' := fun p => mem.read8 p) (fun i hi => h i hi),
    Nat.mod_eq_of_lt (ssz_child_level.u64_lt m x)]

theorem toNat_of {x : Nat} (h : x < 2 ^ 64) : (ofN x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

/-! ## Facts of the entry -/

theorem Good.outLen : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := g.ref
  exact h

theorem Good.notStack {p : Crypto.Baseline.Address} (h : readable m' C.a p ∨ writable m' C.a p) :
    ¬Machine.stack C.B e p := fun hs => by
  have := g.adm.stackApart p hs
  rcases h with h | h
  · exact this.2.1 h
  · exact this.2.2 h

/-- The cursor's eight bytes are writable at the actual entry. -/
theorem Good.curW {p : Crypto.Baseline.Address} (h : Within C.a.cursor 8 p) : writable m' C.a p := Or.inl h

/-- A byte of the encoding's region is writable in write mode. -/
theorem Good.outW {p : Crypto.Baseline.Address} (hw : writes C.m C.a = true) (h : Within (out C.m C.a) (encodedLength C.m C.a) p) :
    writable m' C.a p := Or.inr ⟨by rw [g.wrEq]; exact hw, by rw [g.outEq, g.lenEq]; exact h⟩

/-- A byte of `pubRead` other than `cursor.out` lies apart from `cursor.out` and the encoding. -/
theorem Good.pubApart {p : Crypto.Baseline.Address} (h : pubRead C.m C.a p) (hc : ¬Within C.a.cursor 8 p) :
    ¬(writes C.m C.a = true ∧ Within (out C.m C.a) (encodedLength C.m C.a) p) := by
  rintro ⟨hw, ho⟩
  have hw' : writes m' C.a = true := by rw [g.wrEq]; exact hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := g.ent
  obtain ⟨a1, a2, a3, a4⟩ := hW hw'
  rw [g.outEq, g.lenEq] at a1 a2 a3 a4
  unfold Within at ho
  rcases h with h | h | h | h | h
  · have := a1.1; unfold descriptorBytes Apart Within at *
    have hs := g.same.size; unfold D at hs; rw [hs] at this; omega
  · have := a1.2.1; unfold Apart Within at *; omega
  · unfold Apart Within at *; omega
  · exact hc h
  · rw [← g.spanEq] at h
    exact a4 p h ho

/-! ## Reads -/

variable {W : ByteArray} {H : Nat → Prop} {mem : Memory}

/-- A byte of `pubRead` other than `cursor.out` is the reference's. -/
theorem InvE.pub (I : InvE C e m' W H mem) {p : Crypto.Baseline.Address} (h : pubRead C.m C.a p)
    (hc : ¬Within C.a.cursor 8 p) : mem.read8 p = C.m p := by
  rw [I.rest p (g.notStack (Or.inl (g.rd h))) hc (g.pubApart h hc), g.agree p h]

/-- A u64 of `pubRead` other than `cursor.out`. -/
theorem InvE.pub64 (I : InvE C e m' W H mem) {x : Nat}
    (h : ∀ i < 8, pubRead C.m C.a (addr (x + i)) ∧ ¬Within C.a.cursor 8 (addr (x + i))) :
    mem.read64 (ofN x) = ofN (u64At C.m x) :=
  read64_of fun i hi => I.pub g (h i hi).1 (h i hi).2

/-- `cursor.out`. -/
theorem InvE.cur64 (I : InvE C e m' W H mem) : mem.read64 (ofN C.a.cursor) = ofN (out C.m C.a + W.size) := by
  apply BitVec.eq_of_toNat_eq
  rw [← Ssz.RISCV64.ContractBridge.u64At_read64 (fun p => mem.read8 p) mem (fun _ => rfl), I.cur,
    toNat_of (by have := g.outLen; have := I.le; omega)]
end


/-! ## Stores -/

theorem near_eq {p q : Addr} (h : (p - q).toNat < 8) : p = q + ofN (p - q).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem u64_write64 (mem : Memory) (x : Nat) (v : Addr) (hx : x + 8 ≤ 2 ^ 64) :
    u64At (fun p => (mem.write64 (ofN x) v).read8 p) x = v.toNat := by
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ (mem.write64 (ofN x) v) (fun _ => rfl),
    Ssz.RISCV64.Bytes.read64_write64]

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop} {mem : Memory}
include g

theorem Good.stackSlot {k : Nat} (hk : k < 11) {i : Nat} (hi : i < 8) :
    Machine.stack C.B e (slot C.sp k + ofN i) := by
  have hB := g.hB
  have big := g.adm.stackRAM
  unfold Machine.stack slot; rw [g.sp] at *
  generalize C.sp = sp at *; bv_omega

theorem Good.big : 144 ≤ C.sp.toNat ∧ C.sp.toNat % 16 = 0 := by
  have h1 := g.adm.stackRAM; have h2 := g.adm.spAligned; have := g.hB
  rw [g.sp] at h1 h2; exact ⟨by omega, h2⟩

theorem Good.spcAl {o : Nat} (ho : o % 8 = 0) : (C.spc + ofN o).toNat % 8 = 0 := by
  have big := g.big
  unfold Call.spc; generalize C.sp = sp at *; bv_omega

theorem Good.stackLoc {i : Nat} (hi : i < 8) : Machine.stack C.B e (C.spc + ofN 40 + ofN i) := by
  have hB := g.hB
  have big := g.big
  unfold Machine.stack Call.spc; rw [g.sp] at *
  generalize C.sp = sp at *; bv_omega

/-- A store of 8 stack bytes outside the saved-register slots. -/
theorem InvE.stStack (I : InvE C e m' W H mem) {q v : Addr} (hs : ∀ i < 8, Machine.stack C.B e (q + ofN i))
    (hf : ∀ k < 11, ∀ i < 8, 8 ≤ (slot C.sp k + ofN i - q).toNat) : InvE C e m' W H (mem.write64 q v) := by
  have away : ∀ p, ¬Machine.stack C.B e p → (mem.write64 q v).read8 p = mem.read8 p := by
    intro p hp
    apply Ssz.RISCV64.Bytes.read8_write64_outside
    by_contra hc
    apply hp; rw [near_eq (by omega : (p - q).toNat < 8)]; exact hs _ (by omega)
  refine ⟨fun k hk => ?_, I.le, ?_, ?_, fun p h1 h2 h3 => by rw [away p h1]; exact I.rest p h1 h2 h3⟩
  · rw [← I.fr k hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    exact Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (hf k hk i hi)
  · rw [← I.cur]
    unfold u64At
    apply Ssz.Proofs.Reference.Frame.readLE_same
    intro i hi
    exact away _ (g.notStack (Or.inr (g.curW (by
      have := g.ref.2.2.2.2.2.2.1; unfold Fits at this; unfold Within addr
      rw [toNat_of (by omega)]; omega))))
  · intro hw i hi hh
    rw [← I.ob hw i hi hh]
    show (⟨(mem.write64 q v).read8 _⟩ : UInt8) = ⟨mem.read8 _⟩
    rw [away _ (g.notStack (Or.inr (g.outW hw (by
      have := g.outLen; have := I.le; unfold Within addr; rw [toNat_of (by omega)]; omega))))]

/-- A store of 8 stack bytes outside the saved-register slots and the saved `cursor.out`. -/
theorem Inv.stStack (I : Inv C e m' W H mem) {q v : Addr} (hs : ∀ i < 8, Machine.stack C.B e (q + ofN i))
    (hf : ∀ k < 11, ∀ i < 8, 8 ≤ (slot C.sp k + ofN i - q).toNat)
    (hl : ∀ i < 8, 8 ≤ (C.spc + ofN 40 + ofN i - q).toNat) : Inv C e m' W H (mem.write64 q v) :=
  ⟨I.toInvE.stStack g hs hf, by
    rw [← I.loc]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    exact Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (hl i hi)⟩

/-- The store of `cursor.out` at `sp + 40` that follows ENTER. -/
theorem InvE.setLoc (I : InvE C e m' W H mem) :
    Inv C e m' W H (mem.write64 (C.spc + ofN 40) (ofN (out C.m C.a))) := by
  have big := g.big
  refine ⟨I.stStack g (fun i hi => g.stackLoc hi) (fun k hk i hi => ?_), Ssz.RISCV64.Bytes.read64_write64 _ _ _⟩
  unfold slot Call.spc; generalize C.sp = sp at *; bv_omega

end


theorem far {X : Addr → Prop} {q p : Addr} (h : ∀ i < 8, X (q + ofN i)) (hp : ¬X p) : 8 ≤ (p - q).toNat := by
  by_contra hc
  apply hp; rw [near_eq (by omega : (p - q).toNat < 8)]; exact h _ (by omega)

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop} {mem : Memory}
include g

theorem Good.curFit : C.a.cursor + 16 ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := g.ref; exact h

theorem Good.curByte {i : Nat} (hi : i < 8) : Within C.a.cursor 8 (ofN C.a.cursor + ofN i) := by
  have := g.curFit
  unfold Within; rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem Good.outCur (hw : writes C.m C.a = true) {p : Crypto.Baseline.Address}
    (h : Within (out C.m C.a) (encodedLength C.m C.a) p) : ¬Within C.a.cursor 8 p := by
  have hw' : writes m' C.a = true := by rw [g.wrEq]; exact hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := g.ent
  obtain ⟨-, -, a3, -⟩ := hW hw'
  rw [g.outEq, g.lenEq] at a3
  unfold Apart Within at *; omega

theorem Good.outByte {W : ByteArray} {i : Nat} (hi : i < W.size) (hle : W.size ≤ encodedLength C.m C.a) :
    Within (out C.m C.a) (encodedLength C.m C.a) (addr (out C.m C.a + i)) := by
  have := g.outLen; unfold Within addr; rw [toNat_of (by omega)]; omega

/-- The store of `cursor.out` after the walk state grew from `W` to `W'`. -/
theorem Inv.stCur (I : Inv C e m' W H mem) {W' : ByteArray} {H' : Nat → Prop}
    (hle : W'.size ≤ encodedLength C.m C.a)
    (hob : ∀ i (h : i < W'.size), ¬H' i → ∃ h' : i < W.size, ¬H i ∧ W'[i] = W[i]) :
    Inv C e m' W' H' (mem.write64 (ofN C.a.cursor) (ofN (out C.m C.a + W'.size))) := by
  have cb := fun i (hi : i < 8) => g.curByte hi
  have ns : ∀ i < 8, ¬Machine.stack C.B e (ofN C.a.cursor + ofN i) := fun i hi =>
    g.notStack (Or.inr (g.curW (cb i hi)))
  refine ⟨⟨fun k hk => ?_, hle, ?_, ?_, fun p h1 h2 h3 => ?_⟩, ?_⟩
  · rw [← I.fr k hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    apply Ssz.RISCV64.Bytes.read8_write64_outside
    exact far (X := fun p => ¬Machine.stack C.B e p) ns (fun h => h (g.stackSlot hk hi))
  · rw [u64_write64 _ _ _ (by have := g.curFit; omega), toNat_of (by have := g.outLen; omega)]
  · intro hw i hi hh
    obtain ⟨hi', hh', he⟩ := hob i hi hh
    rw [he, ← I.ob hw i hi' hh']
    show (⟨(mem.write64 _ _).read8 _⟩ : UInt8) = ⟨mem.read8 _⟩
    rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (far (X := fun p => Within C.a.cursor 8 p) cb
      (g.outCur hw (g.outByte hi' I.le)))]
  · rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (far (X := fun p => Within C.a.cursor 8 p) cb h2)]
    exact I.rest p h1 h2 h3
  · rw [← I.loc]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    apply Ssz.RISCV64.Bytes.read8_write64_outside
    exact far (X := fun p => ¬Machine.stack C.B e p) ns (fun h => h (g.stackLoc hi))

/-- A byte store of the walk state at `out + i` (write mode). -/
theorem Inv.stOut (I : Inv C e m' W H mem) (hw : writes C.m C.a = true) {i : Nat} (hi : i < W.size) :
    Inv C e m' W (fun j => H j ∧ j ≠ i) (mem.write8 (ofN (out C.m C.a + i)) (W[i]).toBitVec) := by
  have ob := g.outByte hi I.le
  have nsO : ¬Machine.stack C.B e (ofN (out C.m C.a + i)) := g.notStack (Or.inr (g.outW hw ob))
  have ncO := g.outCur hw ob
  refine ⟨⟨fun k hk => ?_, I.le, ?_, ?_, fun p h1 h2 h3 => ?_⟩, ?_⟩
  · rw [← I.fr k hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro j hj
    rw [Crypto.ARM64.Imported.read8_write8, if_neg (fun h => nsO (by rw [← h]; exact g.stackSlot hk hj))]
  · rw [← I.cur]
    unfold u64At
    apply Ssz.Proofs.Reference.Frame.readLE_same
    intro j hj
    show (mem.write8 _ _).read8 _ = _
    rw [Crypto.ARM64.Imported.read8_write8, if_neg]
    intro h
    apply ncO; show Within C.a.cursor 8 (ofN (out C.m C.a + i)); rw [← h]; unfold Within addr; have := g.curFit; rw [toNat_of (by omega)]; omega
  · intro hw' j hj hh
    show (⟨(mem.write8 _ _).read8 _⟩ : UInt8) = _
    rw [Crypto.ARM64.Imported.read8_write8]
    by_cases e : j = i
    · subst e; rw [if_pos rfl]
    · rw [if_neg, ← I.ob hw j hj (fun h => hh ⟨h, e⟩)]; rfl
      intro h
      have := congrArg BitVec.toNat h
      have := g.outLen; have := I.le
      unfold addr at this; rw [toNat_of (by omega), toNat_of (by omega)] at *; omega
  · rw [Crypto.ARM64.Imported.read8_write8, if_neg (fun h => h3 ⟨hw, by rw [h]; exact ob⟩)]
    exact I.rest p h1 h2 h3
  · rw [← I.loc]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro j hj
    rw [Crypto.ARM64.Imported.read8_write8, if_neg (fun h => nsO (by rw [← h]; exact g.stackLoc hj))]

end


section
variable {C : Call} {e : Env} {m' : Bytes} {W : ByteArray} {H : Nat → Prop} {mem : Memory}

/-- More holes. -/
theorem Inv.holes (I : Inv C e m' W H mem) {H2 : Nat → Prop} (h : ∀ i, H i → H2 i) : Inv C e m' W H2 mem :=
  { I with ob := fun hw i hi hh => I.ob hw i hi (fun h1 => hh (h i h1)) }

/-- In measure mode the holes do not matter. -/
theorem Inv.measure (I : Inv C e m' W H mem) (hw : writes C.m C.a = false) (H2 : Nat → Prop) :
    Inv C e m' W H2 mem :=
  { I with ob := fun hw' => by rw [hw] at hw'; cases hw' }

end

end Ssz.RISCV64.ssz_encode_value
