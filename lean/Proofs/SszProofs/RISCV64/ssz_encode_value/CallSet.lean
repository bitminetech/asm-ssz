import SszProofs.RISCV64.ssz_encode_value.Slot

/-! The call memory of a recursive call: `ChildSetup` from the invariant and the slot
words, and the call-site facts of `EncodeCall.encode_call` at the actual entry memory, with
the child's encoding taken at the reference memory. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Contract.L0 (slotSpan sharedReads ApartFromShared ApartFromValue)
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall CallFacts ChildOk child_walk child_slot fuelC)
open Ssz.Proofs.Reference.CallSite.EncodeCall (ChildSetup childArgs encode_call)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000

/-- The child slot's address. -/
abbrev Call.sl (C : Call) : Nat := C.spc.toNat

theorem apart_of {a n b k : Nat} (ha : a + n ≤ 2 ^ 64) (hb : b + k ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p : Crypto.Baseline.Address, Within a n p → Within b k p → False) : Apart a n b k := by
  unfold Apart
  by_contra hc
  by_cases hab : a ≤ b
  · apply h (ofN b) <;> unfold Within <;> rw [toNat_of (by omega)] <;> omega
  · apply h (ofN a) <;> unfold Within <;> rw [toNat_of (by omega)] <;> omega

theorem near32 {p q : Addr} (h : (p - q).toNat < 32) : p = q + ofN (p - q).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem u64_word {mem : Memory} {x : Nat} {v : Nat} (h : mem.read64 (ofN x) = ofN v) (hv : v < 2 ^ 64) :
    u64At (fun p => mem.read8 p) x = v := by
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ mem (fun _ => rfl), h, toNat_of hv]

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

theorem Good.slFacts : C.sl % 8 = 0 ∧ C.sl + 32 ≤ 2 ^ 64 ∧ ofN C.sl = C.spc ∧
    ∀ p : Crypto.Baseline.Address, Within C.sl 32 p → Machine.stack C.B e p := by
  have big := g.big
  have hs : C.sl = C.sp.toNat - 144 := by unfold Call.sl Call.spc; bv_omega
  refine ⟨by omega, by omega, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], fun p hp => ?_⟩
  have hk : (p - C.spc).toNat < 32 := by unfold Within at hp; unfold Call.sl Call.spc at *; bv_omega
  rw [near32 hk]; exact g.spcStack hk

/-- A parent byte that is neither on the stack nor `cursor.out` nor in the encoding keeps the entry value. -/
theorem Good.keep {W : ByteArray} {H : Nat → Prop} {mem : Memory} (I : Inv C e m' W H mem)
    {p : Crypto.Baseline.Address} (hr : readable m' C.a p) (hc : ¬Within C.a.cursor 8 p)
    (ho : writes m' C.a = true → ¬Within (out m' C.a) (encodedLength m' C.a) p) : mem.read8 p = m' p := by
  refine I.rest p (g.notStack (Or.inl hr)) hc fun ⟨hw, hin⟩ => ho (by rw [g.wrEq]; exact hw) ?_
  rw [g.outEq, g.lenEq]; exact hin

theorem Good.cbig {W : ByteArray} {H : Nat → Prop} {mem : Memory} (I : Inv C e m' W H mem) :
    out m' C.a + W.size < 2 ^ 64 := by
  have := g.outLen; have := I.le; rw [g.outEq]; omega

/-- The call memory is the child's `ChildSetup`. -/
theorem Good.setup {W : ByteArray} {H : Nat → Prop} {mem : Memory} {t : SlotRef} {j : Nat}
    (I : SlotM C W H t.p t.b (ofN t.form) e m' mem) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64)
    (hpos : 0 < encodedLength C.m C.a) :
    ChildSetup m' (fun p => mem.read8 p) C.a j t C.sl W.size := by
  obtain ⟨I, w0, w8, w16⟩ := I
  obtain ⟨sl8, slF, slE, slS⟩ := g.slFacts
  obtain ⟨⟨hdv, hctx⟩, -, -, -, -, -, cF, hcs, -, hcv, -, -, hW, -⟩ := id g.ent
  have hwo : writes m' C.a = true → ApartFromShared m' C.a.ctx C.a.desc (out m' C.a) (encodedLength m' C.a) ∧
      Apart (out m' C.a) (encodedLength m' C.a) C.a.slot 32 ∧
      Apart (out m' C.a) (encodedLength m' C.a) C.a.cursor 16 ∧
      ApartFromValue (D m' C.a) m' (nodeIndex m' C.a) (slotRef m' C.a) (out m' C.a) (encodedLength m' C.a) := hW
  unfold Fits at cF
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, sl8, by unfold Fits; omega, ?_, fun hw => ?_, ?_⟩
  · refine g.keep I (Or.inl hp) ?_ fun hw hin => ?_
    · intro hc
      rcases hp with h | h | h | h <;> unfold Within at hc
      · have := hcs.1; unfold descriptorBytes Apart Within at *; omega
      · have := hcs.2.1; unfold Apart Within at *; omega
      · have := hcs.2.2.1; unfold Apart Within at *; omega
      · have := hcs.2.2.2; unfold Apart Within at *; omega
    · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hwo hw
      unfold Within at hin
      rcases hp with h | h | h | h
      · unfold descriptorBytes Apart Within at *; omega
      · unfold Apart Within at *; omega
      · unfold Apart Within at *; omega
      · unfold Apart Within at *; omega
  · refine g.keep I (Or.inr (Or.inr (Or.inr hp))) (fun hc => hcv p hp ⟨hc.1, by have := hc.2; omega⟩)
      fun hw hin => (hwo hw).2.2.2 p hp hin
  · show (⟨u64At _ C.sl, u64At _ (C.sl + 8), u64At _ (C.sl + 16)⟩ : SlotRef) = t
    have a0 : u64At (fun p => mem.read8 p) C.sl = t.p := u64_word (x := C.sl) (by rw [slE]; simpa using w0) ht.1
    have a8 : u64At (fun p => mem.read8 p) (C.sl + 8) = t.b :=
      u64_word (x := C.sl + 8) (by rw [BitVec.ofNat_add, slE]; exact w8) ht.2.1
    have a16 : u64At (fun p => mem.read8 p) (C.sl + 16) = t.form :=
      u64_word (x := C.sl + 16) (by rw [BitVec.ofNat_add, slE]; exact w16) ht.2.2
    rw [a0, a8, a16]
  · exact apart_of (by omega) slF (by omega) (by omega) fun p h1 h2 => g.notStack (Or.inl (Or.inr (Or.inr (Or.inl h1)))) (slS p h2)
  · have := g.outLen; have := g.lenEq; have := g.outEq
    exact apart_of (by omega) slF (by omega) (by omega) fun p h1 h2 => g.notStack (Or.inr (Or.inr ⟨hw, h1⟩)) (slS p h2)
  · refine ⟨g.cbig I, ?_⟩
    rw [g.outEq, ← I.cur]

/-- The call-site facts of one recursive call whose walk state is `W`: the child's bytes `cb`
and verdict `ok`. -/
theorem Good.callFacts {W : ByteArray} {H : Nat → Prop} {mem : Memory} {t : SlotRef} {j : Nat}
    (I : SlotM C W H t.p t.b (ofN t.form) e m' mem) (ht : t.p < 2 ^ 64 ∧ t.b < 2 ^ 64 ∧ t.form < 2 ^ 64)
    (hc : ParentCall C.m C.a j t W) :
    ∃ cb ok, ChildOk (D C.m C.a) C.m j t cb ok ∧
      encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) j t W = W ++ cb ∧ W.size + cb.size ≤ encodedLength C.m C.a ∧
      Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) j + 1 ≤ levels C.m C.a ∧
      ((nodeRec (D C.m C.a) j).sszSize ≠ 0 → ok = true) ∧ (writes C.m C.a = true → ok = true) ∧
      SlotAgree C.m m' C.a.desc j t ∧
      CallFacts m' (fun p => mem.read8 p) C.a j C.sl W cb ok := by
  obtain ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, hwo⟩ := child_walk g.ref hc
  obtain ⟨hcv, hsub⟩ := child_slot g.ref hc
  have hA : SlotAgree C.m m' C.a.desc j t := g.slotAgree.sub j t hcv hsub
  have hcb' : encodeValue (descriptorAt m' C.a.desc) m' j t = Ssz.Proofs.Reference.EncodeComposes.verdict ok cb := by
    rw [encodeValue_frame_at hA.valid hA.desc hA.slot hA.span]; exact hok.1
  have hcw' : encodeWalk (descriptorAt m' C.a.desc) m' j t = cb := by
    rw [Ssz.Proofs.Reference.EncodeWalk.encodeWalk_frame hA]; exact hok.2.2.2
  have hcv' := slotValid_frame_at hA.valid hA.desc hA.slot hA.span
  have hsub' : ∀ p, slotSpan (descriptorAt m' C.a.desc) m' j t p →
      slotSpan (descriptorAt m' C.a.desc) m' (nodeIndex m' C.a) (slotRef m' C.a) p := by
    intro p hp
    have hs := g.spanEq
    unfold D at hs; rw [hs]
    rw [hA.slotSame.span] at hp; exact hsub p hp
  have hjl : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m' C.a.desc) j ≤
      Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m' C.a.desc) (nodeIndex m' C.a) := by
    have hS : DescSame (descriptorAt C.m C.a.desc) (descriptorAt m' C.a.desc) := g.same
    rw [g.idx, levelsOf_same hS, levelsOf_same hS]
    omega
  have hwo' : writes m' C.a = true → ok = true := fun h => hwo (by rw [← g.wrEq]; exact h)
  exact ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, hwo, hA,
    encode_call g.ent (g.setup I ht (Ssz.Proofs.Reference.CallSite.EncodeChild.call_len_pos g.ref hc)) hcv' hsub' hcb'
      hcw' (by rw [g.lenEq]; exact hroom) hjl hwo'⟩

end

end Ssz.RISCV64.ssz_encode_value
