import SszProofs.ARM64.ssz_encode_value.LoopH

/-!
Label 65: composite elements in place, one child call each. `CInv k`: the loop head at
736 after `k` elements, with `cursor.out` past the walk state `elemPre k` and, in write
mode, its bytes written. `comp_done` proves `JComp`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt byteAt HoldsBytes HoldsU64 SlotRef slotAt descriptorAt kindBoolean formPlace)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot EncCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk state after `k` elements in place. -/
abbrev ePre (m : Bytes) (a : Args) (E v k : Nat) : ByteArray :=
  elemPre (descriptorAt m a.desc) (cw m a) E v k ByteArray.empty

/-- The head of label 65 after `k` elements. -/
structure CInv (e : Env) (m : Bytes) (a : Args) (E c v k : Nat) (u : State) (evs : List Event) : Prop where
  at_ : At e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 4392
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (c - k)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (v + k * (nodeRec (D m a) E).memSize)
  cur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + (ePre m a E v k).size)
  out : writes m a = true → HoldsBytes (fun p => u.mem.read8 p) (out m a) (ePre m a E v k)
  len : evs.length ≤ 50 + 256 * encMeasure m a * (ePre m a E v k).size
  hk : k ≤ c

theorem ePre_succ {m : Bytes} {a : Args} {E v k : Nat} :
    ePre m a E v (k + 1) = cw m a E (elemSlot (descriptorAt m a.desc) E v k) (ePre m a E v k) := by
  unfold ePre elemPre; rw [List.range_succ, List.foldl_append]; rfl

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Bytes of the encoding before `n` at a later state: as before a child call. -/
theorem old_bytes (he : EntryK m a) (A : Adm e m a) {t u f : State} {P B F : BitVec 64} {pre : ByteArray} {cbs : Nat}
    (hm : u.mem = ((t.mem.write64 ((T0 e).sp + 0x60#64) P).write64 ((T0 e).sp + 0x68#64) B).write64
      ((T0 e).sp + 0x70#64) F)
    (hroom : pre.size + cbs ≤ encodedLength m a) (hw : writes m a = true)
    (unch : ∀ p, ¬Ssz.Layout.Within a.cursor 8 p →
        ¬(writes m a = true ∧ Ssz.Layout.Within (out m a + pre.size) cbs p) →
        ¬(Contract.stack e p ∧ p.toNat < (T0 e).sp.toNat) → f.mem.read8 p = u.mem.read8 p)
    (h : HoldsBytes (fun p => t.mem.read8 p) (out m a) pre) :
    HoldsBytes (fun p => f.mem.read8 p) (out m a) pre := by
  apply holds_congr h
  intro i hi
  have ho := out_fits he
  have hin : Ssz.Layout.Within (out m a) (encodedLength m a) (BitVec.ofNat 64 (out m a + i)) := by
    unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega
  obtain ⟨w1, w2, _, _, _⟩ := out_bytes he A hw hin
  have ns : ¬Contract.stack e (BitVec.ofNat 64 (out m a + i)) := fun hs => (A.stackApart _ hs).2.2 w1
  show f.mem.read8 _ = t.mem.read8 _
  rw [unch _ (fun hc => w2 (by unfold Ssz.Layout.Within at hc ⊢; omega))
    (fun ⟨_, hc⟩ => by unfold Ssz.Layout.Within at hc; rw [toNat_ofNat_lt (by omega)] at hc; omega)
    (fun ⟨hs, _⟩ => ns hs), ser_same he A hm ns]

theorem cur_ser (he : EntryK m a) (A : Adm e m a) {t u : State} {P B F : BitVec 64} {v : Nat}
    (hm : u.mem = ((t.mem.write64 ((T0 e).sp + 0x60#64) P).write64 ((T0 e).sp + 0x68#64) B).write64
      ((T0 e).sp + 0x70#64) F)
    (h : HoldsU64 (fun p => t.mem.read8 p) a.cursor v) : HoldsU64 (fun p => u.mem.read8 p) a.cursor v := by
  apply u64_congr h
  intro i hi
  have hf := cur_fits he
  exact ser_same he A hm (cur_not_stack A (by unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))

end

end Ssz.ARM64.ssz_encode_value
