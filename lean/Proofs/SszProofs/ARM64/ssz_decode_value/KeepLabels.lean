import SszProofs.ARM64.ssz_decode_value.LeafA5
import SszProofs.ARM64.ssz_decode_value.KeepStep

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Contract.DecodeValue
open Ssz.Reference (DState decStep decFinish)
open Ssz.Layout (byteAt)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt FieldsAt)
open Ssz.ARM64.ssz_value_level (pev)

section
variable (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)
def J5276K : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 16 → u.pc = e.base + BitVec.ofNat 64 6524 →
    u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p →
    u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b →
    u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) →
    u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind →
    CurAt m a u (st0 m a) → KeepsUnstored m a u (st0 m a) → DoneKeeping e m a stB

def J20K : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 6720 →
    (slotRef m a).form = Ssz.Layout.formPlace → (nd m a).sszSize ≠ 0 →
    (nd m a).kind = Ssz.Layout.kindVector →
    PartRegs m a u (slotRef m a).p (slotRef m a).b →
    u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize → CurAt m a u (st0 m a) → KeepsUnstored m a u (st0 m a) → DoneKeeping e m a stB

def J30K : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 32 → u.pc = e.base + BitVec.ofNat 64 6820 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    PartRegs m a u r b → CurAt m a u stp → KeepsUnstored m a u stp → DoneKeeping e m a stB

def J31K : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 48 → u.pc = e.base + BitVec.ofNat 64 6904 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ Ssz.Layout.kindContainer →
    PartRegs m a u r b → CurAt m a u stp → KeepsUnstored m a u stp → DoneKeeping e m a stB

def J50K : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 7764 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ Ssz.Layout.kindContainer → (nd m a).kind ≠ Ssz.Layout.kindByteList →
    (nd m a).kind ≠ Ssz.Layout.kindBitList →
    PartRegs m a u r b → CurAt m a u stp → KeepsUnstored m a u stp → DoneKeeping e m a stB

def J40K : Prop :=
  ∀ u evs v stf, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 7276 →
    FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf →
    u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v →
    u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) →
    CurAt m a u stf → KeepsUnstored m a u stf → DoneKeeping e m a stB

def J288K : Prop :=
  ∀ u evs st, Core e m a u evs → evs.length + 32 ≤ stB m a → u.pc = e.base + BitVec.ofNat 64 8300 →
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st) →
    CurAt m a u st → KeepsUnstored m a u st → DoneKeeping e m a stB

def JLeafK : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 64 → u.pc = e.base + BitVec.ofNat 64 6584 →
    (slotRef m a).form = Ssz.Layout.formPlace → (nd m a).sszSize ≠ 0 →
    (nd m a).kind ≠ Ssz.Layout.kindContainer → (nd m a).kind ≠ Ssz.Layout.kindVector →
    PartRegs m a u (slotRef m a).p (slotRef m a).b →
    u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize → CurAt m a u (st0 m a) → KeepsUnstored m a u (st0 m a) → DoneKeeping e m a stB

def JLeaf2K : Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 96 → u.pc = e.base + BitVec.ofNat 64 6616 →
    (slotRef m a).form = Ssz.Layout.formPlace → (nd m a).sszSize ≠ 0 →
    (nd m a).kind ≠ Ssz.Layout.kindContainer → (nd m a).kind ≠ Ssz.Layout.kindVector →
    scope m a = (nd m a).sszSize → pos m a + (nd m a).sszSize ≤ endAddr m a →
    PartRegs m a u (slotRef m a).p (slotRef m a).b →
    u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize) →
    CurAt m a u (st0 m a) → KeepsUnstored m a u (st0 m a) → DoneKeeping e m a stB

def JBitsK : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 70 → u.pc = e.base + BitVec.ofNat 64 7048 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind = Ssz.Layout.kindBitList → PartRegs m a u r b → CurAt m a u stp → KeepsUnstored m a u stp → DoneKeeping e m a stB

def JDelimK : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 90 → u.pc = e.base + BitVec.ofNat 64 7108 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind = Ssz.Layout.kindBitList → PartRegs m a u r b → CurAt m a u stp → KeepsUnstored m a u stp →
    stp.pos + scope m a ≤ endAddr m a → scope m a ≠ 0 →
    (byteAt m (stp.pos + scope m a - 1)).toNat ≠ 0 →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 stp.pos →
    u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (stp.pos + scope m a) →
    u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (byteAt m (stp.pos + scope m a - 1)).toNat → DoneKeeping e m a stB
end

/-- Convert the ordinary refusal proof using the reference error to rule out success. -/
theorem keep_of_error {e : Env} {m : Bytes} {a : Args} {stB : Bytes → Args → Nat} {c : Nat}
    (hw : wv m a = .error c) (d : Done e m a stB) : DoneKeeping e m a stB := by
  rcases d with ⟨u, evs, st, accepted⟩ | rejected
  · have clash := accepted.walk
    rw [hw] at clash
    cases clash
  · exact Or.inr rejected

section
variable {e : Env} {m : Bytes} {a : Args} {stB : Bytes → Args → Nat} {u : State} {evs : List Event}

/-- Admissible refusal exits retain their original exact event and final-state guarantees. -/
theorem done_err_keeping {o c : Nat} (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (hr : (o, c) ∈ refusals)
    (hw : wv m a = .error c) (hl : evs.length + 18 ≤ stB m a) : DoneKeeping e m a stB :=
  keep_of_error hw (done_err A core pc hr hw hl)

end
end Ssz.ARM64.ssz_decode_value
