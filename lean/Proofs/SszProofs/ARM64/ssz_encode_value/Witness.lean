import SszProofs.ARM64.ssz_encode_value.Bound
import SszProofs.ARM64.ssz_child_level.Example

/-!
Non-vacuity of the ARM64 `ssz_encode_value` contract instance: one concrete entry
environment meets both the contract's entry conditions and `Admissible`.

The memory is the one of `ssz_child_level.Example` (asm-ssz text at 0x100000,
`crypto_sha256` after it, a descriptor at 0x200000 of a container (node 0 at
0x200030) with one `Boolean` field, the `Ctx` at 0x200200 with write 0, the `sha`
header at 0x200300, the container value (one byte 0) at 0x200400, the zero roots at
0x210000). The slot is the 32 bytes at 0x200518 (p = 0x200400, b = 0, form
`SSZ_FORM_PLACE`), the cursor the 16 zero bytes at 0x200680. SP = 0x20F000 with the
contract's 1728 stack bytes below it (inside the read-write data mapping).
-/

namespace Ssz.ARM64.ssz_encode_value.Witness

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Layout Ssz.Reference
open Ssz.ARM64.ssz_child_level.Example (base shaAt mem m desc ctx linked mem_m dvalid ctxFor rw_perm perms_rw
  size_eq sha_eq zero_eq node_zero n0 nodes_two)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def node : Nat := 0x200030
def slot : Nat := 0x200518
def cursor : Nat := 0x200680

def state : State :=
  ((((({ mem := mem, pc := base + BitVec.ofNat 64 3632, sp := BitVec.ofNat 64 (0x20F000 : Nat) } : State).writeReg64
    (x 0) (BitVec.ofNat 64 ctx)).writeReg64 (x 1) (BitVec.ofNat 64 node)).writeReg64 (x 2)
    (BitVec.ofNat 64 slot)).writeReg64 (x 3) (BitVec.ofNat 64 cursor)).writeReg64 (x 30)
    (BitVec.ofNat 64 (0x400000 : Nat))

def env : Env := ⟨state, base, shaAt, 1728⟩

def args : Args := ⟨ctx, node, slot, cursor, desc⟩

theorem nodeIndex_eq : nodeIndex m args = 0 := by decide +kernel

theorem slotRef_eq : slotRef m args = ⟨0x200400, 0, 0⟩ := by decide +kernel

theorem out_eq : out m args = 0 := by decide +kernel

theorem writes_eq : writes m args = false := by decide +kernel

theorem enc_eq : encodeValue (D m args) m 0 ⟨0x200400, 0, 0⟩ = .ok ⟨#[0]⟩ := by decide +kernel

theorem walk_eq : encodeWalk (D m args) m 0 ⟨0x200400, 0, 0⟩ = ⟨#[0]⟩ := by decide +kernel

theorem len_eq : encodedLength m args = 1 := by
  unfold encodedLength
  rw [nodeIndex_eq, slotRef_eq, walk_eq]
  rfl

theorem slotValid : SlotValid (D m args) m 0 ⟨0x200400, 0, 0⟩ := by
  have hn : (D m args).node? 0 = some n0 := node_zero
  refine ⟨by show 0 < (descriptorAt m desc).nodesCount; rw [nodes_two]; decide, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0]; decide
  · simp only [SlotFits, hn, Option.getD_some, Fits, n0]; decide

theorem span (p : Address) (hp : slotSpan (D m args) m 0 ⟨0x200400, 0, 0⟩ p) :
    0x200400 ≤ p.toNat ∧ p.toNat < 0x200401 := by
  have hn : (D m args).node? 0 = some n0 := node_zero
  simp only [slotSpan, hn, Option.getD_some, Ssz.Layout.Within, n0] at hp
  simpa [Ssz.Layout.formPlace] using hp

theorem levels_le : ((Builder.info (D m args) (D m args).fuel (nodeIndex m args)).map (·.levels)).getD 0 ≤
    Builder.maxLevels := by decide +kernel

theorem entry_holds : spec.entry m args := by
  have hD : (D m args).IsNodeAddr args.node := ⟨0, by show 0 < (descriptorAt m desc).nodesCount; rw [nodes_two]; decide,
    by decide +kernel⟩
  refine ⟨⟨dvalid, ctxFor⟩, hD, by decide, by unfold Fits; decide, ?_, by decide, by unfold Fits; decide,
    ?_, by unfold Ssz.Layout.Apart; decide, ?_, ?_, ?_, ?_, levels_le⟩
  · rw [nodeIndex_eq, slotRef_eq]; exact slotValid
  · unfold ApartFromShared
    rw [show args.ctx = ctx from rfl, show args.desc = desc from rfl, size_eq, sha_eq, zero_eq]
    unfold Ssz.Layout.Apart Ssz.Contract.EncodeValue.Args.cursor args cursor desc ctx
      Ssz.ARM64.ssz_child_level.Example.zero
    simp only
    omega
  · rw [nodeIndex_eq, slotRef_eq]
    intro p hp w
    have := span p hp
    unfold Ssz.Layout.Within at w
    simp only [args, cursor] at w
    omega
  · intro h; rw [writes_eq] at h; cases h
  · rw [out_eq, len_eq]; decide
  · intro h; rw [writes_eq] at h; cases h

/-- The readable and writable bytes of the witness lie in `[0x200000, 0x210820)`. -/
theorem data_range (p : Address) (hp : spec.readable m args p ∨ spec.writable m args p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with sh | sl | cu | sp
    · unfold sharedReads descriptorBytes at sh
      rw [show args.ctx = ctx from rfl, show args.desc = desc from rfl, size_eq, sha_eq, zero_eq] at sh
      unfold Ssz.Layout.Within desc ctx Ssz.ARM64.ssz_child_level.Example.zero at sh
      omega
    · unfold Ssz.Layout.Within at sl; simp only [args, slot] at sl; omega
    · unfold Ssz.Layout.Within at cu; simp only [args, cursor] at cu; omega
    · rw [nodeIndex_eq, slotRef_eq] at sp
      have := span p sp; omega
  · rcases w with c | ⟨hw, _⟩
    · unfold Ssz.Layout.Within at c; simp only [args, cursor] at c; omega
    · rw [writes_eq] at hw; cases hw

theorem image_range (p : Address) (h : image env p) : p.toNat < 0x200000 := by
  unfold image Ssz.Layout.Within at h
  have h1 : env.base.toNat = 0x100000 := rfl
  have h2 : env.sha.toNat = 0x1028F0 := rfl
  have h3 : textBytes = 10480 := rfl
  omega

theorem stack_range (p : Address) (h : stack env p) : 0x20E940 ≤ p.toNat ∧ p.toNat < 0x20F000 := by
  unfold Contract.stack at h
  have h1 : env.state.sp.toNat = 0x20F000 := rfl
  have h2 : env.stackBytes = 1728 := rfl
  omega

theorem stack_not_data (p : Address) (h : stack env p) (hp : spec.readable m args p ∨ spec.writable m args p) :
    False := by
  have s := stack_range p h
  rcases hp with r | w
  · rcases r with sh | sl | cu | sp
    · unfold sharedReads descriptorBytes at sh
      rw [show args.ctx = ctx from rfl, show args.desc = desc from rfl, size_eq, sha_eq, zero_eq] at sh
      unfold Ssz.Layout.Within desc ctx Ssz.ARM64.ssz_child_level.Example.zero at sh
      omega
    · unfold Ssz.Layout.Within at sl; simp only [args, slot] at sl; omega
    · unfold Ssz.Layout.Within at cu; simp only [args, cursor] at cu; omega
    · rw [nodeIndex_eq, slotRef_eq] at sp
      have := span p sp; omega
  · rcases w with c | ⟨hw, _⟩
    · unfold Ssz.Layout.Within at c; simp only [args, cursor] at c; omega
    · rw [writes_eq] at hw; cases hw

theorem admissible_holds : machine.admissible env m args := by
  refine
    { linked := linked, placed := by decide, running := rfl, pc := rfl, memory := mem_m,
      argRegs := ?_, argFit := by decide, spAligned := by decide, stackBytes := rfl,
      stackRoom := by decide, stackApart := ?_, dataApart := ?_,
      stackPerm := ?_, readPerm := ?_, writePerm := ?_ }
  · intro i hi
    simp only [argList, args, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro p hp
    have s := stack_range p hp
    refine ⟨fun hi => ?_, fun r => stack_not_data p hp (Or.inl r), fun w => stack_not_data p hp (Or.inr w)⟩
    have := image_range p hi; omega
  · intro p hp hi
    have := data_range p (Or.inr hp)
    have := image_range p hi
    omega
  · intro p hp
    have s := stack_range p hp
    exact rw_perm (perms_rw (by omega))
  · intro p hp
    exact (rw_perm (perms_rw (data_range p (Or.inl hp)))).1
  · intro p hp
    exact rw_perm (perms_rw (data_range p (Or.inr hp)))

/-- Non-vacuity: an environment exists that meets the entry conditions and `Admissible`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, args, entry_holds, admissible_holds⟩

end Ssz.ARM64.ssz_encode_value.Witness
