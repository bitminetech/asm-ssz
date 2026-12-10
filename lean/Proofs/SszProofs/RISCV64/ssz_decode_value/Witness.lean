import SszProofs.RISCV64.ssz_decode_value.Main
import SszProofs.RISCV64.ssz_level_root.Witness
import SszProofs.Reference.ZeroTable

/-! Non-vacuity of the RISC-V `ssz_decode_value` contract: one concrete entry meets the
contract entry and the admissible entry of the machine of `ssz_decode_value.equal`.

Placement in the data window of `Board.lean` (base B = 0x80100000): a descriptor of one
`Boolean` node at B (120 bytes), the `Ctx` at B + 0x200 (nodes B + 0x30, fields B + 0x78,
`write` 0 so the call measures, `end` B + 0x601, sha B + 0x300, zero B + 0x10000), the slot at
B + 0x280 (`SSZ_FORM_PLACE`, `p` and `b` at B + 0x400, scope 1), the `sha` ByteList header at
B + 0x300, the cursor at B + 0x500 (`pos` B + 0x600, `next` B + 0x700), the one encoded byte at
B + 0x600, the 65 true zero roots (`ZeroTableBytes.bits`) at B + 0x10000. -/

namespace Ssz.RISCV64.ssz_decode_value.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.DecodeValue
open Ssz.Contract.L0
open Ssz.RISCV64.Example (env dataLo dataHi wordData InData byteOf read8_data)
open Ssz.RISCV64.MerkleWitness (admissibleBig)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def B : Nat := 0x80100000
def desc : Nat := B
def ctx : Nat := B + 0x200
def slot : Nat := B + 0x280
def cursor : Nat := B + 0x500
def zero : Nat := B + 0x10000
def node : Nat := B + 0x30

/-- The descriptor, the `Ctx`, the slot, the `sha` header and the cursor, as u64 words. -/
def words : List (Nat × Nat) :=
  [(B, 120), (B + 8, 48), (B + 16, 1), (B + 24, 120),
   (B + 0x30, 2), (B + 0x48, 1), (B + 0x50, 1), (B + 0x58, 1), (B + 0x60, 1), (B + 0x68, 1), (B + 0x70, 328),
   (B + 0x200, B + 0x30), (B + 0x208, B + 0x78), (B + 0x218, B + 0x601), (B + 0x220, B + 0x300),
   (B + 0x228, B + 0x10000),
   (B + 0x280, B + 0x400), (B + 0x288, B + 0x400), (B + 0x298, 1),
   (B + 0x300, 88), (B + 0x308, 24), (B + 0x310, 64),
   (B + 0x500, B + 0x600), (B + 0x508, B + 0x700)]

/-- The data bytes: the zero table at `zero`, the words elsewhere (the encoded byte is 0). -/
def dataF (q : Nat) : BitVec 8 :=
  if zero ≤ q ∧ q < zero + 2080 then Ssz.Reference.ZeroTableBytes.bits[q - zero]?.getD 0 else wordData words q

def a0 : Args := ⟨ctx, node, slot, cursor, desc, 0⟩

def e0 : Machine.Env := env Image.ssz_decode_value (args a0) dataF

def m0 : Machine.Bytes := fun p => e0.cpu.mem.read8 p

/-- A memory that equals `m0` and evaluates fast on the data window. -/
def mW : Machine.Bytes := fun p =>
  if dataLo ≤ p.toNat ∧ p.toNat < dataHi then dataF p.toNat else byteOf dataF p

theorem m0_eq : m0 = mW := by
  funext p
  unfold m0 mW
  split
  · next h => exact read8_data _ h
  · rfl

theorem zeroTable : ZeroTable mW zero := by
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bits mW zero (by unfold Fits zero B; omega)
  intro i hi
  have v : (Ssz.Layout.addr (zero + i)).toNat = zero + i := by
    simp only [Ssz.Layout.addr, BitVec.toNat_ofNat]; unfold zero B; omega
  have hl : i < Ssz.Reference.ZeroTableBytes.bits.length := by
    rw [Ssz.Proofs.Reference.ZeroTable.bits_length]; exact hi
  unfold mW dataF
  rw [v, if_pos (by unfold dataLo dataHi zero B; omega), if_pos (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hl]
  rfl

def n0 : TypeNode := ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩
def i0 : Builder.Info := ⟨1, 1, 1, 1, 1, 72, 1, []⟩

theorem nodes_one : (descriptorAt mW desc).nodesCount = 1 := by decide +kernel
theorem node_zero : (descriptorAt mW desc).node? 0 = some n0 := by decide +kernel

theorem node_only (i : Nat) (n : TypeNode) (hn : (descriptorAt mW desc).node? i = some n) : n = n0 := by
  have hi : i < 1 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_one] at h; exact h
    · cases hn
  have : i = 0 := by omega
  subst this
  rw [node_zero] at hn; cases hn; rfl

theorem info_zero : Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 0 = some i0 := by
  decide +kernel

theorem size_eq : (descriptorAt mW desc).size = 120 := by decide +kernel

theorem dvalid : DescriptorValid mW desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_one] at hi
    have : i = 0 := by omega
    subst this
    exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
      rfl, fun h => by revert h; decide, fun h => by revert h; decide,
      fun h => absurd h (by decide), fun _ => by decide, fun h _ => absurd h (by decide)⟩
  · exact ⟨i0, info_zero, by decide⟩
  · have hs : (descriptorAt mW desc).rootDesc.isSome = true := by decide +kernel
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d, hd, by
      have : (descriptorAt mW desc).rootDesc.map (fun d => decide (d.wellFormed = .ok ())) = some true := by
        decide +kernel
      rw [hd] at this
      simpa using this⟩
  · refine ⟨?_, ?_⟩
    · intro i _ n hn hk
      have e := node_only i n hn; subst e; revert hk; decide
    · intro i n hn hk
      have e := node_only i n hn; subst e; revert hk; decide

theorem zero_eq : ctxZero mW ctx = zero := by decide +kernel
theorem sha_eq : ctxSha mW ctx = B + 0x300 := by decide +kernel

theorem ctxFor : CtxFor mW ctx desc := by
  refine ⟨by decide, by unfold Fits ctx B; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits B; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

theorem nodeIndex_eq : nodeIndex mW a0 = 0 := by decide +kernel
theorem slotRef_eq : slotRef mW a0 = ⟨B + 0x400, B + 0x400, 0⟩ := by decide +kernel
theorem pos_eq : pos mW a0 = B + 0x600 := by decide +kernel
theorem next_eq : next mW a0 = B + 0x700 := by decide +kernel
theorem end_eq : endAddr mW a0 = B + 0x601 := by decide +kernel
theorem writes_false : writes mW a0 = false := by decide +kernel
theorem size_ne : (nodeOf mW a0).sszSize ≠ 0 := by decide +kernel

theorem desc_ok : ∃ d, (D mW a0).descOf (nodeIndex mW a0) = some d ∧ d.wellFormed = .ok () := by
  have hs : ((D mW a0).descOf (nodeIndex mW a0)).isSome = true := by decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨d, hd, ?_⟩
  have : ((D mW a0).descOf (nodeIndex mW a0)).map (fun d => decide (d.wellFormed = .ok ())) = some true := by
    decide +kernel
  rw [hd] at this
  simpa using this

theorem entryW : entry mW a0 := by
  have hn : (D mW a0).node? 0 = some n0 := node_zero
  refine ⟨⟨dvalid, ctxFor⟩, ⟨0, by show 0 < (descriptorAt mW desc).nodesCount; rw [nodes_one]; decide,
    by decide +kernel⟩, by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, desc_ok, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_⟩
  · rw [pos_eq, end_eq]; unfold B; decide
  · rw [pos_eq, end_eq]; unfold Fits B; decide
  · left; rw [slotRef_eq]; rfl
  · show Apart cursor 16 desc (descriptorAt mW desc).size ∧ Apart cursor 16 ctx 64 ∧
      Apart cursor 16 (ctxSha mW ctx) 88 ∧ Apart cursor 16 (ctxZero mW ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Apart cursor desc ctx zero B; decide
  · show Apart cursor 16 slot 32
    unfold Apart cursor slot B; decide
  · right
    show Apart cursor 16 (pos mW a0) (endAddr mW a0 - pos mW a0)
    rw [pos_eq, end_eq]; unfold Apart cursor B; decide
  · intro _ h; exact absurd h size_ne
  · exact (writeRegion_iff _ _).mpr (fun h => by rw [writes_false] at h; cases h)
  · rw [end_eq]; unfold B; decide
  · exact (writeOk_iff _ _).mpr (fun h => by rw [writes_false] at h; cases h)
  · exact (measureOk_iff _ _).mpr (fun _ h => absurd h size_ne)
  · exact (writeAligned_iff _ _).mpr (fun h => by rw [writes_false] at h; cases h)
  · intro _ h; exact absurd h size_ne
  · show desc + (descriptorAt mW desc).size < 2 ^ 64
    rw [size_eq]; unfold desc B; decide

private theorem sharedRange (m : Crypto.Baseline.Memory) (p : Crypto.Baseline.Address)
    (hd : (descriptorAt m desc).size = 120)
    (hs : ctxSha m ctx = B + 0x300)
    (hz : ctxZero m ctx = zero)
    (h : sharedReads m ctx desc p) : B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  change Within desc (descriptorAt m desc).size p ∨ Within ctx 64 p ∨
    Within (ctxSha m ctx) 88 p ∨ Within (ctxZero m ctx) (65 * 32) p at h
  rw [hd, hs, hz] at h
  change
    (B ≤ p.toNat ∧ p.toNat < B + 120) ∨
    (B + 0x200 ≤ p.toNat ∧ p.toNat < B + 0x200 + 64) ∨
    (B + 0x300 ≤ p.toNat ∧ p.toNat < B + 0x300 + 88) ∨
    (B + 0x10000 ≤ p.toNat ∧ p.toNat < B + 0x10000 + 65 * 32) at h
  change B ≤ p.toNat ∧ p.toNat < B + 0x10000 + 2080
  omega

/-- The readable and writable bytes lie in `[B, zero + 2080)`. -/
theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  rcases hp with r | w
  · rcases r with sh | sl | cu | en
    · exact sharedRange mW p size_eq sha_eq zero_eq sh
    · simp only [Within, a0, slot] at sl; unfold zero; omega
    · simp only [Within, a0, cursor] at cu; unfold zero B at *; omega
    · simp only [Within] at en
      rw [pos_eq, end_eq] at en
      unfold zero B at *; omega
  · rcases w with w | ⟨h, -⟩
    · simp only [Within, a0, cursor] at w; unfold zero B at *; omega
    · rw [writes_false] at h; cases h

theorem adm0 : machine.admissible e0 m0 a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 m0
  exact admissibleBig _ _ _ (by unfold bound; decide) (by decide)
    (fun x hx => by
      simp only [args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (fun p hp => by
      have hp' : readable mW a0 p ∨ writable mW a0 p := by rw [← m0_eq]; exact hp
      have := data_range p hp'
      unfold dataLo dataHi; unfold zero B at this
      omega)

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_decode_value.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m0, a0, by rw [m0_eq]; exact entryW, adm0⟩

end Ssz.RISCV64.ssz_decode_value.Witness
