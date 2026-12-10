import SszProofs.RISCV64.MerkleRecBase
import SszProofs.RISCV64.ssz_child_level.Example
import SszReference.Contract.ssz_level_root

/-! Non-vacuity of the RISC-V `ssz_level_root` contract: one concrete entry meets the
contract entry and the admissible entry of the machine of `ssz_level_root.equal`
(`MerkleRec.Root.machine` at `recursiveStack .riscv64`).

Placement as in `ssz_child_level.Example` (base B = 0x80100000: descriptor of a container
with one `Boolean` field at B, `Ctx` at B + 0x200, `sha` header at B + 0x300, the value at
B + 0x400, `level` at B + 0x500, the 65 zero roots at B + 0x10000), plus the work area at
B + 0x800 with size word 512 and `out` at B + 0xa00.

- `admissibleBig`: the entry environment of `Board.lean` meets the general RISC-V entry for a
  stack bound up to 0x2000 (`Board.admissible` stops at 0x1000; the recursive bound is 4992).
- `ssz_subtree_root.Witness` and `ssz_level_leaf.Witness` reuse the memory. -/

namespace Ssz.RISCV64.MerkleWitness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0
open Ssz.Reference
open Ssz.RISCV64 (Routine routineBase)
open Ssz.RISCV64.Example (env dataLo dataHi wordData InData byteOf read8_data spVal env_sp env_ra env_reg
  data_rw not_image_data placed imageRead view board_regs gOf)
open Ssz.RISCV64.SailRun (imageSpan)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Entry environments with a larger stack bound -/

theorem stack_big {bound : Nat} (hb : bound ≤ 0x2000) (r : Routine) (args : List Nat) (data : Nat → BitVec 8)
    {p : Addr} (h : Machine.stack bound (env r args data) p) :
    dataHi - 0x2000 ≤ p.toNat ∧ p.toNat < dataHi := by
  unfold Machine.stack at h
  rw [env_sp] at h
  unfold spVal dataHi at *
  bv_omega

/-- `Board.admissible` for a stack bound up to 0x2000: the readable and writable bytes lie in
the data window below its top 0x2000 bytes. -/
theorem admissibleBig (r : Routine) (args : List Nat) (data : Nat → BitVec 8) {bound : Nat}
    {readable writable : Machine.Address → Prop}
    (hb : bound ≤ 0x2000) (hlen : args.length ≤ 8) (hfit : ∀ x ∈ args, x < 2 ^ 64)
    (hdata : ∀ p, readable p ∨ writable p → dataLo ≤ p.toNat ∧ p.toNat + 0x2000 < dataHi) :
    MachineL.Admissible r args bound readable writable (env r args data)
      (fun p => (env r args data).cpu.mem.read8 p) := by
  have A := Ssz.RISCV64.Example.admissible r args data (bound := 0) (readable := readable) (writable := writable)
    (by omega) hlen hfit (fun p hp => by
      have := hdata p hp; exact ⟨this.1, by omega⟩)
  exact
  { board := A.board
    view := A.view
    placed := A.placed
    imageRead := A.imageRead
    memory := A.memory
    pc := A.pc
    argRegs := A.argRegs
    argFit := A.argFit
    spAligned := A.spAligned
    stackRAM := by rw [env_sp]; unfold spVal dataHi; simp; omega
    raEven := A.raEven
    stackApart := fun p hp => by
      have h := stack_big hb r args data hp
      have hd : InData p := ⟨by unfold dataLo dataHi at *; omega, h.2⟩
      refine ⟨not_image_data hd, fun hr => ?_, fun hw => ?_⟩
      · have := hdata p (.inl hr); omega
      · have := hdata p (.inr hw); omega
    dataApart := A.dataApart
    stackPerm := fun p hp => by
      have h := stack_big hb r args data hp
      exact data_rw data ⟨by unfold dataLo dataHi at *; omega, h.2⟩
    readPerm := A.readPerm
    writePerm := A.writePerm }

/-! ## The memory -/

def B : Nat := 0x80100000
def desc : Nat := B
def ctx : Nat := B + 0x200
def level : Nat := B + 0x500
def index : Nat := B + 0x580
def range : Nat := B + 0x600
def work : Nat := B + 0x800
def out : Nat := B + 0xa00
def zero : Nat := B + 0x10000

/-- The words of `ssz_child_level.Example` and the work size word 512. -/
def words : List (Nat × Nat) := Ssz.RISCV64.ssz_child_level.Example.words ++ [(B + 0x800, 512)]

def dataF (q : Nat) : BitVec 8 :=
  if zero ≤ q ∧ q < zero + 2080 then Ssz.Reference.ZeroTableBytes.bits[q - zero]?.getD 0 else wordData words q

/-- A memory that evaluates fast on the data window. -/
def mW : Machine.Bytes := fun p =>
  if dataLo ≤ p.toNat ∧ p.toNat < dataHi then dataF p.toNat else byteOf dataF p

theorem env_mem (r : Routine) (args : List Nat) : (fun p => (env r args dataF).cpu.mem.read8 p) = mW := by
  funext p
  unfold mW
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

open Ssz.RISCV64.ssz_child_level.Example (n0 n1 i0 i1)

theorem nodes_two : (descriptorAt mW desc).nodesCount = 2 := by decide +kernel
theorem fields_one : (descriptorAt mW desc).fieldsCount = 1 := by decide +kernel
theorem node_zero : (descriptorAt mW desc).node? 0 = some n0 := by decide +kernel
theorem node_one : (descriptorAt mW desc).node? 1 = some n1 := by decide +kernel
theorem field_zero : (descriptorAt mW desc).fieldsOf n0 = some [⟨1, 0, 0, 0⟩] := by decide +kernel

theorem node_cases (i : Nat) (n : TypeNode) (hn : (descriptorAt mW desc).node? i = some n) : n = n0 ∨ n = n1 := by
  have hi : i < 2 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_two] at h; exact h
    · cases hn
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [node_zero] at hn; cases hn; exact Or.inl rfl
  · rw [node_one] at hn; cases hn; exact Or.inr rfl

theorem info_zero : Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 0 = some i0 := by
  decide +kernel
theorem info_one : Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 1 = some i1 := by
  decide +kernel

theorem size_eq : (descriptorAt mW desc).size = 224 := by decide +kernel

theorem dvalid : DescriptorValid mW desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_two] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => by revert h; decide,
        fun _ => ⟨by rw [fields_one]; decide, [⟨1, 0, 0, 0⟩], field_zero,
          fun f hf => by simp at hf; subst hf; rw [nodes_two]; decide, rfl⟩,
        fun h => by revert h; decide, fun h => by revert h; decide, fun _ h => absurd h (by decide)⟩
    · exact ⟨n1, i1, node_one, info_one, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => by revert h; decide, fun h => by revert h; decide, fun h => by revert h; decide,
        fun h => by revert h; decide, fun _ h => absurd h (by decide)⟩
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
      rcases node_cases i n hn with rfl | rfl <;> revert hk <;> decide
    · intro i n hn hk
      rcases node_cases i n hn with rfl | rfl <;> revert hk <;> decide

theorem zero_eq : ctxZero mW ctx = zero := by decide +kernel
theorem sha_eq : ctxSha mW ctx = B + 0x300 := by decide +kernel

theorem ctxFor : CtxFor mW ctx desc := by
  refine ⟨by decide, by unfold Fits ctx B; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits B; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

def slot0 : SlotRef := ⟨B + 0x400, B + 0x400, 0⟩

theorem slotValid : SlotValid (descriptorAt mW desc) mW 0 slot0 := by
  have hn : (descriptorAt mW desc).node? 0 = some n0 := node_zero
  refine ⟨by show 0 < (descriptorAt mW desc).nodesCount; rw [nodes_two]; decide, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0]; decide
  · simp only [SlotFits, hn, Option.getD_some, Fits, n0, slot0, B]; decide

/-- `level` holds exactly the `Level` that `valueLevel` gives for the container value. -/
theorem L_eq : levelAt mW level = valueLevel (descriptorAt mW desc) mW 0 slot0 := by decide +kernel

theorem span (p : Crypto.Baseline.Address) (hp : slotSpan (descriptorAt mW desc) mW 0 slot0 p) :
    B + 0x400 ≤ p.toNat ∧ p.toNat < B + 0x401 := by
  have hn : (descriptorAt mW desc).node? 0 = some n0 := node_zero
  simp only [slotSpan, hn, Option.getD_some, Within, n0, slot0] at hp
  rw [if_pos (by decide), if_pos (by decide)] at hp
  exact ⟨hp.1, by omega⟩

theorem ws_eq : workSize mW work = 512 := by decide +kernel

theorem levels_le : ((Builder.info (descriptorAt mW desc) (descriptorAt mW desc).fuel 0).map (·.levels)).getD 0 ≤
    Builder.maxLevels := by
  rw [info_zero]; decide

/-- A buffer in one of these places is apart from the descriptor, the `Ctx`, the `sha`
ByteList and the zero roots. -/
theorem shared (w n : Nat) (h : (B + 0x400 ≤ w ∧ w + n ≤ B + 0x10000 ∧ (w + n ≤ B + 0x300 ∨ B + 0x358 ≤ w))) :
    ApartFromShared mW ctx desc w n := by
  show Apart w n desc (descriptorAt mW desc).size ∧ Apart w n ctx 64 ∧
    Apart w n (ctxSha mW ctx) 88 ∧ Apart w n (ctxZero mW ctx) (65 * 32)
  rw [size_eq, sha_eq, zero_eq]; unfold Apart desc ctx zero B at *; omega

theorem value_apart (w n : Nat) (h : B + 0x401 ≤ w ∨ w + n ≤ B + 0x400) :
    ApartFromValue (descriptorAt mW desc) mW 0 slot0 w n := by
  intro p hp hw
  have := span p hp
  unfold Within at hw
  unfold B at *
  omega

/-- The shared bytes, `level`, the slot's value, `index`, `range`, `work`, `out` and the
walk and `sha` input bytes lie in `[B, zero + 2080)`. -/
theorem shared_range (p : Crypto.Baseline.Address) (h : sharedReads mW ctx desc p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  change Within desc (descriptorAt mW desc).size p ∨ Within ctx 64 p ∨
    Within (ctxSha mW ctx) 88 p ∨ Within (ctxZero mW ctx) (65 * 32) p at h
  rw [size_eq, sha_eq, zero_eq] at h
  change
    (B ≤ p.toNat ∧ p.toNat < B + 224) ∨
    (B + 0x200 ≤ p.toNat ∧ p.toNat < B + 0x200 + 64) ∨
    (B + 0x300 ≤ p.toNat ∧ p.toNat < B + 0x300 + 88) ∨
    (B + 0x10000 ≤ p.toNat ∧ p.toNat < B + 0x10000 + 65 * 32) at h
  change B ≤ p.toNat ∧ p.toNat < B + 0x10000 + 2080
  omega


theorem sha_range (p : Crypto.Baseline.Address) (h : shaInput mW ctx p) : B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  simp only [shaInput, Within] at h; rw [sha_eq] at h; unfold zero; omega

end Ssz.RISCV64.MerkleWitness

namespace Ssz.RISCV64.ssz_level_root.Witness

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0
open Ssz.Contract.LevelRoot
open Ssz.Reference
open Ssz.RISCV64.MerkleWitness
open Ssz.RISCV64.Example (env dataLo dataHi)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def a0 : Args := ⟨ctx, level, work, out, desc, 0, slot0⟩

def e0 : Machine.Env := env Image.ssz_level_root (MerkleRec.Root.args a0) dataF

theorem need_le : workNeed (descriptorAt mW desc) 0 ≤ 512 := by decide +kernel

theorem entryW : entry mW a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨slotValid, Or.inl L_eq⟩, by decide, by unfold Fits; decide,
    ⟨by decide, by show workNeed (descriptorAt mW desc) 0 ≤ workSize mW work; rw [ws_eq]; exact need_le,
      by show Fits work (workSize mW work); rw [ws_eq]; unfold Fits work B; decide⟩,
    by show RootBuffer out; unfold RootBuffer Fits out B; decide, ?_, ?_, by unfold Apart levelSize; decide,
    ?_, shared out 32 (by unfold out B; omega), shared level levelSize (by unfold level levelSize B; omega),
    ?_, value_apart out 32 (by unfold out B; omega), value_apart level levelSize (by unfold level B; omega),
    ?_, ?_, ?_, levels_le, ?_, ?_, ?_⟩
  · show Apart work (workSize mW work) out 32
    rw [ws_eq]; unfold Apart work out B; decide
  · show Apart work (workSize mW work) level levelSize
    rw [ws_eq]; unfold Apart work level levelSize B; decide
  · show ApartFromShared mW ctx desc work (workSize mW work)
    rw [ws_eq]; exact shared _ _ (by unfold work B; omega)
  · show ApartFromValue (descriptorAt mW desc) mW 0 slot0 work (workSize mW work)
    rw [ws_eq]; exact value_apart _ _ (by unfold work B; omega)
  · show Apart ctx 64 (ctxSha mW ctx) 88
    rw [sha_eq]; unfold Apart ctx B; decide
  · show ctxZero mW ctx % 8 = 0
    rw [zero_eq]; decide
  · show Apart (ctxZero mW ctx) (65 * 32) (ctxSha mW ctx) 88
    rw [zero_eq, sha_eq]; unfold Apart zero B; decide
  · show Apart desc (descriptorAt mW desc).size (ctxSha mW ctx) 88
    rw [size_eq, sha_eq]; unfold Apart desc B; decide
  · show ApartFromValue (descriptorAt mW desc) mW 0 slot0 (ctxSha mW ctx) 88
    rw [sha_eq]; exact value_apart _ _ (by omega)
  · show work + workSize mW work < 2 ^ 64
    rw [ws_eq]; unfold work B; decide

theorem data_range (p : Crypto.Baseline.Address) (hp : readable mW a0 p ∨ writable mW a0 p) :
    B ≤ p.toNat ∧ p.toNat < zero + 2080 := by
  rcases hp with r | w
  · rcases r with sh | sl | sp
    · exact shared_range p sh
    · simp only [Within, a0, level, levelSize] at sl; unfold zero B at *; omega
    · have := span p sp; unfold zero; omega
  · rcases w with c | wk | wb | sh
    · simp only [Within, a0, out] at c; unfold zero B at *; omega
    · simp only [Within, a0] at wk; rw [ws_eq] at wk; unfold work zero B at *; omega
    · simp only [walkBytes, Within, a0, level] at wb; unfold zero B at *; omega
    · exact sha_range p sh

theorem adm0 : (MerkleRec.Root.machine (recursiveStack .riscv64)).admissible e0 mW a0 := by
  show MachineL.Admissible _ _ _ _ _ e0 mW
  rw [← env_mem Image.ssz_level_root (MerkleRec.Root.args a0)]
  apply admissibleBig _ _ _ (by decide) (by decide)
  · intro x hx; simp only [MerkleRec.Root.args, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : readable mW a0 p ∨ writable mW a0 p := by rw [← env_mem Image.ssz_level_root (MerkleRec.Root.args a0)]; exact hp
    have := data_range p hp'
    unfold dataLo dataHi; unfold zero B at this
    omega

/-- The contract entry and the admissible entry of the RISC-V machine of
`ssz_level_root.equal` hold together. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧
    (MerkleRec.Root.machine (recursiveStack .riscv64)).admissible e m a :=
  ⟨e0, mW, a0, entryW, adm0⟩

end Ssz.RISCV64.ssz_level_root.Witness
