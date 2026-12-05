import SszProofs.X86_64.ssz_build_proof.Equal
import SszProofs.X86_64.ssz_hash_tree_root.Witness

/-! Non-vacuity of the `ssz_build_proof` contract on x86-64: one concrete entry meets the
contract's entry conditions and the admissible assumptions of `machine`.

Memory and placement of `ssz_hash_tree_root.Witness` (from `ssz_level_root.Witness`): the
descriptor of a container with one `Boolean` field at 0x200000 (224 bytes), the value at
0x200400 (1 byte, `false`), the scratch at 0x200800 with size word 512, the load address
0x400000 (8 byte aligned) and the SHA-256 image at 0x404000. Here the `GeneralizedIndex` is
the word 3 at 0x200500 (index 3, one node), the branch the buffer at 0x200300 with size word
88, RSP = 0x7fff0008 with the 4240-byte stack region. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2

namespace Witness

open Ssz.X86_64.ssz_level_root.Witness (desc rsp link mem m mem_m dvalid return_zero code_nat)
open Ssz.X86_64.ssz_hash_tree_root.Witness (value scratch typed value_span dsize ss_eq)

def gindex : Nat := 0x200500
def branch : Nat := 0x200300

def regs : Regs :=
  ((((((({} : Regs).set .rdi (BitVec.ofNat 64 desc)).set .rsi (BitVec.ofNat 64 value)).set .rdx
    (BitVec.ofNat 64 gindex)).set .rcx (BitVec.ofNat 64 scratch)).set .r8 (BitVec.ofNat 64 branch)).set .rsp rsp)

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 bp.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 4240⟩

def a0 : Args := ⟨desc, value, gindex, scratch, branch⟩

theorem bs_eq : branchSize m branch = 88 := by decide +kernel

theorem index_eq : index m a0 = 3 := by decide +kernel

theorem entry : spec.entry m a0 := by
  refine ⟨typed, by show gindex % 8 = 0 ∧ Fits gindex 8; unfold Fits gindex; decide, ?_, ?_, ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show scratch % 8 = 0 ∧ 8 ≤ scratchSize m scratch ∧ Fits scratch (scratchSize m scratch)
    rw [ss_eq]; unfold Fits scratch; decide
  · show branch % 8 = 0 ∧ 24 ≤ branchSize m branch ∧ Fits branch (branchSize m branch)
    rw [bs_eq]; unfold Fits branch; decide
  · show Apart branch (branchSize m branch) scratch (scratchSize m scratch)
    rw [bs_eq, ss_eq]; unfold Apart branch scratch; decide
  · show Apart branch (branchSize m branch) desc (descriptorAt m desc).size
    rw [bs_eq, dsize]; unfold Apart branch desc; decide
  · intro p hp w
    have := value_span p hp
    have w' : Within branch (branchSize m branch) p := w
    rw [bs_eq] at w'
    simp only [Within, branch] at w'
    omega
  · show Apart scratch (scratchSize m scratch) desc (descriptorAt m desc).size
    rw [ss_eq, dsize]; unfold Apart scratch desc; decide
  · intro p hp w
    have := value_span p hp
    have w' : Within scratch (scratchSize m scratch) p := w
    rw [ss_eq] at w'
    simp only [Within, scratch] at w'
    omega
  · show Apart branch (branchSize m branch) gindex 8
    rw [bs_eq]; unfold Apart branch gindex; decide
  · show Apart scratch (scratchSize m scratch) gindex 8
    rw [ss_eq]; unfold Apart scratch gindex; decide
  · show scratch + scratchSize m scratch < 2 ^ 64
    rw [ss_eq]; unfold scratch; decide
  · show desc + (descriptorAt m desc).size < 2 ^ 64
    rw [dsize]; unfold desc; decide

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffeef80 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffeef80 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffeef80).toNat = 0x7ffeef80 from rfl, show env.bound = 4240 from rfl]

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x200a20 := by
  rcases hp with r | w
  · rcases r with d | v | g | s | b
    · have : Within desc (descriptorAt m desc).size p := d
      rw [dsize] at this
      simp only [Within, desc] at this
      omega
    · have := value_span p v; omega
    · simp only [Within, a0, gindex] at g; omega
    · simp only [Within, a0, scratch] at s; omega
    · simp only [Within, a0, branch] at b; omega
  · rcases w with b | s
    · have : Within branch (branchSize m branch) p := b
      rw [bs_eq] at this
      simp only [Within, branch] at this
      omega
    · have : Within scratch (scratchSize m scratch) p := s
      rw [ss_eq] at this
      simp only [Within, scratch] at this
      omega

theorem admissible : machine.admissible env m a0 := by
  refine ⟨⟨{
    valid := ssz_hash_pair.Witness.valid
    loaded := linked_loaded link ssz_hash_pair.Witness.valid ssz_level_root.Witness.dataT
    live := rfl
    pc := rfl
    memory := mem_m
    argCount := by decide
    argFit := by decide
    argValues := ?argValues
    direction := rfl
    aligned := by decide
    stackFits := by decide
    returnCanonical := by rw [show env.cpu.mem = mem from rfl, rsp_eq, return_zero]; decide
    stackApart := ?stackApart
    dataApart := ?dataApart
    codePerm := fun _ _ => ⟨trivial, trivial⟩
    stackPerm := fun _ _ => ⟨trivial, trivial⟩
    readPerm := fun _ _ => trivial
    writePerm := fun _ _ => ⟨trivial, trivial⟩ }, rfl⟩, by decide⟩
  case argValues =>
    intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  case stackApart =>
    intro p hp
    rw [stack_nat] at hp
    refine ⟨fun c => ?_, fun r => ?_, fun w => ?_⟩
    · have ts : textSize = 0x2990 := rfl
      rcases code_nat p c with c | c <;> omega
    · have := data_range p (Or.inl r); omega
    · have := data_range p (Or.inr w); omega
  case dataApart =>
    intro p hp c
    have ts : textSize = 0x2990 := rfl
    have c := code_nat p c
    have := data_range p (Or.inr hp)
    rcases c with c | c <;> omega

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of `machine`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, a0, entry, admissible⟩

/-- The same entry has index 3, a branch of one node. -/
theorem nonvacuous_index : ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧ 2 ≤ index m a :=
  ⟨env, m, a0, entry, admissible, by rw [index_eq]; decide⟩

end Witness

end Ssz.X86_64.ssz_build_proof
