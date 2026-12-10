import SszProofs.X86_64.ssz_hash_tree_root.Equal
import SszProofs.X86_64.ssz_level_root.Witness

/-! Non-vacuity of the `ssz_hash_tree_root` contract on x86-64: one concrete entry meets the
contract's entry conditions and the admissible assumptions of `alignedMachine`.

Memory and placement of `ssz_level_root.Witness`: the descriptor of a container with one
`Boolean` field at 0x200000 (224 bytes), the value at 0x200400 (1 byte, `false`), the
load address 0x400000 (8 byte aligned) and the SHA-256 image at 0x404000. Here the scratch
is at 0x200800 with size word 512, `root` at 0x200a00, RSP = 0x7fff0008 with the
5792-byte stack region. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2

namespace Witness

open Ssz.X86_64.ssz_level_root.Witness (desc rsp link mem m mem_m dvalid return_zero code_nat)

def value : Nat := 0x200400
def scratch : Nat := 0x200800
def root : Nat := 0x200a00

def regs : Regs :=
  (((((({} : Regs).set .rdi (BitVec.ofNat 64 desc)).set .rsi (BitVec.ofNat 64 value)).set .rdx
    (BitVec.ofNat 64 scratch)).set .rcx (BitVec.ofNat 64 root)).set .rsp rsp)

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 htr.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 5792⟩

def a0 : Args := ⟨desc, value, scratch, root⟩

theorem dsize : (descriptorAt m desc).size = 224 := ssz_level_root.Witness.size_eq

theorem ss_eq : scratchSize m scratch = 512 := by decide +kernel

theorem ext_eq : topExtent (descriptorAt m desc) m (descriptorAt m desc).root value = 1 := by decide +kernel

theorem value_some : (valueOf m desc value).isSome = true := by decide +kernel

theorem typed : TypedValue m desc value := by
  refine ⟨dvalid, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp value_some
  refine ⟨v, ?_⟩
  show value % 8 = 0 ∧ value + topExtent (descriptorAt m desc) m (descriptorAt m desc).root value < 2 ^ 64 ∧
    readTop (descriptorAt m desc) m (descriptorAt m desc).root value = some v
  rw [ext_eq]
  exact ⟨by decide, by decide, hv⟩

theorem value_span (p : Address) (hp : valueBytes m desc value p) : 0x200400 ≤ p.toNat ∧ p.toNat < 0x200401 := by
  have : Within value (topExtent (descriptorAt m desc) m (descriptorAt m desc).root value) p := hp
  rw [ext_eq] at this
  simpa [Within, value] using this

theorem entry : spec.entry m a0 := by
  refine ⟨typed, ?_, by show RootBuffer root; unfold RootBuffer Fits root; decide, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, ?_⟩
  · show scratch % 8 = 0 ∧ 8 ≤ scratchSize m scratch ∧ Fits scratch (scratchSize m scratch)
    rw [ss_eq]; unfold Fits scratch; decide
  · show Apart root 32 scratch (scratchSize m scratch)
    rw [ss_eq]; unfold Apart root scratch; decide
  · show Apart root 32 desc (descriptorAt m desc).size
    rw [dsize]; unfold Apart root desc; decide
  · intro p hp w
    have := value_span p hp
    simp only [Within, a0, root] at w
    omega
  · show Apart scratch (scratchSize m scratch) desc (descriptorAt m desc).size
    rw [ss_eq, dsize]; unfold Apart scratch desc; decide
  · intro p hp w
    have := value_span p hp
    simp only [Within, a0] at w
    rw [ss_eq] at w; unfold scratch at w
    omega
  · show scratch + scratchSize m scratch < 2 ^ 64
    rw [ss_eq]; unfold scratch; decide
  · show desc + (descriptorAt m desc).size < 2 ^ 64
    rw [dsize]; unfold desc; decide

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffee970 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffee970 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffee970).toNat = 0x7ffee970 from rfl, show env.bound = 5792 from rfl]

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x200a20 := by
  rcases hp with r | w
  · rcases r with d | v | s
    · have : Within desc (descriptorAt m desc).size p := d
      rw [dsize] at this
      simp only [Within, desc] at this
      omega
    · have := value_span p v; omega
    · simp only [Within, a0, scratch] at s; omega
  · rcases w with r | s
    · simp only [Within, a0, root] at r; omega
    · have : Within scratch (scratchSize m scratch) p := s
      rw [ss_eq] at this
      simp only [Within, scratch] at this
      omega

theorem admissible : alignedMachine.admissible env m a0 := by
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
  case stackApart =>
    intro p hp
    rw [stack_nat] at hp
    refine ⟨fun c => ?_, fun r => ?_, fun w => ?_⟩
    · have ts : textSize = 0x2e40 := rfl
      rcases code_nat p c with c | c <;> omega
    · have := data_range p (Or.inl r); omega
    · have := data_range p (Or.inr w); omega
  case dataApart =>
    intro p hp c
    have ts : textSize = 0x2e40 := rfl
    have c := code_nat p c
    have := data_range p (Or.inr hp)
    rcases c with c | c <;> omega

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of `alignedMachine`, the x86-64 machine of `ssz_hash_tree_root` with an 8 byte
aligned load address. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ alignedMachine.admissible e m a :=
  ⟨env, m, a0, entry, admissible⟩

end Witness

end Ssz.X86_64.ssz_hash_tree_root
