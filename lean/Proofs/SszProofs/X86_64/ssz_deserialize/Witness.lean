import SszProofs.X86_64.ssz_deserialize.Entry
import SszProofs.X86_64.ssz_deserialize_size.Witness

/-! A concrete x86-64 entry with a one-field Boolean container and its one-byte encoding. -/
namespace Ssz.X86_64.ssz_deserialize.Witness

open X86 Ssz.Layout Ssz.Contract.Deserialize Ssz.X86_64.Machine
open Ssz.X86_64.DeSer (dsr)
open Ssz.X86_64.ssz_level_root.Witness (desc rsp link code_nat work)

set_option maxRecDepth 100000

abbrev value := Ssz.X86_64.DeSer.Witness.size
abbrev serialized := Ssz.X86_64.DeSer.Witness.serialized
abbrev scratch := Ssz.X86_64.DeSer.Witness.scratch
abbrev m := Ssz.X86_64.DeSer.Witness.m
abbrev dataT := Ssz.X86_64.DeSer.Witness.dataT
abbrev mem := Ssz.X86_64.DeSer.Witness.mem

def cpu : Cpu := { Ssz.X86_64.DeSer.Witness.cpu with rip := link.base + BitVec.ofNat 64 dsr.offset }
def env : Env := { Ssz.X86_64.DeSer.Witness.env with cpu := cpu }
def a0 : Args := ⟨desc, serialized, scratch, value⟩

private theorem rootFixed : (root m a0).sszSize ≠ 0 := by decide +kernel
private theorem memSize_le : (root m a0).memSize ≤ 8 := by decide +kernel

private theorem valueApart {b n : Nat} (h : Apart value 8 b n) :
    Apart value (root m a0).memSize b n := by
  have := memSize_le
  unfold Apart at h ⊢
  omega

theorem entry : spec.entry m a0 := by
  have old := Ssz.X86_64.DeSer.Witness.entry
  refine ⟨old.1, old.2.1, old.2.2.1, by decide, fun h => (rootFixed h).elim, ?_, ?_, ?_, ?_,
    old.2.2.2.2.2.2.2.2.1, old.2.2.2.2.2.2.2.2.2.1, old.2.2.2.2.2.2.2.2.2.2.1,
    old.2.2.2.2.2.2.2.2.2.2.2⟩
  all_goals unfold valueExtent; rw [if_neg rootFixed]
  · have := memSize_le
    change value + (root m a0).memSize < _
    unfold value Ssz.X86_64.DeSer.Witness.size
    omega
  · exact valueApart old.2.2.2.2.2.1
  · exact valueApart old.2.2.2.2.2.2.1
  · exact valueApart old.2.2.2.2.2.2.2.1

theorem mem_m (p : Val) : mem.read p = m p := Ssz.X86_64.DeSer.Witness.mem_m p
theorem return_zero : mem.readSize .q rsp = 0 := Ssz.X86_64.DeSer.Witness.return_zero

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffef070 ≤ p.toNat ∧ p.toNat < 0x7fff0010 :=
  Ssz.X86_64.DeSer.Witness.stack_nat p

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x200b00 := by
  apply Ssz.X86_64.DeSer.Witness.data_range
  rcases hp with (d | h | s | q | v) | (w | sw)
  · exact Or.inl (Or.inl d)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl s)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr q)))
  · exact Or.inr (Or.inl v)
  · refine Or.inr (Or.inl ⟨w.1, ?_⟩)
    have high := w.2
    unfold writtenExtent at high
    rw [if_neg rootFixed] at high
    have := memSize_le
    change p.toNat < value + (root m a0).memSize at high
    change p.toNat < value + 8
    omega
  · exact Or.inr (Or.inr sw)

theorem admissible : machine.admissible env m a0 := by
  refine ⟨{
    valid := ssz_hash_pair.Witness.valid
    loaded := linked_loaded link ssz_hash_pair.Witness.valid dataT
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
    writePerm := fun _ _ => ⟨trivial, trivial⟩ }, rfl⟩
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
assumptions of `machine`, the x86-64 machine of `ssz_deserialize`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, a0, entry, admissible⟩


end Ssz.X86_64.ssz_deserialize.Witness
