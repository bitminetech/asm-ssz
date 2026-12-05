import SszProofs.X86_64.Machine

/-! The shared x86-64 machine with an 8 byte aligned load address.

`alignedMachine r args bound readable writable` is `Machine.machine r args bound readable
writable` with one more admissible assumption: `e.link.base.toNat % 8 = 0`. The assembly has
`.p2align 3` before the zero hash table, so the linked text section is 8 byte aligned; the
artifact check checks the section alignment. Every other field is the shared machine's
field (`env_eq`, `final_eq`, `stack_eq`, `exec_eq`, `returned_eq`, `samePublic_eq`), and
`admissible_iff` splits the admissible assumptions. -/
namespace Ssz.X86_64.Aligned

open X86 Ssz.X86_64 Machine

/-- The shared machine with `link.base % 8 = 0` added to `admissible`. -/
def alignedMachine {Args : Type} (r : Routine) (args : Args → List Nat) (bound : Bytes → Args → Nat)
    (readable writable : Bytes → Args → Address → Prop) : Ssz.Contract.Machine Args :=
  { machine r args bound readable writable with
    admissible := fun e m a =>
      (machine r args bound readable writable).admissible e m a ∧ e.link.base.toNat % 8 = 0 }

section
variable {Args : Type} (r : Routine) (args : Args → List Nat) (bound : Bytes → Args → Nat)
  (readable writable : Bytes → Args → Address → Prop)

theorem env_eq : (alignedMachine r args bound readable writable).Env = Env := rfl

theorem final_eq : (alignedMachine r args bound readable writable).Final = Cpu := rfl

theorem admissible_iff (e : Env) (m : Bytes) (a : Args) :
    (alignedMachine r args bound readable writable).admissible e m a ↔
      (machine r args bound readable writable).admissible e m a ∧ e.link.base.toNat % 8 = 0 := Iff.rfl

theorem stack_eq : (alignedMachine r args bound readable writable).stack = stack := rfl

theorem exec_eq : (alignedMachine r args bound readable writable).exec = Exec := rfl

theorem returned_eq : (alignedMachine r args bound readable writable).returned = Returned := rfl

theorem samePublic_eq : (alignedMachine r args bound readable writable).samePublic = SamePublic := rfl

end

end Ssz.X86_64.Aligned
