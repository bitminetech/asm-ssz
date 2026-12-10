import SszProofs.RISCV64.MerkleRecCall
import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.FrameDescriptor
import SszReference.Contract.ssz_progressive_root
import SszReference.Contract.ssz_active_fields_word

/-! The machines, callee lists and measures of the joint induction of the three recursive
Merkle helpers on RISC-V.

- `closure`: every function a run of the three may reach. `Machine.calls` lists every call
  of a run, callees' own calls included, while each contract's `callees` lists only direct
  callees; the induction states its guarantees with `withC spec` (callees `closure`).
- `Root.machine b`, `Sub.machine b`, `Leaf.machine b`: the general machine of each
  function at stack bound `b`.
- `lv D i`: the nesting `levelsOf D i` of a node; it depends only on the descriptor's bytes
  (`lv_same`). -/

namespace Ssz.RISCV64.MerkleRec

open Ssz.Layout
open Ssz.Proofs.Reference.Frame (AgreeOn DescSame descSame_of_agree)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.RISCV64.Machine (Bytes)

/-- Every function a run of the three recursive helpers may reach. -/
def closure : List String :=
  ["ssz_level_leaf", "ssz_level_root", "ssz_subtree_root", "ssz_progressive_root", "ssz_active_fields_word",
    "ssz_hash_pair", "ssz_child_level", "ssz_value_level", "crypto_sha256"]

/-- A contract with the transitive callee list `closure`. -/
def withC {Args : Type} (spec : Ssz.Contract.Spec Args) : Ssz.Contract.Spec Args :=
  { spec with callees := closure }

theorem levelsOf_same {D D' : Descriptor} (h : DescSame D D') (i : Nat) : levelsOf D' i = levelsOf D i := by
  unfold levelsOf; rw [Ssz.Proofs.Reference.Frame.info_same h, Ssz.Proofs.Reference.Frame.fuel_same h]

theorem levelsOf_agree {m m' : Bytes} {d : Nat} (hv : DescriptorValid m d) (ha : AgreeOn (descriptorBytes m d) m m')
    (i : Nat) : levelsOf (descriptorAt m' d) i = levelsOf (descriptorAt m d) i :=
  levelsOf_same (descSame_of_agree hv ha) i

theorem workNeed_agree {m m' : Bytes} {d : Nat} (hv : DescriptorValid m d) (ha : AgreeOn (descriptorBytes m d) m m')
    (i : Nat) : Ssz.Contract.L0.workNeed (descriptorAt m' d) i = Ssz.Contract.L0.workNeed (descriptorAt m d) i :=
  Ssz.Proofs.Reference.Frame.workNeed_same (descSame_of_agree hv ha) i

theorem find_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.find?_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The name at a routine's entry. -/
theorem calleeName_of (base : Crypto.RISCV64.Addr) (r : Ssz.RISCV64.Routine) (hr : r.offset < 2 ^ 64)
    (hs : r.offset ≠ Image.shaOffset) (hsha : Image.shaOffset < 2 ^ 64)
    (hall : ∀ q ∈ Image.functions, q.offset < 2 ^ 64)
    (hf : ((Image.functions.find? fun q => decide (q.offset = r.offset)).map (·.name)).getD "?" = r.name) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base r) = r.name := by
  unfold Machine.calleeName
  rw [if_neg (by
    unfold Ssz.RISCV64.shaBase Ssz.RISCV64.routineBase
    rw [Ssz.RISCV64.Bytes.addr_eq_iff base hr hsha]; exact hs)]
  rw [find_congr (q := fun q => decide (q.offset = r.offset))]
  · exact hf
  · intro q hq
    unfold Ssz.RISCV64.routineBase
    simp only [decide_eq_decide]
    exact Ssz.RISCV64.Bytes.addr_eq_iff base (hall q hq) hr

theorem name_sub (base : Crypto.RISCV64.Addr) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base Image.ssz_subtree_root) = "ssz_subtree_root" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem name_prog (base : Crypto.RISCV64.Addr) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base Image.ssz_progressive_root) = "ssz_progressive_root" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem name_af (base : Crypto.RISCV64.Addr) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base Image.ssz_active_fields_word) = "ssz_active_fields_word" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem name_root (base : Crypto.RISCV64.Addr) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base Image.ssz_level_root) = "ssz_level_root" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem name_leaf (base : Crypto.RISCV64.Addr) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base Image.ssz_level_leaf) = "ssz_level_leaf" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem name_hash (base : Crypto.RISCV64.Addr) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base Image.ssz_hash_pair) = "ssz_hash_pair" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem name_child (base : Crypto.RISCV64.Addr) :
    Machine.calleeName base (Ssz.RISCV64.routineBase base Image.ssz_child_level) = "ssz_child_level" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)

namespace Root
open Ssz.Contract.LevelRoot
def args (a : Args) : List Nat := [a.ctx, a.level, a.work, a.out]
def machine (b : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_level_root args b readable writable
end Root

namespace Sub
open Ssz.Contract.SubtreeRoot
def args (a : Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]
def machine (b : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_subtree_root args b readable writable
end Sub

namespace Prog
open Ssz.Contract.ProgressiveRoot
def args (a : Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]
def machine (b : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_progressive_root args b readable writable
end Prog
namespace Leaf
open Ssz.Contract.LevelLeaf
def args (a : Args) : List Nat := [a.ctx, a.level, a.index, a.work, a.out]
def machine (b : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_level_leaf args b readable writable
end Leaf

end Ssz.RISCV64.MerkleRec
