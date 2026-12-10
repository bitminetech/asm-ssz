import SszProofs.X86_64.MerkleRecBound
import SszReference.Contract.ssz_level_leaf
import SszReference.Contract.ssz_level_root
import SszReference.Contract.ssz_subtree_root
import SszReference.Contract.ssz_progressive_root

/-! The x86-64 machines of the three recursive Merkle helpers, at any stack bound.

`machineAt b` is the machine of `Machine.machine` with the stack bound function `b`;
the contract machine is `machineAt (spec.stackBound .x86_64)`. The joint induction uses
`machineAt` with cumulative bounds and `withBound spec b` as the contract. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine

namespace Leaf
open Ssz.Contract.LevelLeaf
def args (a : Args) : List Nat := [a.ctx, a.level, a.index, a.work, a.out]
def machineAt (b : Bytes → Args → Nat) : Ssz.Contract.Machine Args :=
  Machine.machine level_leaf args b readable writable
end Leaf

namespace Root
open Ssz.Contract.LevelRoot
def args (a : Args) : List Nat := [a.ctx, a.level, a.work, a.out]
def machineAt (b : Bytes → Args → Nat) : Ssz.Contract.Machine Args :=
  Machine.machine level_root args b readable writable
end Root

namespace Sub
open Ssz.Contract.SubtreeRoot
def args (a : Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]
def machineAt (b : Bytes → Args → Nat) : Ssz.Contract.Machine Args :=
  Machine.machine subtree_root args b readable writable
end Sub

namespace Prog
open Ssz.Contract.ProgressiveRoot
def args (a : Args) : List Nat := [a.ctx, a.level, a.range, a.work, a.out]
def machineAt (b : Bytes → Args → Nat) : Ssz.Contract.Machine Args :=
  Machine.machine progressive_root args b readable writable
end Prog

end Ssz.X86_64.MerkleRec
