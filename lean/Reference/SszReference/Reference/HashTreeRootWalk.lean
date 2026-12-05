import SszReference.Reference.ValueLevelWalk
import SszReference.Contract.L2

/-!
Step-level reference of `ssz_hash_tree_root(type, value, scratch, root)`
(asm/core/arm64/ssz.s; the x86-64 and RISC-V files run the same steps), stated
through the references of its callees as their contracts give them.

Order, as the assembly runs it:
1. the root `TypeNode` at `type + nodes_offset + 72 × root`;
2. `scratch.size < node.scratch`: `SSZ_BUFFER_TOO_SMALL`, nothing written;
3. the `Ctx` at `scratch + 96` and the `sha` ByteList at `scratch + 8` (`SETUP_CTX`);
4. the slot (`value`, `value`, form) on the stack, form `SSZ_FORM_TOP` (2) when
   `ssz_size` = 0, else `SSZ_FORM_PLACE` (0);
5. `ssz_value_level(ctx, node, slot, scratch + 160)`;
6. the work at `scratch + 256`, its size field := `scratch.size − 256`;
7. `ssz_level_root(ctx, scratch + 160, scratch + 256, root)`; status `SSZ_OK`.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- The slot that step 4 writes for the caller's value. -/
def topSlotRef (m : Memory) (type value : Nat) : SlotRef :=
  let D := descriptorAt m type
  ⟨value, value, if ((D.node? D.root).getD default).sszSize ≠ 0 then formPlace else formTop⟩

/-- The `Level` of step 5. -/
def scrLevelAt (scratch : Nat) : Nat := scratch + scrLevel

/-- The work of step 6. -/
def scrWorkAt (scratch : Nat) : Nat := scratch + scrWork

/-- The work's size field, as step 6 writes it. -/
def scrWorkSize (size : Nat) : Nat := size - scrWork

/-- Step-level reference of `ssz_hash_tree_root`: the status refusal or the root. -/
def hashTreeRootWalk (m : Memory) (type value scratchSize : Nat) : Except Nat ByteArray :=
  let D := descriptorAt m type
  if scratchSize < (rootNode m type).scratch then .error Status.BUFFER_TOO_SMALL
  else .ok (levelRoot D m (valueFuel D) (valueLevelWalk D m D.root (topSlotRef m type value)))

end Ssz.Reference
