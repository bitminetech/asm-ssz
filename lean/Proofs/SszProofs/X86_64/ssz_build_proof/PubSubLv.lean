import SszProofs.X86_64.ssz_hash_tree_root.PubTMain
import SszProofs.X86_64.ssz_build_proof.PubMix

/-! **The one fact about `ssz_subtree_root` that the level loop of `ssz_build_proof` still needs**
(`SubLvEq`), stated as a `Prop`; it is not proved here.

`ssz_build_proof` pass 1 calls `ssz_subtree_root` on the same `Level` several times (the mixin
node and one call per turn of the tree loop) and then `ssz_child_level` on it. Both callees read all
80 bytes of the `Level` (`RdSn`, `RdC`), including the walk fields at bytes 64 to 80 that every
call may move. `SubtreeRoot.result` only says `WalkOf` (the walk fields move to some leaf `k`), and
`PubAt` only gives `SameRun`. So from the contract alone two runs may leave different walk fields,
and the next call would not have equal agreement. `SubLvEq` says what the implementation does: two
runs of `ssz_subtree_root` with equal public state and memories equal on `RdSn` end with equal
first 80 bytes of `level`. `ssz_level_leaf` is pinned exactly by its result
(`leaf_result_frameN`), `ssz_subtree_root` is not. A proof needs the final-state part of the two-run
induction of `ssz_subtree_root` (`PubTSub4.lean`, `LvEq` is tracked there up to the exit). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Contract MerkleRec

/-- Two runs of `ssz_subtree_root` at the tight bound end with equal `level` bytes. -/
def SubLvEq : Prop :=
  ∀ (m₁ : Bytes) (a : SubtreeRoot.Args), SubtreeRoot.entry m₁ a →
    ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Cpu) (r₁ r₂ : Ssz.Contract.Run), SubtreeRoot.entry m₂ a →
      (Machine.machine subtree_root Sub.args MerkleTight.bS SubtreeRoot.readable SubtreeRoot.writable).admissible
        e₁ m₁ a →
      (Machine.machine subtree_root Sub.args MerkleTight.bS SubtreeRoot.readable SubtreeRoot.writable).admissible
        e₂ m₂ a →
      SameEnv e₁ e₂ → (∀ p, RdSn m₁ a p → m₁ p = m₂ p) → Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ →
      ∀ i, i < 80 → f₁.mem.read (BitVec.ofNat 64 (a.level + i)) = f₂.mem.read (BitVec.ofNat 64 (a.level + i))

end Ssz.X86_64.ssz_build_proof
