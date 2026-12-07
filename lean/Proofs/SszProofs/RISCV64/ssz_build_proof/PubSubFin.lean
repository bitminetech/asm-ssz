import SszProofs.RISCV64.ssz_build_proof.PubLevels
import SszProofs.RISCV64.ssz_hash_tree_root.PubNJoint

/-! `ssz_build_proof` public trace on RISC-V: `SubFin` reduced to its exit half.

`SubFin` (`PubCallS2`) has two halves for `ssz_subtree_root` at the tight bound 4752: the same trace
(`subPubT`, proved here from the narrow tight joint induction `PubT.qpT_all`) and the same final `Level`
bytes (`SubExit`, OPEN). `publicTrace_of_exit` is the public trace of `ssz_build_proof` from `SubExit` alone. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.RISCV64.ssz_hash_tree_root.PubT

/-- `ssz_subtree_root` at every stack bound from `subT` of its nesting to the contract's bound has the same
trace in two runs whose entry memories agree on `RdSn` (the second part of `PubT.qpT_all`). -/
theorem subPubT {m : Bytes} {a : Ssz.Contract.SubtreeRoot.Args} {b : Nat} (ent : Ssz.Contract.SubtreeRoot.entry m a)
    (hb1 : Ssz.RISCV64.ssz_hash_tree_root.Tight.subT (lvS m a) ≤ b)
    (hb2 : b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a) : PubSn b m a :=
  (qpT_all Ssz.RISCV64.ssz_level_root.root_pubNw Ssz.RISCV64.ssz_subtree_root.sub_pubNw
    Ssz.RISCV64.ssz_level_leaf.leaf_pubNw (muS m a + 1)).2.1 m a b ent (Nat.lt_succ_self _) hb1 hb2

/-- **The exit half of `SubFin` (OPEN)**: the same final `Level` bytes (walk fields included) in two runs of
`ssz_subtree_root` at the tight bound 4752 whose entry memories agree on `RdSn`. The two-run proof of
`ssz_subtree_root` tracks it (`LvEq`) up to the end of the leaf loop; it must be carried through
`exitLoop`, the closing loop and `pathEnd` (none of them stores to `level`) and exported. -/
def SubExit : Prop :=
  ∀ (m₁ m₂ : Bytes) (ac : Ssz.Contract.SubtreeRoot.Args) (e₁ e₂ : Env),
    Ssz.Contract.SubtreeRoot.entry m₁ ac → Ssz.Contract.SubtreeRoot.entry m₂ ac → lvS m₁ ac ≤ 12 →
    Admissible Image.ssz_subtree_root (Sub.args ac) 4752 (Ssz.Contract.SubtreeRoot.spec.readable m₁ ac)
      (Ssz.Contract.SubtreeRoot.spec.writable m₁ ac) e₁ m₁ →
    Admissible Image.ssz_subtree_root (Sub.args ac) 4752 (Ssz.Contract.SubtreeRoot.spec.readable m₂ ac)
      (Ssz.Contract.SubtreeRoot.spec.writable m₂ ac) e₂ m₂ →
    e₁.base = e₂.base → e₁.cpu.reg 2 = e₂.cpu.reg 2 → (∀ p, RdSn m₁ ac p → m₁ p = m₂ p) →
    ∀ (n₁ n₂ : Nat) (o₁ o₂ : CPU) (t₁ t₂ : List Event),
      runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁) → runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂) →
      ∀ i < 80, o₁.mem.read8 (addr (ac.level + i)) = o₂.mem.read8 (addr (ac.level + i))

/-- `SubFin` from its exit half. -/
theorem subFin_of_exit (h : SubExit) : SubFin := by
  intro m₁ m₂ ac e₁ e₂ ent₁ ent₂ hl adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂
  have P := subPubT (b := 4752) ent₁ (by unfold Ssz.RISCV64.ssz_hash_tree_root.Tight.subT; omega) (by
    show 4752 ≤ Ssz.Contract.L0.recursiveStack .riscv64
    have : Ssz.Contract.L0.recursiveStack .riscv64 = 4992 := rfl
    omega)
  exact ⟨P m₂ e₁ e₂ ent₂ adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂,
    h m₁ m₂ ac e₁ e₂ ent₁ ent₂ hl adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂⟩

/-- **The public trace of `ssz_build_proof` on RISC-V from `SubExit`** (the one open callee fact). -/
theorem publicTrace_of_exit (h : SubExit) : spec.PublicTrace machine :=
  publicTrace_of_subFin (subFin_of_exit h)

end Ssz.RISCV64.ssz_build_proof
