import SszProofs.RISCV64.ssz_hash_tree_root.Tight
import SszProofs.RISCV64.MerkleRecPubMain

/-! The two-run joint induction of the three recursive Merkle helpers on RISC-V at the tight
stack bounds of `Tight`, with the narrow agreement sets.

`ssz_hash_tree_root` calls `ssz_level_root` on a `Ctx` in its `scratch`. It writes the six
fields of the `Ctx` (bytes 0 to 47) and never the last 16 bytes (`scratch` is writable, not
readable, so two runs may differ there). The sets `RdRn`, `RdSn`, `RdLn`, `RdCn` are `RdR`, `RdS`,
`RdL`, `RdC` with the `Ctx` bytes 0 to 47 instead of 0 to 63. The steps `RootPubStepN` etc. are
`RootPubStep` etc. over them; the proofs are generated copies of `root_pub`, `sub_pub`, `leaf_pub`
(files `PubNChild` ... `PubNSub`, script `scratchpad/agent-riscv64/htrp/gen.py`). -/

namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference

/-- The `Ctx` fields at `c` agree when its first 48 bytes agree. -/
theorem ctx_fields_frame48 {m m' : Memory} {c : Nat} (hs : SameBytes m m' c 48) :
    ctxNodes m' c = ctxNodes m c ∧ ctxFields m' c = ctxFields m c ∧ ctxWrite m' c = ctxWrite m c ∧
      ctxEnd m' c = ctxEnd m c ∧ ctxSha m' c = ctxSha m c ∧ ctxZero m' c = ctxZero m c :=
  ⟨u64At_same (sb_sub hs (Nat.le_refl c) (by omega)), u64_in hs 8 (by omega), u64_in hs 16 (by omega),
    u64_in hs 24 (by omega), u64_in hs 32 (by omega), u64_in hs 40 (by omega)⟩

end Ssz.Proofs.Reference.Frame

namespace Ssz.RISCV64.MerkleRec

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0 (slotSpan SlotValid)
open Ssz.Contract (Isa)
open Ssz.RISCV64 (Routine Event runCall)
open Ssz.RISCV64.Machine (Env Bytes Address accesses)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree sameBytes_of_agree)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.LevelRootCall (stArgs)

/-- `ssz_level_root`: the bytes the trace may depend on (`Ctx` bytes 0 to 47). -/
def RdRn (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 48 p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
    Within a.level 80 p ∨ slotSpan (descriptorAt m a.desc) m a.node a.slot p

/-- `ssz_subtree_root`. -/
def RdSn (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 48 p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
    Within a.level 80 p ∨ Within a.range 16 p ∨ slotSpan (descriptorAt m a.desc) m a.node a.slot p

/-- `ssz_level_leaf`. -/
def RdLn (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 48 p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
    Within a.level 80 p ∨ Within a.index 8 p ∨ slotSpan (descriptorAt m a.desc) m a.node a.slot p

theorem within48 {x : Nat} {p : Address} (h : Within x 48 p) : Within x 64 p := by
  unfold Within at *; omega

theorem rdRn_readable (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) (p : Address) (h : RdRn m a p) :
    Ssz.Contract.LevelRoot.readable m a p := by
  rcases h with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (within48 h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr h)

theorem rdSn_readable (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) (p : Address) (h : RdSn m a p) :
    Ssz.Contract.SubtreeRoot.readable m a p := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (within48 h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdLn_readable (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) (p : Address) (h : RdLn m a p) :
    Ssz.Contract.LevelLeaf.readable m a p := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (within48 h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Two memories that agree on the descriptor, the first 48 `Ctx` bytes and a slot's value have
the same descriptor bytes, zero roots and slot span. -/
theorem shared_sameNw {m₁ m₂ : Bytes} {ctx d i : Nat} {s : SlotRef} (hv : DescriptorValid m₁ d)
    (hs : SlotValid (descriptorAt m₁ d) m₁ i s) (hc : ctx + 64 ≤ 2 ^ 64)
    (hd : ∀ p, descriptorBytes m₁ d p → m₁ p = m₂ p) (hx : ∀ p, Within ctx 48 p → m₁ p = m₂ p)
    (hsp : ∀ p, slotSpan (descriptorAt m₁ d) m₁ i s p → m₁ p = m₂ p) :
    descriptorBytes m₂ d = descriptorBytes m₁ d ∧ ctxZero m₂ ctx = ctxZero m₁ ctx ∧
      slotSpan (descriptorAt m₂ d) m₂ i s = slotSpan (descriptorAt m₁ d) m₁ i s := by
  have hS : SlotAgree m₁ m₂ d i s := ⟨hv, hs, fun p hp => (hd p hp).symm, fun p hp => (hsp p hp).symm⟩
  refine ⟨?_, (Ssz.Proofs.Reference.Frame.ctx_fields_frame48
    (sameBytes_of_agree (fun p hp => (hx p hp).symm) (by omega))).2.2.2.2.2, hS.slotSame.span⟩
  funext p
  unfold descriptorBytes
  rw [hS.same.size]

/-- `RdRn` is the same set for two memories that agree on it. -/
theorem rdRn_eq {m₁ m₂ : Bytes} {a : Ssz.Contract.LevelRoot.Args} (ent : Ssz.Contract.LevelRoot.entry m₁ a)
    (ag : ∀ p, RdRn m₁ a p → m₁ p = m₂ p) : RdRn m₂ a = RdRn m₁ a := by
  have cF := ent.1.2.2.1
  unfold Fits at cF
  obtain ⟨h1, h2, h3⟩ := shared_sameNw (ctx := a.ctx) ent.1.1 ent.2.1.1 cF (fun p hp => ag p (Or.inl hp))
    (fun p hp => ag p (Or.inr (Or.inl hp))) (fun p hp => ag p (Or.inr (Or.inr (Or.inr (Or.inr hp)))))
  funext p
  unfold RdRn
  rw [h1, h2, h3]

abbrev PubRn (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Prop :=
  PubAt Ssz.Contract.LevelRoot.spec Image.ssz_level_root Root.args RdRn b m a
abbrev PubSn (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Prop :=
  PubAt Ssz.Contract.SubtreeRoot.spec Image.ssz_subtree_root Sub.args RdSn b m a
abbrev PubLn (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Prop :=
  PubAt Ssz.Contract.LevelLeaf.spec Image.ssz_level_leaf Leaf.args RdLn b m a

end Ssz.RISCV64.MerkleRec

namespace Ssz.RISCV64.ssz_hash_tree_root.PubT

open Ssz.Layout
open Ssz.Contract.L0
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.LevelRootCall (stArgs)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Tight

/-- The two-run step of `ssz_level_root` over the narrow sets. -/
def RootPubStepN : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelRoot.Args), Ssz.Contract.LevelRoot.entry m a →
    144 + 576 ≤ b → b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a →
    (∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc (stArgs a r)) →
    (∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
      PubSn (b - 144) mc (stArgs a r)) →
    PubRn b m a

/-- The two-run step of `ssz_subtree_root` at the tight bound. -/
def SubPubStepN : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args), Ssz.Contract.SubtreeRoot.entry m a →
    subT (lvS m a) ≤ b → b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac) →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc → PubLn (b - 128) mc ac) →
    PubSn b m a

/-- The two-run step of `ssz_level_leaf`. -/
def LeafPubStepN : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry m a →
    128 + 96 ≤ b → b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a →
    ((Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked → ∀ mc,
      Ssz.Contract.LevelRoot.entry mc (ssz_level_leaf.rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine (b - 96)) mc (ssz_level_leaf.rootArgs m a)) →
    ((Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked → ∀ mc,
      Ssz.Contract.LevelRoot.entry mc (ssz_level_leaf.rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      PubRn (b - 96) mc (ssz_level_leaf.rootArgs m a)) →
    PubLn b m a

/-- The two-run statement below measure `n`, at the tight bounds. -/
def QPT (n : Nat) : Prop :=
  (∀ m a b, Ssz.Contract.LevelRoot.entry m a → muR m a < n → rootT (lvR m a) ≤ b →
      b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a → PubRn b m a) ∧
  (∀ m a b, Ssz.Contract.SubtreeRoot.entry m a → muS m a < n → subT (lvS m a) ≤ b →
      b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a → PubSn b m a) ∧
  (∀ m a b, Ssz.Contract.LevelLeaf.entry m a → muL m a < n → leafT (lvL m a) ≤ b →
      b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a → PubLn b m a)

end Ssz.RISCV64.ssz_hash_tree_root.PubT
