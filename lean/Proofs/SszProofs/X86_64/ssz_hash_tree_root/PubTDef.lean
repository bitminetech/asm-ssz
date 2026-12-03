import SszProofs.X86_64.MerkleRecPub3
import SszProofs.X86_64.ssz_hash_tree_root.Tight

/-! The two-run joint induction of the three recursive Merkle helpers at the tight stack
bounds of `MerkleTight` (`QPT`, `jointPubT`).

`ssz_hash_tree_root` calls `ssz_level_root` at the tight bound `MerkleTight.bR`
(`MerkleTight.root`). `MerkleRec.QP` is stated at the bounds of `MerkleRec`, which are larger;
a callee environment at the tight bound is not admissible at the larger bound (the extra
stack bytes may hold data), so the two-run statement is restated at the tight bounds. The
three steps are the same proofs as `leaf_pub`, `sub_pub`, `root_pub` with the tight stack
arithmetic (files PubTRoot, PubTLeaf, PubTSub*).

The agreement sets are narrower than `RdL`, `RdS`, `RdR`: `pubSh` has the `Ctx` fields
`nodes`, `fields`, `write`, `sha` and `zero` (`ctxRd`: bytes 0..24 and 32..48), not the 64 bytes
of `SSZ_CTX_SIZE` and not the `end` field (bytes 24..32, used only by deserialize).
`ssz_hash_tree_root` writes the six fields of its `Ctx` but its proof does not carry the `end`
word past the first call; the last 16 bytes are scratch bytes it never writes, so its two runs
may differ there. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference

/-- The `Ctx` bytes the Merkle helpers read: the fields at offsets 0, 8, 16, 32, 40. -/
def ctxRd (c : Nat) (p : Address) : Prop := Within c 48 p ∧ ¬Within (c + 24) 8 p

/-- `pubShared` with the `Ctx` bytes `ctxRd`. -/
def pubSh (m : Bytes) (ctx d : Nat) (p : Address) : Prop :=
  descriptorBytes m d p ∨ ctxRd ctx p ∨ Within (ctxZero m ctx) (65 * 32) p

def RdLn (m : Bytes) (a : LevelLeaf.Args) (p : Address) : Prop :=
  pubSh m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.index 8 p ∨
    slotSpan (LevelLeaf.D m a) m a.node a.slot p

def RdSn (m : Bytes) (a : SubtreeRoot.Args) (p : Address) : Prop :=
  pubSh m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.range 16 p ∨
    slotSpan (SubtreeRoot.D m a) m a.node a.slot p

def RdRn (m : Bytes) (a : LevelRoot.Args) (p : Address) : Prop :=
  pubSh m a.ctx a.desc p ∨ Within a.level 80 p ∨ slotSpan (LevelRoot.D m a) m a.node a.slot p

theorem pubSh_shared {m : Bytes} {ctx d : Nat} {p : Address} (h : pubSh m ctx d p) : sharedReads m ctx d p := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by obtain ⟨h, -⟩ := h; unfold Within at *; omega))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdLn_readable {m : Bytes} {a : LevelLeaf.Args} {p : Address} (h : RdLn m a p) : LevelLeaf.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubSh_shared h)
  · exact Or.inr (Or.inl (within_80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdSn_readable {m : Bytes} {a : SubtreeRoot.Args} {p : Address} (h : RdSn m a p) : SubtreeRoot.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubSh_shared h)
  · exact Or.inr (Or.inl (within_80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdRn_readable {m : Bytes} {a : LevelRoot.Args} {p : Address} (h : RdRn m a p) : LevelRoot.readable m a p := by
  rcases h with h | h | h
  · exact Or.inl (pubSh_shared h)
  · exact Or.inr (Or.inl (within_80 h))
  · exact Or.inr (Or.inr h)

/-- The shared bytes of two memories that agree on them (`pubShared_frame` with 48 bytes). -/
theorem pubSh_frame {m m' : Bytes} {c d : Nat} (hv : DescriptorValid m d) (hc : c + 64 ≤ 2 ^ 64)
    (ha : Ssz.Proofs.Reference.Frame.AgreeOn (pubSh m c d) m m') : pubSh m' c d = pubSh m c d := by
  have hb := Ssz.Proofs.Reference.Frame.descriptorBytes_frame hv (ha.mono fun p hp => Or.inl hp)
  have hs : SameBytes m m' (c + 40) 8 :=
    Ssz.Proofs.Reference.Frame.sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl
      ⟨by unfold Within at *; omega, fun q => by unfold Within at *; omega⟩)) (by omega)
  have e6 : ctxZero m' c = ctxZero m c := by
    unfold ctxZero
    exact Ssz.Proofs.Reference.Frame.u64At_same (fun i hi => hs i hi)
  funext p
  unfold pubSh; rw [hb, e6]

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.MerkleTight

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference MerkleRec

/-- The two-run joint statement below measure `n`, at the tight bounds. -/
def QPT (n : Nat) : Prop :=
  (∀ m a, LevelLeaf.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D m a) a.node .leaf < n →
    PubAt level_leaf Leaf.args bL LevelLeaf.readable LevelLeaf.writable LevelLeaf.entry RdLn m a) ∧
  (∀ m a, SubtreeRoot.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (SubtreeRoot.D m a) a.node .subtree < n →
    PubAt subtree_root Sub.args bS SubtreeRoot.readable SubtreeRoot.writable SubtreeRoot.entry RdSn m a) ∧
  (∀ m a, LevelRoot.entry m a → Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D m a) a.node .root < n →
    PubAt level_root Root.args bR LevelRoot.readable LevelRoot.writable LevelRoot.entry RdRn m a)

def LeafPubStepT : Prop := ∀ n, QPT n → ∀ m a, LevelLeaf.entry m a →
  Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D m a) a.node .leaf < n + 1 →
  PubAt level_leaf Leaf.args bL LevelLeaf.readable LevelLeaf.writable LevelLeaf.entry RdLn m a

def SubPubStepT : Prop := ∀ n, QPT n → ∀ m a, SubtreeRoot.entry m a →
  Ssz.Proofs.Reference.CallSite.Measure.measure (SubtreeRoot.D m a) a.node .subtree < n + 1 →
  PubAt subtree_root Sub.args bS SubtreeRoot.readable SubtreeRoot.writable SubtreeRoot.entry RdSn m a

def RootPubStepT : Prop := ∀ n, QPT n → ∀ m a, LevelRoot.entry m a →
  Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D m a) a.node .root < n + 1 →
  PubAt level_root Root.args bR LevelRoot.readable LevelRoot.writable LevelRoot.entry RdRn m a

/-- **The two-run joint induction at the tight bounds**, from the three steps. -/
theorem jointPubT (hl : LeafPubStepT) (hs : SubPubStepT) (hr : RootPubStepT) : ∀ n, QPT n
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => ⟨hl n (jointPubT hl hs hr n), hs n (jointPubT hl hs hr n), hr n (jointPubT hl hs hr n)⟩

end Ssz.X86_64.MerkleTight
