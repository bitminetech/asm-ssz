import SszProofs.ARM64.ssz_hash_tree_root.TJoint
import SszProofs.ARM64.MerkleRecPub

/-!
The two-run statement of the Merkle helpers at the tight stack bounds of `TDefs`,
with a narrow `Ctx` (48 bytes: the six words `ssz_hash_tree_root` writes; bytes 48..64
are never read and are not written by it, so two runs may differ there).

`pubSh`, `RdRn`, `RdSn`, `RdLn`: the narrow readable sets. `QPT n`: `PubAt` at
`rootMT`, `subMT`, `leafMT` below measure `n`; `jointPubT` proves it from the three
steps `RootPubStepT`, `SubPubStepT`, `LeafPubStepT`.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- The shared bytes every run reads: the descriptor, the first 48 bytes of the `Ctx`, the
`sha` ByteList header and the zero roots. -/
def pubSh (m : Bytes) (ctx d : Nat) (p : Address) : Prop :=
  descriptorBytes m d p ∨ Ssz.Layout.Within ctx 48 p ∨ Ssz.Layout.Within (ctxSha m ctx) 24 p ∨
    Ssz.Layout.Within (ctxZero m ctx) (65 * 32) p

def RdRn (m : Bytes) (a : LevelRoot.Args) (p : Address) : Prop :=
  pubSh m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨ Ssz.Contract.L0.slotSpan (LevelRoot.D m a) m a.node a.slot p

def RdSn (m : Bytes) (a : SubtreeRoot.Args) (p : Address) : Prop :=
  pubSh m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨ Ssz.Layout.Within a.range 16 p ∨
    Ssz.Contract.L0.slotSpan (SubtreeRoot.D m a) m a.node a.slot p

def RdLn (m : Bytes) (a : LevelLeaf.Args) (p : Address) : Prop :=
  pubSh m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨ Ssz.Layout.Within a.index 8 p ∨
    Ssz.Contract.L0.slotSpan (LevelLeaf.D m a) m a.node a.slot p

theorem pubSh_shared {m : Bytes} {ctx d : Nat} {p : Address} (h : pubSh m ctx d p) :
    Ssz.Contract.L0.sharedReads m ctx d p := by
  unfold Ssz.Contract.L0.sharedReads
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdRn_readable {m : Bytes} {a : LevelRoot.Args} {p : Address} (h : RdRn m a p) : LevelRoot.readable m a p := by
  unfold LevelRoot.readable
  rcases h with h | h | h
  · exact Or.inl (pubSh_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr h)

theorem rdSn_readable {m : Bytes} {a : SubtreeRoot.Args} {p : Address} (h : RdSn m a p) :
    SubtreeRoot.readable m a p := by
  unfold SubtreeRoot.readable
  rcases h with h | h | h | h
  · exact Or.inl (pubSh_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdLn_readable {m : Bytes} {a : LevelLeaf.Args} {p : Address} (h : RdLn m a p) :
    LevelLeaf.readable m a p := by
  unfold LevelLeaf.readable
  rcases h with h | h | h | h
  · exact Or.inl (pubSh_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev PubRT (m : Bytes) (a : LevelRoot.Args) : Prop := PubAt rootMT.admissible LevelRoot.entry RdRn m a
abbrev PubST (m : Bytes) (a : SubtreeRoot.Args) : Prop := PubAt subMT.admissible SubtreeRoot.entry RdSn m a
abbrev PubLT (m : Bytes) (a : LevelLeaf.Args) : Prop := PubAt leafMT.admissible LevelLeaf.entry RdLn m a

/-- The induction statement of the two-run proof at the tight bounds. -/
def QPT (n : Nat) : Prop :=
  (∀ m a, LevelRoot.entry m a → measure (LevelRoot.D m a) a.node .root < n → PubRT m a) ∧
  (∀ m a, SubtreeRoot.entry m a → measure (SubtreeRoot.D m a) a.node .subtree < n → PubST m a) ∧
  (∀ m a, LevelLeaf.entry m a → measure (LevelLeaf.D m a) a.node .leaf < n → PubLT m a)

def RootPubStepT : Prop :=
  ∀ m a, LevelRoot.entry m a →
    (∀ m' a', SubtreeRoot.entry m' a' →
      measure (SubtreeRoot.D m' a') a'.node .subtree < measure (LevelRoot.D m a) a.node .root → PubST m' a') →
    PubRT m a

def SubPubStepT : Prop :=
  ∀ m a, SubtreeRoot.entry m a →
    (∀ m' a', LevelLeaf.entry m' a' →
      measure (LevelLeaf.D m' a') a'.node .leaf < measure (SubtreeRoot.D m a) a.node .subtree → PubLT m' a') →
    PubST m a

def LeafPubStepT : Prop :=
  ∀ m a, LevelLeaf.entry m a →
    (∀ m' a', LevelRoot.entry m' a' →
      measure (LevelRoot.D m' a') a'.node .root < measure (LevelLeaf.D m a) a.node .leaf → PubRT m' a') →
    PubLT m a

theorem jointPubT (hr : RootPubStepT) (hs : SubPubStepT) (hl : LeafPubStepT) : ∀ n, QPT n
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihR, ihS, ihL⟩ := jointPubT hr hs hl n
    refine ⟨fun m a he hn => ?_, fun m a he hn => ?_, fun m a he hn => ?_⟩
    · exact hr m a he fun m' a' he' lt => ihS m' a' he' (by omega)
    · exact hs m a he fun m' a' he' lt => ihL m' a' he' (by omega)
    · exact hl m a he fun m' a' he' lt => ihR m' a' he' (by omega)

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

open Ssz.Layout Ssz.Proofs.Reference.Frame

/-- 48 bytes of agreement of a `Ctx` that fits in 64 bytes. -/
theorem sb48 {m m' : Crypto.Baseline.Memory} {a : Nat} (h : AgreeOn (Ssz.Layout.Within a 48) m m') (hf : a + 64 ≤ 2 ^ 64) :
    SameBytes m m' a 48 := sameBytes_of_agree h (by omega)

/-- The `Ctx` fields (without the unread `end` word) agree when its 48 bytes agree. -/
theorem ctx_fields_frame48 {m m' : Crypto.Baseline.Memory} {c : Nat} (hs : SameBytes m m' c 48) :
    ctxNodes m' c = ctxNodes m c ∧ ctxFields m' c = ctxFields m c ∧ ctxWrite m' c = ctxWrite m c ∧
      ctxEnd m' c = ctxEnd m c ∧ ctxSha m' c = ctxSha m c ∧ ctxZero m' c = ctxZero m c :=
  ⟨u64At_same (sb_sub hs (Nat.le_refl c) (by omega)), u64_in hs 8 (by omega), u64_in hs 16 (by omega),
    u64_in hs 24 (by omega), u64_in hs 32 (by omega), u64_in hs 40 (by omega)⟩

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

open Ssz.Layout Ssz.Proofs.Reference.Frame

/-- `L0Agree` with the first 48 bytes of the `Ctx`. -/
structure L0AgreeN (m m' : Crypto.Baseline.Memory) (c d : Nat) : Prop where
  desc : AgreeOn (descriptorBytes m d) m m'
  ctx : SameBytes m m' c 48
  sha : SameBytes m m' (ctxSha m c) 24
  zero : AgreeOn (Ssz.Layout.Within (ctxZero m c) (65 * 32)) m m'

theorem L0AgreeN_of {m m' : Crypto.Baseline.Memory} {c d : Nat} (h : Ssz.Proofs.Reference.CallSite.L0Agree m m' c d) :
    L0AgreeN m m' c d :=
  ⟨h.desc, sb_sub h.ctx (Nat.le_refl c) (by omega), h.sha, h.zero⟩

end Ssz.ARM64.MerkleRec
