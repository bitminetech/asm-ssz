import SszProofs.ARM64.MerkleRec

/-!
The two-run frame of `publicTrace` for `ssz_level_root`, `ssz_subtree_root` and
`ssz_level_leaf` (asm-standard section 8).

- `SameEv sha evs₁ evs₂`: two event lists of the same length whose asm-ssz events
  (`own`: outside `crypto_sha256`) are equal. Two runs with `SameEv` and the same
  public entry project to the same reads, writes, calls and step count (`project_same`).
- `RdR`, `RdS`, `RdL`: the narrow readable sets of the induction: the descriptor,
  the `Ctx`, the `sha` ByteList header (24 bytes, not its input bytes, which every
  hash call rewrites), the zero roots, the first 80 bytes of `level` (bytes 80..96
  are never read and may be unwritten work bytes of a caller), the range or index
  word, and the slot's value. Each is inside the contract's `readable`.
- `PubAt adm entry Rd m₁ a`: two entries admissible for the same arguments, with the
  same placement and stack pointer, whose memories agree on `Rd`, have walks with
  `SameEv`. Only the placement and SP are asked equal: registers that are not
  arguments may differ between the two runs at a later call.
- `QP n`: `PubAt` for the four at every measure below `n` (`MeasureP.measure4`). `jointPub` proves it
  from the four step statements `RootPubStep`, `ProgPubStep`, `SubPubStep`, `LeafPubStep`; `PubS` also concludes `LvEq`.
- The Ctx agreement is narrow: `ctxRd c p` = the first 48 bytes of the `Ctx` except the 8 bytes at
  `c + 24` (no code reads the others), so every caller that writes no more than those can use it.
- `publicTrace_root_of` and its kin: the contracts' `PublicTrace` from `∀ n, QP n`.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite.MeasureP

/-! ## Equal observations -/

/-- An event outside `crypto_sha256`. -/
def ownS (sha : BitVec 64) (ev : Event) : Bool := !decide ((ev.pc - sha).toNat < 896)

theorem own_eq (e : Env) : own e = ownS e.sha := rfl

/-- The same length and the same asm-ssz events. -/
def SameEv (sha : BitVec 64) (a b : List Event) : Prop :=
  a.length = b.length ∧ a.filter (ownS sha) = b.filter (ownS sha)

theorem SameEv.refl (sha : BitVec 64) (a : List Event) : SameEv sha a a := ⟨rfl, rfl⟩

theorem SameEv.append {sha : BitVec 64} {a b c d : List Event} (h1 : SameEv sha a b) (h2 : SameEv sha c d) :
    SameEv sha (a ++ c) (b ++ d) := by
  obtain ⟨l1, f1⟩ := h1
  obtain ⟨l2, f2⟩ := h2
  refine ⟨by simp only [List.length_append, l1, l2], by simp only [List.filter_append, f1, f2]⟩

theorem SameEv.cons {sha : BitVec 64} (ev : Event) {a b : List Event} (h : SameEv sha a b) :
    SameEv sha (ev :: a) (ev :: b) := by
  have := (SameEv.refl sha [ev]).append h
  simpa only [List.singleton_append] using this

theorem SameEv.of_eq {sha : BitVec 64} {a b : List Event} (h : a = b) : SameEv sha a b := by
  subst h; exact SameEv.refl sha a

/-- Two lists of `crypto_sha256` events of the same length. -/
theorem SameEv.sha_events {sha : BitVec 64} {a b : List Event} (len : a.length = b.length)
    (ha : ∀ ev ∈ a, (ev.pc - sha).toNat < 896) (hb : ∀ ev ∈ b, (ev.pc - sha).toNat < 896) : SameEv sha a b := by
  refine ⟨len, ?_⟩
  have z : ∀ l : List Event, (∀ ev ∈ l, (ev.pc - sha).toNat < 896) → l.filter (ownS sha) = [] := by
    intro l hl
    rw [List.filter_eq_nil_iff]
    intro ev hev
    simp only [ownS, decide_eq_true (hl ev hev), Bool.not_true]
    decide
  rw [z a ha, z b hb]

theorem dataBytes_same {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) {evs₁ evs₂ : List Event}
    (h : SameEv e₁.sha evs₁ evs₂) (w : Bool) : dataBytes e₁ w evs₁ = dataBytes e₂ w evs₂ := by
  rw [dataBytes_congr pub w evs₁]
  have hs : e₁.sha = e₂.sha := pub.2.1
  unfold dataBytes
  rw [own_eq, ← hs, h.2]

theorem calls_same {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) {evs₁ evs₂ : List Event}
    (h : SameEv e₁.sha evs₁ evs₂) : calls e₁ evs₁ = calls e₂ evs₂ := by
  rw [calls_congr pub evs₁]
  have hs : e₁.sha = e₂.sha := pub.2.1
  unfold calls
  rw [own_eq, ← hs, h.2]

/-- Two runs with the same public entry and `SameEv` project alike. -/
theorem project_same {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) {f₁ f₂ : Arm64.State} {evs₁ evs₂ : List Event}
    (h : SameEv e₁.sha evs₁ evs₂) :
    (project e₁ f₁ evs₁).reads = (project e₂ f₂ evs₂).reads ∧
      (project e₁ f₁ evs₁).writes = (project e₂ f₂ evs₂).writes ∧
      (project e₁ f₁ evs₁).calls = (project e₂ f₂ evs₂).calls ∧
      (project e₁ f₁ evs₁).steps = (project e₂ f₂ evs₂).steps := by
  rw [project_reads, project_reads, project_writes, project_writes, project_calls, project_calls,
    project_steps, project_steps, dataBytes_same pub h, dataBytes_same pub h, calls_same pub h]
  exact ⟨rfl, rfl, rfl, h.1⟩

/-! ## The narrow readable sets -/

/-- The `Ctx` bytes the code reads: the first 48 bytes except the 8 bytes at `c + 24`. -/
def ctxRd (c : Nat) (p : Address) : Prop := Ssz.Layout.Within c 48 p ∧ ¬Ssz.Layout.Within (c + 24) 8 p

/-- The shared bytes every run of the four reads: the descriptor, the narrow `Ctx`, the `sha`
ByteList header and the zero roots. -/
def pubShared (m : Bytes) (ctx d : Nat) (p : Address) : Prop :=
  descriptorBytes m d p ∨ ctxRd ctx p ∨ Ssz.Layout.Within (ctxSha m ctx) 24 p ∨ Ssz.Layout.Within (ctxZero m ctx) (65 * 32) p

def RdR (m : Bytes) (a : LevelRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨ Ssz.Contract.L0.slotSpan (LevelRoot.D m a) m a.node a.slot p

def RdP (m : Bytes) (a : ProgressiveRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨ Ssz.Layout.Within a.range 16 p ∨
    Ssz.Contract.L0.slotSpan (ProgressiveRoot.D m a) m a.node a.slot p

def RdS (m : Bytes) (a : SubtreeRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨ Ssz.Layout.Within a.range 16 p ∨
    Ssz.Contract.L0.slotSpan (SubtreeRoot.D m a) m a.node a.slot p

def RdL (m : Bytes) (a : LevelLeaf.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨ Ssz.Layout.Within a.index 8 p ∨
    Ssz.Contract.L0.slotSpan (LevelLeaf.D m a) m a.node a.slot p

theorem pubShared_shared {m : Bytes} {ctx d : Nat} {p : Address} (h : pubShared m ctx d p) :
    Ssz.Contract.L0.sharedReads m ctx d p := by
  unfold Ssz.Contract.L0.sharedReads
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by have := h.1; unfold Ssz.Layout.Within at *; omega))
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem within80 {l : Nat} {p : Address} (h : Ssz.Layout.Within l 80 p) : Ssz.Layout.Within l levelSize p := by
  unfold Ssz.Layout.Within at *; unfold levelSize; omega

theorem rdR_readable {m : Bytes} {a : LevelRoot.Args} {p : Address} (h : RdR m a p) : LevelRoot.readable m a p := by
  unfold LevelRoot.readable
  rcases h with h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr h)

theorem rdP_readable {m : Bytes} {a : ProgressiveRoot.Args} {p : Address} (h : RdP m a p) :
    ProgressiveRoot.readable m a p := by
  unfold ProgressiveRoot.readable
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdS_readable {m : Bytes} {a : SubtreeRoot.Args} {p : Address} (h : RdS m a p) :
    SubtreeRoot.readable m a p := by
  unfold SubtreeRoot.readable
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdL_readable {m : Bytes} {a : LevelLeaf.Args} {p : Address} (h : RdL m a p) :
    LevelLeaf.readable m a p := by
  unfold LevelLeaf.readable
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## The two-run statement -/

/-- Two admissible entries for the arguments `a`, with the same placement and SP and
memories that agree on `Rd m₁ a`, have walks with the same observations. -/
def PubAt {Args : Type} (adm : Env → Bytes → Args → Prop) (entry : Bytes → Args → Prop)
    (Rd : Bytes → Args → Address → Prop) (m₁ : Bytes) (a : Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Arm64.State) (evs₁ evs₂ : List Event),
    entry m₂ a → adm e₁ m₁ a → adm e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, Rd m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ →
    SameEv e₁.sha evs₁ evs₂

abbrev PubR (m : Bytes) (a : LevelRoot.Args) : Prop := PubAt rootM.admissible LevelRoot.entry RdR m a
/-- The two final memories agree on the 80 bytes of the level (the walk fields included). -/
def LvEq (level : Nat) (f₁ f₂ : Arm64.State) : Prop :=
  ∀ p : Address, Ssz.Layout.Within level 80 p → f₁.mem.read8 p = f₂.mem.read8 p

/-- `PubAt` for `ssz_subtree_root` with one more conclusion: the level's 80 bytes (walk fields
included) are equal in the two final memories, which later spine turns of `ssz_progressive_root`
read. -/
def PubS (m₁ : Bytes) (a : SubtreeRoot.Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Arm64.State) (evs₁ evs₂ : List Event),
    SubtreeRoot.entry m₂ a → subM.admissible e₁ m₁ a → subM.admissible e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, RdS m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ →
    SameEv e₁.sha evs₁ evs₂ ∧ LvEq a.level f₁ f₂
abbrev PubL (m : Bytes) (a : LevelLeaf.Args) : Prop := PubAt leafM.admissible LevelLeaf.entry RdL m a

/-- `PubAt` for `ssz_progressive_root` with the level's 80 bytes equal in the two final memories (as
`PubS`): `ssz_build_proof` calls `ssz_subtree_root` and `ssz_child_level` on the same level after it. -/
def PubP (m₁ : Bytes) (a : ProgressiveRoot.Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Arm64.State) (evs₁ evs₂ : List Event),
    ProgressiveRoot.entry m₂ a → progM.admissible e₁ m₁ a → progM.admissible e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, RdP m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ →
    SameEv e₁.sha evs₁ evs₂ ∧ LvEq a.level f₁ f₂
/-- The induction statement of the two-run proof. -/
def QP (n : Nat) : Prop :=
  (∀ m a, LevelRoot.entry m a → measure4 (LevelRoot.D m a) a.node .root < n → PubR m a) ∧
  (∀ m a, ProgressiveRoot.entry m a → measure4 (ProgressiveRoot.D m a) a.node .progressive < n → PubP m a) ∧
  (∀ m a, SubtreeRoot.entry m a → measure4 (SubtreeRoot.D m a) a.node .subtree < n → PubS m a) ∧
  (∀ m a, LevelLeaf.entry m a → measure4 (LevelLeaf.D m a) a.node .leaf < n → PubL m a)

/-- The step of `ssz_level_root`: from its subtree and progressive calls at a smaller measure. -/
def RootPubStep : Prop :=
  ∀ m a, LevelRoot.entry m a →
    (∀ m' a', SubtreeRoot.entry m' a' →
      measure4 (SubtreeRoot.D m' a') a'.node .subtree < measure4 (LevelRoot.D m a) a.node .root → PubS m' a') →
    (∀ m' a', ProgressiveRoot.entry m' a' →
      measure4 (ProgressiveRoot.D m' a') a'.node .progressive < measure4 (LevelRoot.D m a) a.node .root →
      PubP m' a') →
    PubR m a

/-- The step of `ssz_progressive_root`: from its subtree calls at a smaller measure. -/
def ProgPubStep : Prop :=
  ∀ m a, ProgressiveRoot.entry m a →
    (∀ m' a', SubtreeRoot.entry m' a' →
      measure4 (SubtreeRoot.D m' a') a'.node .subtree <
        measure4 (ProgressiveRoot.D m a) a.node .progressive → PubS m' a') →
    PubP m a

/-- The step of `ssz_subtree_root`: from its leaf calls at a smaller measure. -/
def SubPubStep : Prop :=
  ∀ m a, SubtreeRoot.entry m a →
    (∀ m' a', LevelLeaf.entry m' a' →
      measure4 (LevelLeaf.D m' a') a'.node .leaf < measure4 (SubtreeRoot.D m a) a.node .subtree → PubL m' a') →
    PubS m a

/-- The step of `ssz_level_leaf`: from its child root call at a smaller measure. -/
def LeafPubStep : Prop :=
  ∀ m a, LevelLeaf.entry m a →
    (∀ m' a', LevelRoot.entry m' a' →
      measure4 (LevelRoot.D m' a') a'.node .root < measure4 (LevelLeaf.D m a) a.node .leaf → PubR m' a') →
    PubL m a

theorem jointPub (hr : RootPubStep) (hp : ProgPubStep) (hs : SubPubStep) (hl : LeafPubStep) : ∀ n, QP n
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihR, ihP, ihS, ihL⟩ := jointPub hr hp hs hl n
    refine ⟨fun m a he hn => ?_, fun m a he hn => ?_, fun m a he hn => ?_, fun m a he hn => ?_⟩
    · exact hr m a he (fun m' a' he' lt => ihS m' a' he' (by omega))
        (fun m' a' he' lt => ihP m' a' he' (by omega))
    · exact hp m a he fun m' a' he' lt => ihS m' a' he' (by omega)
    · exact hs m a he fun m' a' he' lt => ihL m' a' he' (by omega)
    · exact hl m a he fun m' a' he' lt => ihR m' a' he' (by omega)

/-! ## The contracts' `PublicTrace` -/

theorem publicTrace_root_of (q : ∀ n, QP n) :
    LevelRoot.spec.PublicTrace (machine LevelRoot.spec 1216 rootArgs) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := (q _).1 m₁ a he₁ (Nat.lt_succ_self _) _ _ m₂ f₁ f₂ evs₁ evs₂ he₂
    (adm_lift adm₁ (root_stackT he₁).2) (adm_lift adm₂ (root_stackT he₂).2)
    pub.1 pub.2.1 pub.2.2.2.2.1 (fun p hp => agree p (rdR_readable hp) (fun h => h)) w₁ w₂
  exact project_same pub h

theorem publicTrace_prog_of (q : ∀ n, QP n) :
    ProgressiveRoot.spec.PublicTrace (machine ProgressiveRoot.spec 1920 progArgs) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := ((q _).2.1 m₁ a he₁ (Nat.lt_succ_self _) _ _ m₂ f₁ f₂ evs₁ evs₂ he₂
    (adm_lift adm₁ (prog_stackT he₁).2) (adm_lift adm₂ (prog_stackT he₂).2)
    pub.1 pub.2.1 pub.2.2.2.2.1 (fun p hp => agree p (rdP_readable hp) (fun h => h)) w₁ w₂).1
  exact project_same pub h

theorem publicTrace_sub_of (q : ∀ n, QP n) :
    SubtreeRoot.spec.PublicTrace (machine SubtreeRoot.spec 1424 subArgs) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := ((q _).2.2.1 m₁ a he₁ (Nat.lt_succ_self _) _ _ m₂ f₁ f₂ evs₁ evs₂ he₂
    (adm_lift adm₁ (sub_stackT he₁).2) (adm_lift adm₂ (sub_stackT he₂).2)
    pub.1 pub.2.1 pub.2.2.2.2.1 (fun p hp => agree p (rdS_readable hp) (fun h => h)) w₁ w₂).1
  exact project_same pub h

theorem publicTrace_leaf_of (q : ∀ n, QP n) :
    LevelLeaf.spec.PublicTrace (machine LevelLeaf.spec 976 leafArgs) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have h := (q _).2.2.2 m₁ a he₁ (Nat.lt_succ_self _) _ _ m₂ f₁ f₂ evs₁ evs₂ he₂
    (adm_lift adm₁ (leaf_stackT he₁).2) (adm_lift adm₂ (leaf_stackT he₂).2)
    pub.1 pub.2.1 pub.2.2.2.2.1 (fun p hp => agree p (rdL_readable hp) (fun h => h)) w₁ w₂
  exact project_same pub h

end Ssz.ARM64.MerkleRec
