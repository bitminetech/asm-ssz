import SszProofs.X86_64.MerkleRecPub
import SszProofs.X86_64.MerkleRecDefs

/-! The statement of the two-run joint induction (`QP`) of the three recursive Merkle helpers,
and its lift to the contracts' `Spec.PublicTrace`.

`PubAt M entry Rd m₁ a`: two finished runs of machine `M` (cumulative stack bound), from
entries with the same public state, whose memories agree on the bytes `Rd m₁ a`, have the
same reads, writes, calls and step count (`SameRun`).

`Rd` is narrower than the contracts' `readable`: the descriptor, the `Ctx`, the zero roots,
the first 80 bytes of `level` (the `Level` fields; bytes 80 to 96 of a child `Level` are
leaf work bytes nobody writes), the index or range word, and the slot's span; not the `sha`
ByteList (its input bytes are rewritten by every hash call with contents no contract states).

`pub_lift`: a `PubAt` at a smaller bound function `b` gives the contract's `PublicTrace` at
the contract bound: shrink both entries to `b` (same traces), the data bytes at the contract
bound are a filter of those at `b`. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference

/-- The bytes besides the function's own buffers that the trace may depend on. -/
def ctxRd (c : Nat) (p : Address) : Prop := Within c 48 p ∧ ¬Within (c + 24) 8 p

def pubShared (m : Bytes) (ctx d : Nat) (p : Address) : Prop :=
  descriptorBytes m d p ∨ ctxRd ctx p ∨ Within (ctxZero m ctx) (65 * 32) p

def RdL (m : Bytes) (a : LevelLeaf.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.index 8 p ∨
    slotSpan (LevelLeaf.D m a) m a.node a.slot p

def RdS (m : Bytes) (a : SubtreeRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.range 16 p ∨
    slotSpan (SubtreeRoot.D m a) m a.node a.slot p

def RdP (m : Bytes) (a : ProgressiveRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.range 16 p ∨
    slotSpan (ProgressiveRoot.D m a) m a.node a.slot p

def RdR (m : Bytes) (a : LevelRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ slotSpan (LevelRoot.D m a) m a.node a.slot p

theorem pubShared_shared {m : Bytes} {ctx d : Nat} {p : Address} (h : pubShared m ctx d p) : sharedReads m ctx d p := by
  rcases h with h | h | h
  · exact Or.inl h
  · obtain ⟨h1, _⟩ := h
    exact Or.inr (Or.inl ⟨by unfold Within at *; omega, by unfold Within at *; omega⟩)
  · exact Or.inr (Or.inr (Or.inr h))

theorem within_80 {l : Nat} {p : Address} (h : Within l 80 p) : Within l levelSize p := by
  unfold Within at *; unfold levelSize; omega

theorem rdL_readable {m : Bytes} {a : LevelLeaf.Args} {p : Address} (h : RdL m a p) : LevelLeaf.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within_80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdS_readable {m : Bytes} {a : SubtreeRoot.Args} {p : Address} (h : RdS m a p) : SubtreeRoot.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within_80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdP_readable {m : Bytes} {a : ProgressiveRoot.Args} {p : Address} (h : RdP m a p) : ProgressiveRoot.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within_80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdR_readable {m : Bytes} {a : LevelRoot.Args} {p : Address} (h : RdR m a p) : LevelRoot.readable m a p := by
  rcases h with h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within_80 h))
  · exact Or.inr (Or.inr h)

section
variable {Args : Type}

/-- Two runs of the machine of routine `r` at `m₁` and any `m₂` that agrees on `Rd m₁ a` have
the same trace. Only the placement, the entry RSP and the stack bound must agree (`SameEnv`):
the admissible entry fixes the RIP, the direction flag and the argument registers, and unused
argument registers (R9 of a five-argument call after an earlier call) may differ. -/
def PubAt (r : Routine) (argsOf : Args → List Nat) (b : Bytes → Args → Nat) (R W : Bytes → Args → Address → Prop)
    (entry : Bytes → Args → Prop) (Rd : Bytes → Args → Address → Prop) (m₁ : Bytes) (a : Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Cpu) (r₁ r₂ : Ssz.Contract.Run), entry m₂ a →
    (Machine.machine r argsOf b R W).admissible e₁ m₁ a → (Machine.machine r argsOf b R W).admissible e₂ m₂ a →
    SameEnv e₁ e₂ → (∀ p, Rd m₁ a p → m₁ p = m₂ p) → Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ → SameRun r₁ r₂

/-- `PubAt`, and in addition the 80 bytes of `lv a` (the `Level` fields) agree in the two final states:
the next turn of the caller reads the walk fields the callee updated. -/
def PubAtLv (r : Routine) (argsOf : Args → List Nat) (b : Bytes → Args → Nat) (R W : Bytes → Args → Address → Prop)
    (entry : Bytes → Args → Prop) (Rd : Bytes → Args → Address → Prop) (lv : Args → Nat) (m₁ : Bytes) (a : Args) :
    Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Cpu) (r₁ r₂ : Ssz.Contract.Run), entry m₂ a →
    (Machine.machine r argsOf b R W).admissible e₁ m₁ a → (Machine.machine r argsOf b R W).admissible e₂ m₂ a →
    SameEnv e₁ e₂ → (∀ p, Rd m₁ a p → m₁ p = m₂ p) → Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ →
    SameRun r₁ r₂ ∧ ∀ p, Within (lv a) 80 p → f₁.mem.read p = f₂.mem.read p

theorem PubAtLv.toPubAt {r : Routine} {argsOf : Args → List Nat} {b : Bytes → Args → Nat}
    {R W : Bytes → Args → Address → Prop} {entry : Bytes → Args → Prop} {Rd : Bytes → Args → Address → Prop}
    {lv : Args → Nat} {m₁ : Bytes} {a : Args} (h : PubAtLv r argsOf b R W entry Rd lv m₁ a) :
    PubAt r argsOf b R W entry Rd m₁ a :=
  fun e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent adm₁ adm₂ same ag x₁ x₂ => (h e₁ e₂ m₂ f₁ f₂ r₁ r₂ ent adm₁ adm₂ same ag x₁ x₂).1

/-- A finished run from a shrunk entry: the same trace. -/
theorem exec_shrink {e : Env} {f : Cpu} {run : Ssz.Contract.Run} (n : Nat) (ex : Exec e f run) :
    ∃ trace, run = project e f trace ∧ Exec (shrink e n) f (project (shrink e n) f trace) := by
  obtain ⟨trace, r, c, rfl⟩ := ex
  exact ⟨trace, rfl, trace, r, c, rfl⟩

/-- `PubAt` at the bound function `b` gives the contract's `PublicTrace` at the contract bound. -/
theorem pub_lift {spec : Ssz.Contract.Spec Args} {r : Routine} {argsOf : Args → List Nat}
    {b : Bytes → Args → Nat} {Rd : Bytes → Args → Address → Prop}
    (hb : ∀ m a, spec.entry m a → b m a ≤ spec.stackBound .x86_64 m a)
    (hsame : ∀ m₁ m₂ a, spec.entry m₁ a → (∀ p, spec.readable m₁ a p → m₁ p = m₂ p) → b m₂ a = b m₁ a)
    (hcontract : ∀ m₁ m₂ a, spec.entry m₁ a → (∀ p, spec.readable m₁ a p → m₁ p = m₂ p) →
      spec.stackBound .x86_64 m₂ a = spec.stackBound .x86_64 m₁ a)
    (hrd : ∀ m a p, Rd m a p → spec.readable m a p)
    (hsecret : ∀ m a p, ¬spec.secret m a p)
    (pub : ∀ m a, spec.entry m a → PubAt r argsOf b spec.readable spec.writable spec.entry Rd m a) :
    spec.PublicTrace (Machine.machine r argsOf (spec.stackBound .x86_64) spec.readable spec.writable) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  have ag : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => agree p hp (hsecret m₁ a p)
  obtain ⟨A₁, hb₁⟩ := adm₁
  obtain ⟨A₂, hb₂⟩ := adm₂
  have le₁ : b m₁ a ≤ e₁.bound := by rw [hb₁]; exact hb m₁ a ent₁
  have le₂ : b m₁ a ≤ e₂.bound := by rw [hb₂, hcontract m₁ m₂ a ent₁ ag]; exact hb m₁ a ent₁
  obtain ⟨t₁, rfl, x₁⟩ := exec_shrink (b m₁ a) ex₁
  obtain ⟨t₂, rfl, x₂⟩ := exec_shrink (b m₁ a) ex₂
  have S := pub m₁ a ent₁ (shrink e₁ (b m₁ a)) (shrink e₂ (b m₁ a)) m₂ f₁ f₂ _ _ ent₂
    ⟨admissible_shrink le₁ A₁, rfl⟩ ⟨admissible_shrink le₂ A₂, by show b m₁ a = b m₂ a; rw [hsame m₁ m₂ a ent₁ ag]⟩
    ⟨same.1, same.2.2.2.1, rfl⟩ (fun p hp => ag p (hrd m₁ a p hp)) x₁ x₂
  obtain ⟨hR, hW, hC, hS⟩ := S
  have st₁ : ∀ p, stack (shrink e₁ (b m₁ a)) p → stack e₁ p :=
    stack_shrink le₁ (by have := A₁.stackFits; omega) A₁.stackFits.2
  have st₂ : ∀ p, stack (shrink e₂ (b m₁ a)) p → stack e₂ p :=
    stack_shrink le₂ (by have := A₂.stackFits; omega) A₂.stackFits.2
  have E : SameEnv e₁ e₂ := SameEnv.of_public same
  have db : ∀ w, dataBytes e₁ w (observe e₁.cpu (t₁.map Prod.snd)) = dataBytes e₂ w (observe e₂.cpu (t₂.map Prod.snd)) := by
    intro w
    rw [dataBytes_sub (e := e₁) (ce := shrink e₁ (b m₁ a)) rfl st₁ w, dataBytes_sub (e := e₂) (ce := shrink e₂ (b m₁ a)) rfl st₂ w]
    have hd : dataBytes (shrink e₁ (b m₁ a)) w (observe (shrink e₁ (b m₁ a)).cpu (t₁.map Prod.snd)) =
        dataBytes (shrink e₂ (b m₁ a)) w (observe (shrink e₂ (b m₁ a)).cpu (t₂.map Prod.snd)) := by
      cases w
      · exact hR
      · exact hW
    have o₁ : (shrink e₁ (b m₁ a)).cpu = e₁.cpu := rfl
    have o₂ : (shrink e₂ (b m₁ a)).cpu = e₂.cpu := rfl
    rw [o₁, o₂] at hd
    rw [hd]
    apply List.filter_congr
    intro p _
    exact congrArg Bool.not (decide_eq_decide.mpr (E.stack p))
  exact ⟨db false, db true, hC, hS⟩

end

/-- The public step of `ssz_subtree_root`: `PubAt`, and the 80 `level` bytes agree in the two final states. -/
def PubS (m : Bytes) (a : SubtreeRoot.Args) : Prop :=
  PubAtLv subtree_root Sub.args bSub SubtreeRoot.readable SubtreeRoot.writable SubtreeRoot.entry RdS (fun a => a.level) m a

/-- The public step of `ssz_progressive_root`: `PubAt`, and the 80 `level` bytes agree in the two final
states (the caller calls `ssz_subtree_root` or `ssz_child_level` on the same level afterwards). -/
def PubP (m : Bytes) (a : ProgressiveRoot.Args) : Prop :=
  PubAtLv progressive_root Prog.args bProg ProgressiveRoot.readable ProgressiveRoot.writable ProgressiveRoot.entry RdP
    (fun a => a.level) m a

/-- The two-run joint statement below measure `n`, at the tight bounds of `MerkleRecDefs`. -/
def QP (n : Nat) : Prop :=
  (∀ m a, LevelLeaf.entry m a → Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelLeaf.D m a) a.node .leaf < n →
    PubAt level_leaf Leaf.args bLeaf LevelLeaf.readable LevelLeaf.writable LevelLeaf.entry RdL m a) ∧
  (∀ m a, SubtreeRoot.entry m a → Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (SubtreeRoot.D m a) a.node .subtree < n →
    PubS m a) ∧
  (∀ m a, ProgressiveRoot.entry m a → Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (ProgressiveRoot.D m a) a.node .progressive < n →
    PubP m a) ∧
  (∀ m a, LevelRoot.entry m a → Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelRoot.D m a) a.node .root < n →
    PubAt level_root Root.args bRoot LevelRoot.readable LevelRoot.writable LevelRoot.entry RdR m a)

/-- The descriptor of two memories that agree on its bytes. -/
theorem desc_agree {m₁ m₂ : Bytes} {d : Nat} (hv : DescriptorValid m₁ d)
    (ag : ∀ p, descriptorBytes m₁ d p → m₁ p = m₂ p) :
    Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m₁ d) (descriptorAt m₂ d) :=
  Ssz.Proofs.Reference.Frame.descSame_of_agree hv (fun p hp => (ag p hp).symm)

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_level_leaf
open Ssz.Contract MerkleRec

/-- `publicTrace` of `ssz_level_leaf` from the two-run joint induction. -/
theorem publicTrace_of (J : ∀ n, QP n) :
    LevelLeaf.spec.PublicTrace (Leaf.machineAt (LevelLeaf.spec.stackBound .x86_64)) :=
  pub_lift (b := bLeaf) (Rd := RdL) (fun m a ent => (leaf_stackT ent).2)
    (fun m₁ m₂ a ent ag => by
      unfold bLeaf leafLv LevelLeaf.D
      rw [levelsOf_same (desc_agree ent.1.1 (fun p hp => ag p (Or.inl (Or.inl hp))))])
    (fun _ _ _ _ _ => rfl) (fun _ _ _ h => rdL_readable h) (fun _ _ _ h => h)
    (fun m a ent => (J _).1 m a ent (Nat.lt_succ_self _))

end Ssz.X86_64.ssz_level_leaf

namespace Ssz.X86_64.ssz_subtree_root
open Ssz.Contract MerkleRec

/-- `publicTrace` of `ssz_subtree_root` from the two-run joint induction. -/
theorem publicTrace_of (J : ∀ n, QP n) :
    SubtreeRoot.spec.PublicTrace (Sub.machineAt (SubtreeRoot.spec.stackBound .x86_64)) :=
  pub_lift (b := bSub) (Rd := RdS) (fun m a ent => (sub_stackT ent).2)
    (fun m₁ m₂ a ent ag => by
      unfold bSub subLv SubtreeRoot.D
      rw [levelsOf_same (desc_agree ent.1.1 (fun p hp => ag p (Or.inl (Or.inl hp))))])
    (fun _ _ _ _ _ => rfl) (fun _ _ _ h => rdS_readable h) (fun _ _ _ h => h)
    (fun m a ent => ((J _).2.1 m a ent (Nat.lt_succ_self _)).toPubAt)

end Ssz.X86_64.ssz_subtree_root

namespace Ssz.X86_64.ssz_progressive_root
open Ssz.Contract MerkleRec

/-- `publicTrace` of `ssz_progressive_root` from the two-run joint induction. -/
theorem publicTrace_of (J : ∀ n, QP n) :
    ProgressiveRoot.spec.PublicTrace (Prog.machineAt (ProgressiveRoot.spec.stackBound .x86_64)) :=
  pub_lift (b := bProg) (Rd := RdP) (fun m a ent => (prog_stackT ent).2)
    (fun m₁ m₂ a ent ag => by
      unfold bProg progLv ProgressiveRoot.D
      rw [levelsOf_same (desc_agree ent.1.1 (fun p hp => ag p (Or.inl (Or.inl hp))))])
    (fun _ _ _ _ _ => rfl) (fun _ _ _ h => rdP_readable h) (fun _ _ _ h => h)
    (fun m a ent => ((J _).2.2.1 m a ent (Nat.lt_succ_self _)).toPubAt)

end Ssz.X86_64.ssz_progressive_root

namespace Ssz.X86_64.ssz_level_root
open Ssz.Contract MerkleRec

/-- `publicTrace` of `ssz_level_root` from the two-run joint induction. -/
theorem publicTrace_of (J : ∀ n, QP n) :
    LevelRoot.spec.PublicTrace (Root.machineAt (LevelRoot.spec.stackBound .x86_64)) :=
  pub_lift (b := bRoot) (Rd := RdR) (fun m a ent => (root_stackT ent).2)
    (fun m₁ m₂ a ent ag => by
      unfold bRoot rootLv LevelRoot.D
      rw [levelsOf_same (desc_agree ent.1.1 (fun p hp => ag p (Or.inl (Or.inl hp))))])
    (fun _ _ _ _ _ => rfl) (fun _ _ _ h => rdR_readable h) (fun _ _ _ h => h)
    (fun m a ent => (J _).2.2.2 m a ent (Nat.lt_succ_self _))

end Ssz.X86_64.ssz_level_root

namespace Ssz.X86_64.MerkleRec
open Ssz.Contract Ssz.Proofs.Reference.CallSite.MeasureP

/-- The four induction steps of the two-run joint induction: each function's `PubAt` at
measure `< n + 1` from `QP n` (its local callees are below it in the measure). -/
def LeafPubStep : Prop := ∀ n, QP n → ∀ m a, LevelLeaf.entry m a →
  measure4 (LevelLeaf.D m a) a.node .leaf < n + 1 →
  PubAt level_leaf Leaf.args bLeaf LevelLeaf.readable LevelLeaf.writable LevelLeaf.entry RdL m a

def SubPubStep : Prop := ∀ n, QP n → ∀ m a, SubtreeRoot.entry m a →
  measure4 (SubtreeRoot.D m a) a.node .subtree < n + 1 → PubS m a

def ProgPubStep : Prop := ∀ n, QP n → ∀ m a, ProgressiveRoot.entry m a →
  measure4 (ProgressiveRoot.D m a) a.node .progressive < n + 1 → PubP m a

def RootPubStep : Prop := ∀ n, QP n → ∀ m a, LevelRoot.entry m a →
  measure4 (LevelRoot.D m a) a.node .root < n + 1 →
  PubAt level_root Root.args bRoot LevelRoot.readable LevelRoot.writable LevelRoot.entry RdR m a

/-- **The two-run joint induction**, from the four steps. -/
theorem jointPub (hl : LeafPubStep) (hs : SubPubStep) (hp : ProgPubStep) (hr : RootPubStep) : ∀ n, QP n
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => ⟨hl n (jointPub hl hs hp hr n), hs n (jointPub hl hs hp hr n), hp n (jointPub hl hs hp hr n),
      hr n (jointPub hl hs hp hr n)⟩

end Ssz.X86_64.MerkleRec
