import SszProofs.RISCV64.MerkleRecPub
import SszProofs.RISCV64.MerkleRec

/-! The two-run joint induction of the three recursive Merkle helpers on RISC-V (section 8,
confidentiality).

- `SameT base t₁ t₂`: two traces with the same accesses (raw, in order), the same calls and the
  same length.
- `PubAt spec r argsOf Rd b m₁ a`: every two finished runs of routine `r` at stack bound `b`
  from admissible entries with the same load base and `sp`, at memories `m₁`, `m₂` that meet
  the contract entry and agree on `Rd m₁ a`, are `SameT`. The arguments are the same value `a`,
  so the argument registers are the same.
- `RdR`, `RdS`, `RdL`: the bytes the trace may depend on: the descriptor, the 64 `Ctx` bytes,
  the zero roots, the first 80 bytes of `level` (its ten fields), the slot's value, and the
  `Range` (`ssz_subtree_root`) or the index word (`ssz_level_leaf`). Each lies in the contract's
  `readable`. Not in them: `level` bytes 80 to 96 (a child `Level` in a caller's work area holds
  only 80 written bytes) and the `sha` ByteList (its input bytes are rewritten by every hash).
- `pub_lift`: `PubAt` at the contract's bound for every entry gives `Spec.PublicTrace`.
- `QP n`, `jointPub`: the strong induction on the measure of `MerkleRec.Joint`, from the three
  per-function steps `RootPubStep`, `SubPubStep`, `LeafPubStep` (each takes the callee's
  `EqualAt` from `joint_all` and the callee's `PubAt` from the induction).
- `publicTrace_of`: the three contract statements from the three steps. -/

namespace Ssz.RISCV64.MerkleRec

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0 (slotSpan)
open Ssz.Contract (Isa)
open Ssz.RISCV64 (Routine Event runCall)
open Ssz.RISCV64.Machine (Env Bytes Address accesses)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Proofs.Reference.CallSite.MeasureP

/-- Two traces with the same accesses, calls and length. -/
def SameT (base : Addr) (t₁ t₂ : List Event) : Prop :=
  accesses t₁ = accesses t₂ ∧ Machine.calls base t₁ = Machine.calls base t₂ ∧ t₁.length = t₂.length

section
variable {Args : Type}

/-- Two finished runs at stack bound `b` from the same base and `sp`, at memories that agree on
`Rd m₁ a`, have the same trace. -/
def PubAt (spec : Ssz.Contract.Spec Args) (r : Routine) (argsOf : Args → List Nat)
    (Rd : Bytes → Args → Address → Prop) (b : Nat) (m₁ : Bytes) (a : Args) : Prop :=
  ∀ (m₂ : Bytes) (e₁ e₂ : Env), spec.entry m₂ a →
    Admissible r (argsOf a) b (spec.readable m₁ a) (spec.writable m₁ a) e₁ m₁ →
    Admissible r (argsOf a) b (spec.readable m₂ a) (spec.writable m₂ a) e₂ m₂ →
    e₁.base = e₂.base → e₁.cpu.reg 2 = e₂.cpu.reg 2 → (∀ p, Rd m₁ a p → m₁ p = m₂ p) →
    ∀ n₁ n₂ o₁ o₂ t₁ t₂, runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁) →
      runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂) → SameT e₁.base t₁ t₂

/-- **Lift.** `PubAt` at bound `B` for every entry gives the contract's `PublicTrace` against
the general machine at bound `B`. -/
theorem pub_lift {spec : Ssz.Contract.Spec Args} {r : Routine} {argsOf : Args → List Nat}
    {Rd : Bytes → Args → Address → Prop} {B : Nat}
    (hRd : ∀ m a p, Rd m a p → spec.readable m a p)
    (hsec : ∀ m a p, ¬spec.secret m a p)
    (h : ∀ m a, spec.entry m a → PubAt spec r argsOf Rd B m a) :
    spec.PublicTrace (MachineL.machine r argsOf B spec.readable spec.writable) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  obtain ⟨n₁, t₁, run₁, -, -, rfl⟩ := ex₁
  obtain ⟨n₂, t₂, run₂, -, -, rfl⟩ := ex₂
  obtain ⟨hacc, hcalls, hlen⟩ := h m₁ a ent₁ m₂ e₁ e₂ ent₂ adm₁ adm₂ hb hsp
    (fun p hp => agree p (hRd m₁ a p hp) (hsec m₁ a p)) n₁ n₂ _ _ t₁ t₂ run₁ run₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Footprint.dataBytes_congr hacc hsp hb
  · exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base t₁ = Machine.calls e₂.base t₂
    rw [hcalls, hb]
  · exact hlen

end

/-! ## The bytes the traces depend on -/

/-- The `Ctx` bytes the code reads: the first 48 bytes except the 8 bytes at `c + 24` (`end`). -/
def ctxRd (c : Nat) (p : Address) : Prop := Within c 48 p ∧ ¬Within (c + 24) 8 p

/-- The bytes every run of the four reads besides its own arguments: the descriptor, the narrow
`Ctx` and the zero roots. -/
def pubShared (m : Bytes) (ctx d : Nat) (p : Address) : Prop :=
  descriptorBytes m d p ∨ ctxRd ctx p ∨ Within (ctxZero m ctx) (65 * 32) p

/-- `ssz_level_root`. -/
def RdR (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ slotSpan (descriptorAt m a.desc) m a.node a.slot p

/-- `ssz_progressive_root`. -/
def RdP (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.range 16 p ∨
    slotSpan (descriptorAt m a.desc) m a.node a.slot p

/-- `ssz_subtree_root`. -/
def RdS (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.range 16 p ∨
    slotSpan (descriptorAt m a.desc) m a.node a.slot p

/-- `ssz_level_leaf`. -/
def RdL (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) (p : Address) : Prop :=
  pubShared m a.ctx a.desc p ∨ Within a.level 80 p ∨ Within a.index 8 p ∨
    slotSpan (descriptorAt m a.desc) m a.node a.slot p

theorem within80 {x : Nat} {p : Address} (h : Within x 80 p) : Within x levelSize p := by
  unfold Within at *; unfold levelSize; omega

theorem pubShared_shared {m : Bytes} {ctx d : Nat} {p : Address} (h : pubShared m ctx d p) :
    Ssz.Contract.L0.sharedReads m ctx d p := by
  unfold Ssz.Contract.L0.sharedReads
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by have := h.1; unfold Within at *; omega))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdR_readable (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) (p : Address) (h : RdR m a p) :
    Ssz.Contract.LevelRoot.readable m a p := by
  rcases h with h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr h)

theorem rdP_readable (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args) (p : Address) (h : RdP m a p) :
    Ssz.Contract.ProgressiveRoot.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdS_readable (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) (p : Address) (h : RdS m a p) :
    Ssz.Contract.SubtreeRoot.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdL_readable (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) (p : Address) (h : RdL m a p) :
    Ssz.Contract.LevelLeaf.readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (pubShared_shared h)
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## The per-function steps -/

abbrev PubR (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Prop :=
  PubAt Ssz.Contract.LevelRoot.spec Image.ssz_level_root Root.args RdR b m a
/-- `PubAt` with the walk fields of `level` equal in the two final memories (the next spine turn of
`ssz_progressive_root` reads them). -/
def PubAtLv {Args : Type} (spec : Ssz.Contract.Spec Args) (r : Routine) (argsOf : Args → List Nat)
    (Rd : Bytes → Args → Address → Prop) (lv : Args → Nat) (b : Nat) (m₁ : Bytes) (a : Args) : Prop :=
  ∀ (m₂ : Bytes) (e₁ e₂ : Env), spec.entry m₂ a →
    Admissible r (argsOf a) b (spec.readable m₁ a) (spec.writable m₁ a) e₁ m₁ →
    Admissible r (argsOf a) b (spec.readable m₂ a) (spec.writable m₂ a) e₂ m₂ →
    e₁.base = e₂.base → e₁.cpu.reg 2 = e₂.cpu.reg 2 → (∀ p, Rd m₁ a p → m₁ p = m₂ p) →
    ∀ n₁ n₂ o₁ o₂ t₁ t₂, runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁) →
      runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂) → SameT e₁.base t₁ t₂ ∧
        ∀ p, Within (lv a) 80 p → o₁.mem.read8 p = o₂.mem.read8 p

theorem PubAtLv.toPubAt {Args : Type} {spec : Ssz.Contract.Spec Args} {r : Routine} {argsOf : Args → List Nat}
    {Rd : Bytes → Args → Address → Prop} {lv : Args → Nat} {b : Nat} {m : Bytes} {a : Args}
    (h : PubAtLv spec r argsOf Rd lv b m a) : PubAt spec r argsOf Rd b m a :=
  fun m₂ e₁ e₂ ent adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂ =>
    (h m₂ e₁ e₂ ent adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂).1

abbrev PubP (b : Nat) (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args) : Prop :=
  PubAtLv Ssz.Contract.ProgressiveRoot.spec Image.ssz_progressive_root Prog.args RdP (fun a => a.level) b m a
abbrev PubS (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Prop :=
  PubAtLv Ssz.Contract.SubtreeRoot.spec Image.ssz_subtree_root Sub.args RdS (fun a => a.level) b m a
abbrev PubL (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Prop :=
  PubAt Ssz.Contract.LevelLeaf.spec Image.ssz_level_leaf Leaf.args RdL b m a

/-- The two-run step of `ssz_level_root`: from the callees' `EqualAt` and `PubAt` at every call
memory that keeps the descriptor. -/
def RootPubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelRoot.Args), Ssz.Contract.LevelRoot.entry m a →
    tR (lvR m a) ≤ b → b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a →
    (∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (LevelRootCall.stArgs a r) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc (LevelRootCall.stArgs a r)) →
    (∀ mc r, Ssz.Contract.ProgressiveRoot.entry mc (ProgressiveCall.prArgs a r) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg (Prog.machine (b - 144)) mc (ProgressiveCall.prArgs a r)) →
    (∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (LevelRootCall.stArgs a r) →
      AgreeOn (descriptorBytes m a.desc) m mc → PubS (b - 144) mc (LevelRootCall.stArgs a r)) →
    (∀ mc r, Ssz.Contract.ProgressiveRoot.entry mc (ProgressiveCall.prArgs a r) →
      AgreeOn (descriptorBytes m a.desc) m mc → PubP (b - 144) mc (ProgressiveCall.prArgs a r)) →
    PubR b m a

/-- The two-run step of `ssz_progressive_root`. -/
def ProgPubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.ProgressiveRoot.Args), Ssz.Contract.ProgressiveRoot.entry m a →
    tP (lvP m a) ≤ b → b ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a →
    (∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (ProgressiveCall.stArgs a r t) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc (ProgressiveCall.stArgs a r t)) →
    (∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (ProgressiveCall.stArgs a r t) →
      AgreeOn (descriptorBytes m a.desc) m mc → PubS (b - 144) mc (ProgressiveCall.stArgs a r t)) →
    PubP b m a

/-- The two-run step of `ssz_subtree_root`. -/
def SubPubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args), Ssz.Contract.SubtreeRoot.entry m a →
    tS (lvS m a) ≤ b → b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac) →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc → PubL (b - 128) mc ac) →
    PubS b m a

/-- The two-run step of `ssz_level_leaf` (a leaf that is neither packed nor a gap calls the child). -/
def LeafPubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry m a →
    tL (lvL m a) ≤ b → b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a →
    ((Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked →
      Ssz.Reference.childGap (descriptorAt m a.desc) (Ssz.Contract.LevelLeaf.L m a) (Ssz.Contract.LevelLeaf.idx m a) = false →
      ∀ mc, Ssz.Contract.LevelRoot.entry mc (leafRootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine (b - 96)) mc (leafRootArgs m a)) →
    ((Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked →
      Ssz.Reference.childGap (descriptorAt m a.desc) (Ssz.Contract.LevelLeaf.L m a) (Ssz.Contract.LevelLeaf.idx m a) = false →
      ∀ mc, Ssz.Contract.LevelRoot.entry mc (leafRootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      PubR (b - 96) mc (leafRootArgs m a)) →
    PubL b m a

/-- The two-run statement below measure `n`. -/
def QP (n : Nat) : Prop :=
  (∀ m a b, Ssz.Contract.LevelRoot.entry m a → muR m a < n → tR (lvR m a) ≤ b →
      b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a → PubR b m a) ∧
  (∀ m a b, Ssz.Contract.ProgressiveRoot.entry m a → muP m a < n → tP (lvP m a) ≤ b →
      b ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a → PubP b m a) ∧
  (∀ m a b, Ssz.Contract.SubtreeRoot.entry m a → muS m a < n → tS (lvS m a) ≤ b →
      b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a → PubS b m a) ∧
  (∀ m a b, Ssz.Contract.LevelLeaf.entry m a → muL m a < n → tL (lvL m a) ≤ b →
      b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a → PubL b m a)

set_option maxHeartbeats 1000000 in
/-- **The two-run induction step**, with the arithmetic of `joint_succ`. -/
theorem qp_succ (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (hR : RootPubStep) (hP : ProgPubStep) (hS : SubPubStep) (hL : LeafPubStep) (n : Nat) (ih : QP n) :
    QP (n + 1) := by
  obtain ⟨ihR, ihP, ihS, ihL⟩ := ih
  obtain ⟨jR, jP, jS, jL⟩ := joint rootS progS subS leafS n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ssz_level_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := root_stackT ent
    have hv := ent.1.1
    have hl1' : 1 ≤ levelsOf (descriptorAt m a.desc) a.node := hl1
    have hb1' : tR (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    have sideS : ∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (LevelRootCall.stArgs a r) →
        AgreeOn (descriptorBytes m a.desc) m mc →
        muS mc (LevelRootCall.stArgs a r) < n ∧ tS (lvS mc (LevelRootCall.stArgs a r)) ≤ b - 144 ∧
        b - 144 ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (LevelRootCall.stArgs a r) := by
      intro mc r he hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      have h1 := measure4_root_sub (descriptorAt m a.desc) a.node
      have h2 := stackT_root_sub hl1'
      refine ⟨?_, ?_, ?_⟩
      · show measure4 (descriptorAt mc a.desc) a.node .subtree < n
        rw [measure4_congr .subtree hw]
        unfold muR at hmu; omega
      · show tS (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; omega
      · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (LevelRootCall.stArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    have sideP : ∀ mc r, Ssz.Contract.ProgressiveRoot.entry mc (ProgressiveCall.prArgs a r) →
        AgreeOn (descriptorBytes m a.desc) m mc →
        muP mc (ProgressiveCall.prArgs a r) < n ∧ tP (lvP mc (ProgressiveCall.prArgs a r)) ≤ b - 144 ∧
        b - 144 ≤ Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 mc (ProgressiveCall.prArgs a r) := by
      intro mc r he hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      have h1 := measure4_root_prog (descriptorAt m a.desc) a.node
      have h2 := stackT_root_prog hl1'
      refine ⟨?_, ?_, ?_⟩
      · show measure4 (descriptorAt mc a.desc) a.node .progressive < n
        rw [measure4_congr .progressive hw]
        unfold muR at hmu; omega
      · show tP (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; omega
      · have e1 : Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 mc (ProgressiveCall.prArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hR b m a ent hb1 hb2 (fun mc r he hag => ?_) (fun mc r he hag => ?_)
      (fun mc r he hag => ?_) (fun mc r he hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := sideS mc r he hag
      exact jS mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := sideP mc r he hag
      exact jP mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := sideS mc r he hag
      exact ihS mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := sideP mc r he hag
      exact ihP mc _ _ he s1 s2 s3
  · -- ssz_progressive_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := prog_stackT ent
    have hv := ent.1.1
    have hl1' : 1 ≤ levelsOf (descriptorAt m a.desc) a.node := hl1
    have hb1' : tP (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    have side : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (ProgressiveCall.stArgs a r t) →
        AgreeOn (descriptorBytes m a.desc) m mc →
        muS mc (ProgressiveCall.stArgs a r t) < n ∧ tS (lvS mc (ProgressiveCall.stArgs a r t)) ≤ b - 144 ∧
        b - 144 ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (ProgressiveCall.stArgs a r t) := by
      intro mc r t he hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      have h1 := measure4_prog_sub (descriptorAt m a.desc) a.node
      have h2 := stackT_prog_sub hl1'
      refine ⟨?_, ?_, ?_⟩
      · show measure4 (descriptorAt mc a.desc) a.node .subtree < n
        rw [measure4_congr .subtree hw]
        unfold muP at hmu; omega
      · show tS (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; omega
      · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (ProgressiveCall.stArgs a r t) =
            Ssz.Contract.ProgressiveRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hP b m a ent hb1 hb2 (fun mc r t he hag => ?_) (fun mc r t he hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side mc r t he hag
      exact jS mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side mc r t he hag
      exact ihS mc _ _ he s1 s2 s3
  · -- ssz_subtree_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := sub_stackT ent
    have hv := ent.1.1
    have hl1' : 1 ≤ levelsOf (descriptorAt m a.desc) a.node := hl1
    have hb1' : tS (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    have side : ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
        ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
        muL mc ac < n ∧ tL (lvL mc ac) ≤ b - 128 ∧
        b - 128 ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac := by
      intro mc ac he hd hn hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      have h1 := measure4_sub_leaf (descriptorAt m a.desc) a.node
      have h2 := stackT_sub_leaf hl1'
      refine ⟨?_, ?_, ?_⟩
      · show measure4 (descriptorAt mc ac.desc) ac.node .leaf < n
        rw [hd, hn, measure4_congr .leaf hw]
        unfold muS at hmu; omega
      · show tL (levelsOf (descriptorAt mc ac.desc) ac.node) ≤ b - 128
        rw [hd, hn, hlv]; omega
      · have e1 : Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac =
            Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hS b m a ent hb1 hb2 (fun mc ac he hd hn hag => ?_) (fun mc ac he hd hn hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side mc ac he hd hn hag
      exact jL mc ac _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side mc ac he hd hn hag
      exact ihL mc ac _ he s1 s2 s3
  · -- ssz_level_leaf
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := leaf_stackT ent
    have hv := ent.1.1
    have hLv := ent.2.1
    have hk := ent.2.2.2.2.2.2.1
    have hb1' : tL (levelsOf (descriptorAt m a.desc) a.node) ≤ b := hb1
    have side : (Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked →
        Ssz.Reference.childGap (descriptorAt m a.desc) (Ssz.Contract.LevelLeaf.L m a) (Ssz.Contract.LevelLeaf.idx m a) = false →
        ∀ mc, Ssz.Contract.LevelRoot.entry mc (leafRootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
        muR mc (leafRootArgs m a) < n ∧ tR (lvR mc (leafRootArgs m a)) ≤ b - 96 ∧
        b - 96 ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (leafRootArgs m a) := by
      intro hm hg mc he hag
      have hcl : levelsOf (descriptorAt m a.desc) (LeafCall.childOf m a).1 + 1 ≤
          levelsOf (descriptorAt m a.desc) a.node :=
        Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hLv hm hk hg
      have hmeas : measure4 (descriptorAt m a.desc) (LeafCall.childOf m a).1 .root <
          measure4 (descriptorAt m a.desc) a.node .leaf :=
        Measure.measure4_leaf_root m a.desc a.node a.slot _ _ hv hLv hm hk hg
      have hw := workNeed_agree hv hag (LeafCall.childOf m a).1
      have hlv := levelsOf_agree hv hag (LeafCall.childOf m a).1
      have hsl := stackT_leaf_root hcl
      refine ⟨?_, ?_, ?_⟩
      · show measure4 (descriptorAt mc a.desc) (LeafCall.childOf m a).1 .root < n
        rw [measure4_congr .root hw]
        unfold muL at hmu; omega
      · show tR (levelsOf (descriptorAt mc a.desc) (LeafCall.childOf m a).1) ≤ b - 96
        rw [hlv]; omega
      · have e1 : Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (leafRootArgs m a) =
            Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hL b m a ent hb1 hb2 (fun hm hg mc he hag => ?_) (fun hm hg mc he hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side hm hg mc he hag
      exact jR mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side hm hg mc he hag
      exact ihR mc _ _ he s1 s2 s3

theorem qp_all (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (hR : RootPubStep) (hP : ProgPubStep) (hS : SubPubStep) (hL : LeafPubStep) : ∀ n, QP n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => qp_succ rootS progS subS leafS hR hP hS hL n (qp_all rootS progS subS leafS hR hP hS hL n)

/-- `ssz_level_root` `PublicTrace` at the machine of `equal`, from the steps. -/
theorem publicTrace_root_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (hR : RootPubStep) (hP : ProgPubStep) (hS : SubPubStep) (hL : LeafPubStep) :
    Ssz.Contract.LevelRoot.spec.PublicTrace (Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  pub_lift rdR_readable (fun _ _ _ h => h) fun m a ent =>
    (qp_all rootS progS subS leafS hR hP hS hL (muR m a + 1)).1 m a _ ent (Nat.lt_succ_self _)
      (root_stackT ent).2 (le_refl _)

theorem publicTrace_prog_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (hR : RootPubStep) (hP : ProgPubStep) (hS : SubPubStep) (hL : LeafPubStep) :
    Ssz.Contract.ProgressiveRoot.spec.PublicTrace (Prog.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  pub_lift rdP_readable (fun _ _ _ h => h) fun m a ent =>
    PubAtLv.toPubAt ((qp_all rootS progS subS leafS hR hP hS hL (muP m a + 1)).2.1 m a _ ent
      (Nat.lt_succ_self _) (prog_stackT ent).2 (le_refl _))

theorem publicTrace_sub_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (hR : RootPubStep) (hP : ProgPubStep) (hS : SubPubStep) (hL : LeafPubStep) :
    Ssz.Contract.SubtreeRoot.spec.PublicTrace (Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  pub_lift rdS_readable (fun _ _ _ h => h) fun m a ent =>
    PubAtLv.toPubAt ((qp_all rootS progS subS leafS hR hP hS hL (muS m a + 1)).2.2.1 m a _ ent
      (Nat.lt_succ_self _) (sub_stackT ent).2 (le_refl _))

theorem publicTrace_leaf_of (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (hR : RootPubStep) (hP : ProgPubStep) (hS : SubPubStep) (hL : LeafPubStep) :
    Ssz.Contract.LevelLeaf.spec.PublicTrace (Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  pub_lift rdL_readable (fun _ _ _ h => h) fun m a ent =>
    (qp_all rootS progS subS leafS hR hP hS hL (muL m a + 1)).2.2.2 m a _ ent (Nat.lt_succ_self _)
      (leaf_stackT ent).2 (le_refl _)

end Ssz.RISCV64.MerkleRec
