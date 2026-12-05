import SszProofs.RISCV64.MerkleRecPub
import SszProofs.RISCV64.ssz_subtree_root.Main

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
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.LevelRootCall (stArgs)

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

/-- `ssz_level_root`. -/
def RdR (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 64 p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
    Within a.level 80 p ∨ slotSpan (descriptorAt m a.desc) m a.node a.slot p

/-- `ssz_subtree_root`. -/
def RdS (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 64 p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
    Within a.level 80 p ∨ Within a.range 16 p ∨ slotSpan (descriptorAt m a.desc) m a.node a.slot p

/-- `ssz_level_leaf`. -/
def RdL (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 64 p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
    Within a.level 80 p ∨ Within a.index 8 p ∨ slotSpan (descriptorAt m a.desc) m a.node a.slot p

theorem within80 {x : Nat} {p : Address} (h : Within x 80 p) : Within x levelSize p := by
  unfold Within at *; unfold levelSize; omega

theorem rdR_readable (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) (p : Address) (h : RdR m a p) :
    Ssz.Contract.LevelRoot.readable m a p := by
  rcases h with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr h)

theorem rdS_readable (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) (p : Address) (h : RdS m a p) :
    Ssz.Contract.SubtreeRoot.readable m a p := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rdL_readable (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) (p : Address) (h : RdL m a p) :
    Ssz.Contract.LevelLeaf.readable m a p := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl (within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## The per-function steps -/

abbrev PubR (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelRoot.Args) : Prop :=
  PubAt Ssz.Contract.LevelRoot.spec Image.ssz_level_root Root.args RdR b m a
abbrev PubS (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Prop :=
  PubAt Ssz.Contract.SubtreeRoot.spec Image.ssz_subtree_root Sub.args RdS b m a
abbrev PubL (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args) : Prop :=
  PubAt Ssz.Contract.LevelLeaf.spec Image.ssz_level_leaf Leaf.args RdL b m a

/-- The two-run step of `ssz_level_root`: from the callee's `EqualAt` and `PubAt` at every call
memory that keeps the descriptor. -/
def RootPubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelRoot.Args), Ssz.Contract.LevelRoot.entry m a →
    144 + 576 ≤ b → b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a →
    (∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine (b - 144)) mc (stArgs a r)) →
    (∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
      PubS (b - 144) mc (stArgs a r)) →
    PubR b m a

/-- The two-run step of `ssz_subtree_root`. -/
def SubPubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args), Ssz.Contract.SubtreeRoot.entry m a →
    subStack .riscv64 (lvS m a) ≤ b → b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac) →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc → PubL (b - 128) mc ac) →
    PubS b m a

/-- The two-run step of `ssz_level_leaf`. -/
def LeafPubStep : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry m a →
    128 + 96 ≤ b → b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a →
    ((Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked → ∀ mc,
      Ssz.Contract.LevelRoot.entry mc (ssz_level_leaf.rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine (b - 96)) mc (ssz_level_leaf.rootArgs m a)) →
    ((Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked → ∀ mc,
      Ssz.Contract.LevelRoot.entry mc (ssz_level_leaf.rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      PubR (b - 96) mc (ssz_level_leaf.rootArgs m a)) →
    PubL b m a

/-- The two-run statement below measure `n`. -/
def QP (n : Nat) : Prop :=
  (∀ m a b, Ssz.Contract.LevelRoot.entry m a → muR m a < n → rootStack .riscv64 (lvR m a) ≤ b →
      b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a → PubR b m a) ∧
  (∀ m a b, Ssz.Contract.SubtreeRoot.entry m a → muS m a < n → subStack .riscv64 (lvS m a) ≤ b →
      b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a → PubS b m a) ∧
  (∀ m a b, Ssz.Contract.LevelLeaf.entry m a → muL m a < n → leafStack .riscv64 (lvL m a) ≤ b →
      b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a → PubL b m a)

set_option maxHeartbeats 1000000 in
/-- **The two-run induction step**, with the arithmetic of `joint_succ`. -/
theorem qp_succ (hR : RootPubStep) (hS : SubPubStep) (hL : LeafPubStep) (n : Nat) (ih : QP n) : QP (n + 1) := by
  obtain ⟨ihR, ihS, ihL⟩ := ih
  obtain ⟨jR, jS, jL⟩ := joint_all subStep n
  refine ⟨?_, ?_, ?_⟩
  · -- ssz_level_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := root_stack .riscv64 ent
    have eD : Ssz.Contract.LevelRoot.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hrs := stack_root_hash .riscv64 hl1
    have hrs2 := stack_root_sub .riscv64 hl1
    have hv := ent.1.1
    have side : ∀ mc r, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r) → AgreeOn (descriptorBytes m a.desc) m mc →
        muS mc (stArgs a r) < n ∧ subStack .riscv64 (lvS mc (stArgs a r)) ≤ b - 144 ∧
        b - 144 ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (stArgs a r) := by
      intro mc r he hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      refine ⟨?_, ?_, ?_⟩
      · show measure (descriptorAt mc a.desc) a.node .subtree < n
        unfold muR at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
        rw [hw]; omega
      · show subStack .riscv64 (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; unfold lvR at hb1; simp only [frameRoot] at hrs2; omega
      · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (stArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hR b m a ent (by simp only [frameRoot, hpStack] at hrs; unfold lvR at hb1; omega) hb2
      (fun mc r he hag => ?_) (fun mc r he hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side mc r he hag
      exact jS mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side mc r he hag
      exact ihS mc _ _ he s1 s2 s3
  · -- ssz_subtree_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent
    have eD : Ssz.Contract.SubtreeRoot.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hss := stack_sub_leaf .riscv64 hl1
    have hv := ent.1.1
    have side : ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
        ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
        muL mc ac < n ∧ leafStack .riscv64 (lvL mc ac) ≤ b - 128 ∧
        b - 128 ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac := by
      intro mc ac he hd hn hag
      have hw := workNeed_agree hv hag a.node
      have hlv := levelsOf_agree hv hag a.node
      refine ⟨?_, ?_, ?_⟩
      · show measure (descriptorAt mc ac.desc) ac.node .leaf < n
        rw [hd, hn]
        unfold muS at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
        rw [hw]; omega
      · show leafStack .riscv64 (levelsOf (descriptorAt mc ac.desc) ac.node) ≤ b - 128
        rw [hd, hn, hlv]; unfold lvS at hb1; simp only [frameSub] at hss; omega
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
    obtain ⟨hl1, -⟩ := leaf_stack .riscv64 ent
    have eD : Ssz.Contract.LevelLeaf.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hlc := stack_leaf_child .riscv64 hl1
    have hv := ent.1.1
    have hLv := ent.2.1
    have hk := ent.2.2.2.2.2.2.1
    have side : (Ssz.Contract.LevelLeaf.L m a).mode ≠ modePacked → ∀ mc,
        Ssz.Contract.LevelRoot.entry mc (ssz_level_leaf.rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
        muR mc (ssz_level_leaf.rootArgs m a) < n ∧ rootStack .riscv64 (lvR mc (ssz_level_leaf.rootArgs m a)) ≤ b - 96 ∧
        b - 96 ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (ssz_level_leaf.rootArgs m a) := by
      intro hm mc he hag
      have hcl := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hLv hm hk
      have hmeas := Ssz.Proofs.Reference.CallSite.Measure.measure_leaf_root m a.desc a.node a.slot _ _ hv hLv hm hk
      have hw := workNeed_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      have hlv := levelsOf_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      have hsl := stack_leaf_root .riscv64 hcl
      refine ⟨?_, ?_, ?_⟩
      · show measure (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root < n
        unfold muL at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu hmeas ⊢
        rw [hw]
        have : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [this]; omega
      · show rootStack .riscv64 (levelsOf (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1) ≤ b - 96
        have ec : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [hlv, ec]; unfold lvL at hb1; simp only [frameLeaf] at hsl; omega
      · have e1 : Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (ssz_level_leaf.rootArgs m a) =
            Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    refine hL b m a ent (by simp only [frameLeaf, clStack] at hlc; unfold lvL at hb1; omega) hb2
      (fun hm mc he hag => ?_) (fun hm mc he hag => ?_)
    · obtain ⟨s1, s2, s3⟩ := side hm mc he hag
      exact jR mc _ _ he s1 s2 s3
    · obtain ⟨s1, s2, s3⟩ := side hm mc he hag
      exact ihR mc _ _ he s1 s2 s3

theorem qp_all (hR : RootPubStep) (hS : SubPubStep) (hL : LeafPubStep) : ∀ n, QP n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => qp_succ hR hS hL n (qp_all hR hS hL n)

/-- `ssz_level_root` `PublicTrace` at the machine of `equal`, from the three steps. -/
theorem publicTrace_root_of (hR : RootPubStep) (hS : SubPubStep) (hL : LeafPubStep) :
    Ssz.Contract.LevelRoot.spec.PublicTrace (Root.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  pub_lift rdR_readable (fun _ _ _ h => h) fun m a ent =>
    (qp_all hR hS hL (muR m a + 1)).1 m a _ ent (Nat.lt_succ_self _) (root_stack .riscv64 ent).2 (le_refl _)

/-- `ssz_subtree_root` `PublicTrace`, from the three steps. -/
theorem publicTrace_sub_of (hR : RootPubStep) (hS : SubPubStep) (hL : LeafPubStep) :
    Ssz.Contract.SubtreeRoot.spec.PublicTrace (Sub.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  pub_lift rdS_readable (fun _ _ _ h => h) fun m a ent =>
    (qp_all hR hS hL (muS m a + 1)).2.1 m a _ ent (Nat.lt_succ_self _) (sub_stack .riscv64 ent).2 (le_refl _)

/-- `ssz_level_leaf` `PublicTrace`, from the three steps. -/
theorem publicTrace_leaf_of (hR : RootPubStep) (hS : SubPubStep) (hL : LeafPubStep) :
    Ssz.Contract.LevelLeaf.spec.PublicTrace (Leaf.machine (Ssz.Contract.L0.recursiveStack .riscv64)) :=
  pub_lift rdL_readable (fun _ _ _ h => h) fun m a ent =>
    (qp_all hR hS hL (muL m a + 1)).2.2 m a _ ent (Nat.lt_succ_self _) (leaf_stack .riscv64 ent).2 (le_refl _)

end Ssz.RISCV64.MerkleRec
