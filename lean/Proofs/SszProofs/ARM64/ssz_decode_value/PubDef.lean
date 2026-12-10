import SszProofs.ARM64.Bridge
import SszProofs.ARM64.ssz_decode_value.PubFootprint
import SszProofs.ARM64.ssz_decode_value.Paths
import SszProofs.ARM64.ssz_decode_value.Bound
import SszProofs.ARM64.MerkleRecPub

/-!
Shared definitions of the two-run proof of `ssz_decode_value.publicTrace` on ARM64
(`spec.PublicTrace machine`). Definitions, the assembly of the pieces and the reduction of
`PublicTrace` to the pieces. The plan and the list of pieces by Lean name are in the handoff note
(section "Public trace plan"). The shape follows `ssz_build_proof/PubDef.lean`.

- `Pr e₁ e₂ m₁ m₂ a`: two admissible entries (`Adm`, the stack grant by frames) with the same
  placement, `sha` and SP whose memories agree on the readable bytes.
- `Two e₁ e₂ t₁ u₁ t₂ u₂`: a segment of each run with equal events. `RestTwo e₁ e₂ u₁ u₂`: the
  rest of each run (to the RET of the call) with equal events. `Two.rest` prepends a segment pair.
- `RefAgree m₁ m₂ a`: the reference quantities of the two memories are equal (`refAgree`, open).
- `At5276`, `At20`, `At30`, `At31`, `At50`, `At40`, `At288`: the run specific facts at a label (the
  hypotheses of `J5276` .. `J288` that mention the state `u`). `J5276P` .. `J288P`: the label
  statements for two runs: from both runs at the label, the rest of both runs.
- `PathProP`, `PathAP` .. `PathGP`: the groups for two runs (the pair form of `PathPro`, `PathA` ..
  `PathG`); `IHypP`: the induction hypothesis (children of smaller rank, both runs).
- `rest_of_paths`, `publicTrace_of_paths`: the groups give `PublicTrace`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.Reference (DState decStep decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.ARM64.ssz_decode_value Ssz.ARM64.MerkleRec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Two entries of the pair: admissible with the stack grant by frames, the same placement, `sha`
and SP, memories that agree on the readable bytes. -/
structure Pr (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  he₁ : entry m₁ a
  he₂ : entry m₂ a
  A₁ : Adm e₁ m₁ a
  A₂ : Adm e₂ m₂ a
  base : e₁.base = e₂.base
  sha : e₁.sha = e₂.sha
  sp : e₁.state.sp = e₂.state.sp
  ag : ∀ p, DecRdN m₁ a p → m₁ p = m₂ p

/-- A segment of each run with the same own events. -/
def Two (e₁ e₂ : Env) (t₁ u₁ t₂ u₂ : State) : Prop :=
  ∃ L₁ L₂, Seg e₁.base e₁.sha (ret e₁) t₁ u₁ L₁ ∧ Seg e₂.base e₂.sha (ret e₂) t₂ u₂ L₂ ∧
    L₁ = L₂

/-- The rest of each run, to the RET of the call, with the same own events. -/
def RestTwo (e₁ e₂ : Env) (u₁ u₂ : State) : Prop :=
  ∃ f₁ f₂ L₁ L₂, Walk e₁.base e₁.sha (ret e₁) u₁ f₁ L₁ ∧ Walk e₂.base e₂.sha (ret e₂) u₂ f₂ L₂ ∧
    L₁ = L₂

section
variable {e₁ e₂ : Env}

theorem Two.nil (t₁ t₂ : State) : Two e₁ e₂ t₁ t₁ t₂ t₂ :=
  ⟨[], [], Seg.nil t₁, Seg.nil t₂, rfl⟩

theorem Two.trans {t₁ u₁ v₁ t₂ u₂ v₂ : State} (h : Two e₁ e₂ t₁ u₁ t₂ u₂) (k : Two e₁ e₂ u₁ v₁ u₂ v₂) :
    Two e₁ e₂ t₁ v₁ t₂ v₂ := by
  obtain ⟨a₁, a₂, s₁, s₂, h1⟩ := h
  obtain ⟨b₁, b₂, r₁, r₂, h2⟩ := k
  exact ⟨a₁ ++ b₁, a₂ ++ b₂, s₁.trans r₁, s₂.trans r₂, congrArg₂ List.append h1 h2⟩

theorem Two.rest {t₁ u₁ t₂ u₂ : State} (h : Two e₁ e₂ t₁ u₁ t₂ u₂) (k : RestTwo e₁ e₂ u₁ u₂) :
    RestTwo e₁ e₂ t₁ t₂ := by
  obtain ⟨a₁, a₂, s₁, s₂, h1⟩ := h
  obtain ⟨f₁, f₂, b₁, b₂, w₁, w₂, h2⟩ := k
  exact ⟨f₁, f₂, a₁ ++ b₁, a₂ ++ b₂, s₁.walk w₁, s₂.walk w₂, congrArg₂ List.append h1 h2⟩

/-- Two segments with equal event lists. -/
theorem Two.of_eq {t₁ u₁ t₂ u₂ : State} {L : List Event} (s₁ : Seg e₁.base e₁.sha (ret e₁) t₁ u₁ L)
    (s₂ : Seg e₂.base e₂.sha (ret e₂) t₂ u₂ L) : Two e₁ e₂ t₁ u₁ t₂ u₂ :=
  ⟨L, L, s₁, s₂, rfl⟩

theorem RestTwo.of_eq {t₁ t₂ f₁ f₂ : State} {L : List Event}
    (w₁ : Walk e₁.base e₁.sha (ret e₁) t₁ f₁ L) (w₂ : Walk e₂.base e₂.sha (ret e₂) t₂ f₂ L) :
    RestTwo e₁ e₂ t₁ t₂ :=
  ⟨f₁, f₂, L, L, w₁, w₂, rfl⟩

end

/-! ## The reference side -/

/-- The reference quantities of the two memories are the same (they read readable bytes only):
the node, the slot, the cursor words, the end, the write flag, the scope and the verdict of the
walk. -/
structure RefAgree (m₁ m₂ : Bytes) (a : Args) : Prop where
  node : nodeIndex m₂ a = nodeIndex m₁ a
  slot : slotRef m₂ a = slotRef m₁ a
  pos : pos m₂ a = pos m₁ a
  next : (slotRef m₁ a).form = Ssz.Layout.formPlace → next m₂ a = next m₁ a
  endA : endAddr m₂ a = endAddr m₁ a
  writes : writes m₂ a = writes m₁ a
  scope : scope m₂ a = scope m₁ a
  nd : nd m₂ a = nd m₁ a
  rank : rank m₂ a = rank m₁ a
  verdict : wv m₂ a = wv m₁ a

/-- Piece R: the reference side agrees. -/
def RefAgreeP : Prop := ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → RefAgree m₁ m₂ a

/-! ## The labels for one run: the facts about the state -/

section at_labels
variable (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event)

/-- 6524, after the prologue. -/
structure At5276 : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 6524
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p
  x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b
  x9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a)
  x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind
  cur : CurAt m a u (st0 m a)

/-- 6720 (label 20), a fixed size vector in place. -/
structure At20 : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 6720
  regs : PartRegs m a u (slotRef m a).p (slotRef m a).b
  x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize
  cur : CurAt m a u (st0 m a)

/-- A part at label `pc` (30: 6820, 31: 6904, 50: 7764): `PartRef` at `r`, offsets from `b`, state `stp`. -/
structure AtPart (pc : Nat) (r b : Nat) (stp : DState) : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 pc
  regs : PartRegs m a u r b
  cur : CurAt m a u stp

/-- 7276 (label 40), a container at `v` with state `stf`. -/
structure At40 (v : Nat) (stf : DState) : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 7276
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v
  x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a)
  cur : CurAt m a u stf

/-- 8300 (label 288), accepted with state `st`. -/
structure At288 (st : DState) : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 8300
  cur : CurAt m a u st

end at_labels

/-! ## The label statements for two runs -/

section labels
variable (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args)

/-- 6524: from both runs at the label, the rest of both runs. -/
def J5276P : Prop :=
  ∀ u₁ evs₁ u₂ evs₂, At5276 e₁ m₁ a u₁ evs₁ → At5276 e₂ m₂ a u₂ evs₂ → RestTwo e₁ e₂ u₁ u₂

/-- 6720 (label 20). -/
def J20P : Prop :=
  (slotRef m₁ a).form = Ssz.Layout.formPlace → (nd m₁ a).sszSize ≠ 0 → (nd m₁ a).kind = Ssz.Layout.kindVector →
  ∀ u₁ evs₁ u₂ evs₂, At20 e₁ m₁ a u₁ evs₁ → At20 e₂ m₂ a u₂ evs₂ → RestTwo e₁ e₂ u₁ u₂

/-- 6820 (label 30). -/
def J30P : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ r b stp,
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b stp →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b stp →
    AtPart e₁ m₁ a u₁ evs₁ 6820 r b stp → AtPart e₂ m₂ a u₂ evs₂ 6820 r b stp → RestTwo e₁ e₂ u₁ u₂

/-- 6904 (label 31), a part that is not a container. -/
def J31P : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ r b stp,
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b stp →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b stp →
    (nd m₁ a).kind ≠ Ssz.Layout.kindContainer →
    AtPart e₁ m₁ a u₁ evs₁ 6904 r b stp → AtPart e₂ m₂ a u₂ evs₂ 6904 r b stp → RestTwo e₁ e₂ u₁ u₂

/-- 7764 (label 50), a vector or list part. -/
def J50P : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ r b stp,
    PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b stp →
    PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b stp →
    (nd m₁ a).kind ≠ Ssz.Layout.kindContainer → (nd m₁ a).kind ≠ Ssz.Layout.kindByteList →
    (nd m₁ a).kind ≠ Ssz.Layout.kindBitList →
    AtPart e₁ m₁ a u₁ evs₁ 7764 r b stp → AtPart e₂ m₂ a u₂ evs₂ 7764 r b stp → RestTwo e₁ e₂ u₁ u₂

/-- 7276 (label 40), a container. -/
def J40P : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ v stf,
    FieldsAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) v stf →
    FieldsAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) v stf →
    At40 e₁ m₁ a u₁ evs₁ v stf → At40 e₂ m₂ a u₂ evs₂ v stf → RestTwo e₁ e₂ u₁ u₂

/-- 8300 (label 288), accepted. -/
def J288P : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ st,
    decStep (D m₁ a) m₁ (kid m₁ a) (endAddr m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a) (st0 m₁ a) =
      decFinish (slotRef m₁ a) (.ok st) →
    At288 e₁ m₁ a u₁ evs₁ st → At288 e₂ m₂ a u₂ evs₂ st → RestTwo e₁ e₂ u₁ u₂

end labels

/-! ## The ends of the body for two runs -/

/-- Label 289 (8336), accepted with state `st`, to the RET: both runs end alike (LEAVE, RET and
the events of the nested size store depend on `S0`, `base` and the same stores). -/
def TailOkP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → ∀ u₁ evs₁ u₂ evs₂ st,
    DoneOk e₁ m₁ a stB u₁ evs₁ st → DoneOk e₂ m₂ a stB u₂ evs₂ st → RestTwo e₁ e₂ u₁ u₂

/-- Label 280 (8460), refused with status `c`, to the RET. -/
def TailErrP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → ∀ u₁ evs₁ u₂ evs₂ c,
    DoneErr e₁ m₁ a stB u₁ evs₁ c → DoneErr e₂ m₂ a stB u₂ evs₂ c → RestTwo e₁ e₂ u₁ u₂

/-! ## The induction hypothesis and the groups for two runs -/

/-- Both runs of a call of smaller rank end alike. -/
def IHypP (m : Bytes) (a : Args) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a', rank m₁ a' < rank m a → Pr e₁ e₂ m₁ m₂ a' → RestTwo e₁ e₂ e₁.state e₂.state

/-- ENTER and the prologue (6448 to 6520) to the state at 5276. -/
def PathProP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → J5276P e₁ e₂ m₁ m₂ a → RestTwo e₁ e₂ e₁.state e₂.state

/-- (a) The dispatch at 6524 and the fixed size leaf. -/
def PathAP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a →
    J20P e₁ e₂ m₁ m₂ a → J30P e₁ e₂ m₁ m₂ a → J40P e₁ e₂ m₁ m₂ a → J288P e₁ e₂ m₁ m₂ a → J5276P e₁ e₂ m₁ m₂ a

/-- (b) ByteList and BitList. -/
def PathBP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → J50P e₁ e₂ m₁ m₂ a → J288P e₁ e₂ m₁ m₂ a → J31P e₁ e₂ m₁ m₂ a

/-- (c) The fixed vector loop (label 20). -/
def PathCP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → IHypP m₁ a → J288P e₁ e₂ m₁ m₂ a → J20P e₁ e₂ m₁ m₂ a

/-- (d) The container part with its self call (label 30). -/
def PathDP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → IHypP m₁ a → J31P e₁ e₂ m₁ m₂ a → J288P e₁ e₂ m₁ m₂ a →
    J30P e₁ e₂ m₁ m₂ a

/-- (e) Lists of fixed elements and the nested element loop (labels 50 to 69). -/
def PathEP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → IHypP m₁ a → J288P e₁ e₂ m₁ m₂ a → J50P e₁ e₂ m₁ m₂ a

/-- (f) Container pass 1, the span checks and the variable field bodies (labels 40 to 49). -/
def PathFP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → IHypP m₁ a → J288P e₁ e₂ m₁ m₂ a → J40P e₁ e₂ m₁ m₂ a

/-- (g) Label 288. -/
def PathGP : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → J288P e₁ e₂ m₁ m₂ a

/-- All groups for two runs. -/
structure PathsP : Prop where
  pro : PathProP
  a : PathAP
  b : PathBP
  c : PathCP
  d : PathDP
  e : PathEP
  f : PathFP
  g : PathGP

/-! ## Assembly -/

/-- The rest of both runs from the entries: induction on the rank. -/
theorem rest_of_paths (P : PathsP) :
    ∀ r e₁ e₂ m₁ m₂ a, rank m₁ a = r → Pr e₁ e₂ m₁ m₂ a → RestTwo e₁ e₂ e₁.state e₂.state := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro e₁ e₂ m₁ m₂ a hr pr
    have ihp : IHypP m₁ a := fun e₁' e₂' m₁' m₂' a' hlt pr' =>
      ih (rank m₁' a') (by omega) e₁' e₂' m₁' m₂' a' rfl pr'
    have j288 := P.g e₁ e₂ m₁ m₂ a pr
    have j50 := P.e e₁ e₂ m₁ m₂ a pr ihp j288
    have j31 := P.b e₁ e₂ m₁ m₂ a pr j50 j288
    have j30 := P.d e₁ e₂ m₁ m₂ a pr ihp j31 j288
    have j20 := P.c e₁ e₂ m₁ m₂ a pr ihp j288
    have j40 := P.f e₁ e₂ m₁ m₂ a pr ihp j288
    exact P.pro e₁ e₂ m₁ m₂ a pr (P.a e₁ e₂ m₁ m₂ a pr j20 j30 j40 j288)

/-- A complete paired decoder proof yields exact event equality for any admissible narrow pair. -/
theorem decPubN_of_rest
    (R : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → RestTwo e₁ e₂ e₁.state e₂.state) :
    DecPubN := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ evs₁ evs₂ he₁ he₂ A₁ A₂ hb hh hs ha w₁ w₂
  have pr : Pr e₁ e₂ m₁ m₂ a := ⟨he₁, he₂, A₁, A₂, hb, hh, hs, ha⟩
  obtain ⟨g₁, g₂, L₁, L₂, W₁, W₂, h⟩ := R pr
  obtain ⟨-, rfl⟩ := w₁.unique W₁.1
  obtain ⟨-, rfl⟩ := w₂.unique W₂.1
  exact h

theorem decPubN_of_paths (P : PathsP) : DecPubN :=
  decPubN_of_rest fun {e₁ e₂ m₁ m₂ a} pr => rest_of_paths P _ e₁ e₂ m₁ m₂ a rfl pr

/-- **`PublicTrace` from the rest of both runs.** -/
theorem publicTrace_of_rest
    (R : ∀ {e₁ e₂ m₁ m₂ a}, Pr e₁ e₂ m₁ m₂ a → RestTwo e₁ e₂ e₁.state e₂.state) :
    spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ pub agree x₁ x₂
  have A₁ := shrink_adm adm₁ (levelStack_le he₁)
  have A₂ := shrink_adm adm₂ (levelStack_le he₂)
  obtain ⟨evs₁, w₁, rfl⟩ := x₁
  obtain ⟨evs₂, w₂, rfl⟩ := x₂
  have pr : Pr { e₁ with stackBytes := levelStack m₁ a } { e₂ with stackBytes := levelStack m₂ a } m₁ m₂ a :=
    ⟨he₁, he₂, A₁, A₂, pub.1, pub.2.1, pub.2.2.2.2.1, fun p hp => agree p (decRdN_readable hp) (fun h => h)⟩
  obtain ⟨g₁, g₂, L₁, L₂, W₁, W₂, h⟩ := R pr
  obtain ⟨-, rfl⟩ := w₁.unique W₁.1
  obtain ⟨-, rfl⟩ := w₂.unique W₂.1
  exact project_same pub (SameEv.of_eq h)

/-- **`PublicTrace` of `ssz_decode_value` on ARM64 from the groups for two runs.** -/
theorem publicTrace_of_paths (P : PathsP) : spec.PublicTrace machine :=
  publicTrace_of_rest fun {e₁ e₂ m₁ m₂ a} pr => rest_of_paths P _ e₁ e₂ m₁ m₂ a rfl pr

end Ssz.ARM64.ssz_decode_value.Pub
